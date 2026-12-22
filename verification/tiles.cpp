// Interval tiling of center space, no circle arrangement, signs of
// radicals, or square root computations. See README.md.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using Z = int64_t;
using M = uint64_t;
struct Point { Z x,y; };
struct Rect { Z x0,x1,y0,y1; M required; };
// |axis| <= 5R+e, R = 6400000, e <= 6400. Only the triangle tests
// in localPossible need products wider than int64.
Z R,unit2,scale,inner2,outer2;
bool rims=true;
// Optional open-disk checks only. Keep file order and constrain the owner
// of the first site. Never apply these restrictions in a full exclusion.
M watch=0, take=0;
bool leftHalf=false;
template<class T> bool outside(T value,T bound){return rims ? value>bound : value>=bound;}
Z sq(Z x){return x*x;}
Z norm(Z x,Z y){return sq(x)+sq(y);}
Z distance(Point a,Point b){return norm(a.x-b.x,a.y-b.y);}
Point mid(Rect a){return {(a.x0+a.x1)/2,(a.y0+a.y1)/2};}
Z close2(Rect a,Point p){return distance(p,{clamp(p.x,a.x0,a.x1),clamp(p.y,a.y0,a.y1)});}
Z remote2(Rect a,Point p){return norm(max(a.x1-p.x,p.x-a.x0),max(a.y1-p.y,p.y-a.y0));}
Z remote2(Rect a,Rect b){return norm(max(a.x1-b.x0,b.x1-a.x0),max(a.y1-b.y0,b.y1-a.y0));}
Z sizeOf(Rect a){return max(a.x1-a.x0,a.y1-a.y0);}
int n;
Point dots[63];
Rect boxes[63];
vector<Point> witness;
uint64_t nodes=0,limit=5000000,unresolved=0,tiles=0,partitions=0,groups=0;
uint64_t startUnresolved=0;
int peak=0;
bool stop=false;
M tag(int j){return M(1)<<j;}
int idx(M m){return __builtin_ctzll(m);}

map<M,Rect> envelopes;
vector<Rect> options[63];
void cut(Rect &lo,Rect &hi,bool x,Z offset){
    if(x)lo.x1=hi.x0=lo.x0+offset;
    else lo.y1=hi.y0=lo.y0+offset;
}
// Maintain the invariant: throughout the tile a.required is forced,
// and everything not in (a.required | undecided) is impossible to assign. Retain
// ALL choices for remaining ambiguous memberships when subdivision ends.
void tile(Rect a,M undecided){
    if(stop || ++tiles>limit){stop=true;return;}
    M may=0;
    for(M m=undecided;m;m&=m-1){
        int i=idx(m);
        if(remote2(a,dots[i])<inner2)a.required|=tag(i);
        else if(!outside(close2(a,dots[i]),outer2))may|=tag(i);
    }
    int amb=__builtin_popcountll(may);
    Z w=sizeOf(a);
    if(w>(outer2>unit2 ? R/2048 : 1) && (amb>2 || (amb && w>R/128))){
        Rect b=a;cut(a,b,a.x1-a.x0==w,w/2);
        tile(a,may);tile(b,may);return;
    }
    if(amb>14){stop=true;return;}
    for(M sub=may;;sub=(sub-1)&may){
        M mask=a.required|sub;
        if(mask){
            auto [it,added]=envelopes.emplace(mask,Rect{a.x0,a.x1,a.y0,a.y1,mask});
            if(!added){
                Rect &b=it->second;
                b.x0=min(b.x0,a.x0);b.x1=max(b.x1,a.x1);
                b.y0=min(b.y0,a.y0);b.y1=max(b.y1,a.y1);
            }else if(envelopes.size()>100000){stop=true;return;}
        }
        if(!sub)break;
    }
}

// Circumradius for an acute triangle must be < R (open), or <= R+e
// (closed). Compare squared quantities in INPUT tick units.
// Both products are at most (4*10^12)^3 after checking all sides.
bool localPossible(M group){
    Z u=outer2/(scale*scale);
    for(M m=group;m;m&=m-1)for(M j=m&(m-1);j;j&=j-1){
        Point p=dots[idx(m)],q=dots[idx(j)];
        Z a=distance(p,q)/(scale*scale);
        if(outside(a,4*u))return false;
        for(M s=j&(j-1);s;s&=s-1){
            Point r=dots[idx(s)];
            Z b=distance(p,r)/(scale*scale),c=distance(q,r)/(scale*scale);
            if(outside(b,4*u) || outside(c,4*u))return false;
            if(2*max({a,b,c})>=a+b+c)continue;
            Z cross=((q.x-p.x)*(r.y-p.y)-(q.y-p.y)*(r.x-p.x))/(scale*scale);
            if(outside((__int128)a*b*c,(__int128)4*u*cross*cross))return false;
        }
    }
    return true;
}

bool impossible(Rect a,int i,int k){
    for(int j=0;j<k;j++)if(j!=i && remote2(a,boxes[j])<4*unit2)return true;
    for(M m=a.required;m;m&=m-1)if(outside(close2(a,dots[idx(m)]),outer2))return true;
    return false;
}

bool tryMid(int k){
    Point v[63];
    for(int i=0;i<k;i++){
        v[i]=mid(boxes[i]);
        if(watch || leftHalf){
            for(M m=boxes[i].required;m;m&=m-1)
                if(distance(v[i],dots[idx(m)])>=unit2)return false;
        }
        for(int j=0;j<i;j++)if(distance(v[i],v[j])<4*unit2)return false;
    }
    for(int i=0;i<n;i++){
        int j=0; while(j<k && outside(distance(v[j],dots[i]),outer2))j++;
        if(j==k)return false;
    }
    witness.assign(v,v+k);return true;
}

// Discard a known-infeasible outer slab of each coordinate. Nested
// slabs have monotone rejection, so binary search is convenient.
bool narrow(int i,int k){
    Rect &a=boxes[i];
    if(impossible(a,i,k))return false;
    for(bool x:{false,true})for(bool low:{false,true}){
        Z w=x?a.x1-a.x0:a.y1-a.y0;
        Z fail=0,pass=w;
        while(pass-fail>1){
            Z t=fail+(pass-fail)/2;
            Rect l=a,h=a;cut(l,h,x,low?t:w-t);
            if(impossible(low?l:h,i,k))fail=t;else pass=t;
            if(!fail && pass<=w/8)break;
        }
        if(fail){
            Rect l=a,h=a;cut(l,h,x,low?fail:w-fail);a=low?h:l;
            if(impossible(a,i,k))return false;
        }
    }
    return true;
}
bool explore(int k,int depth){
    if(++nodes>limit || depth>512){stop=true;return false;}
    // Once a precision failure already precludes exclusion, keep looking
    // for witnesses but do not let this one grouping consume the budget.
    if(unresolved-startUnresolved>=8192)return false;
    for(int i=0;i<k;i++)if(impossible(boxes[i],i,k))return false;
    for(int i=0;i<k;i++)if(!narrow(i,k))return false;
    if(tryMid(k))return true;
    M needsSplit=0;
    for(int i=0;i<k;i++){
        Rect b=boxes[i];
        for(M m=b.required;m;m&=m-1)if(outside(remote2(b,dots[idx(m)]),outer2))needsSplit|=tag(i);
        for(int j=0;j<i;j++){
            Rect a=boxes[j];
            if(norm(max({b.x0-a.x1,a.x0-b.x1,Z(0)}),max({b.y0-a.y1,a.y0-b.y1,Z(0)}))<4*unit2)
                needsSplit|=tag(i)|tag(j);
        }
    }
    Z widest=1;int split=-1;
    for(M m=needsSplit;m;m&=m-1){int i=idx(m);Z w=sizeOf(boxes[i]); if(w>widest){split=i;widest=w;}}
    if(split<0){++unresolved;return false;}
    Rect old=boxes[split],lo=old,hi=old;
    cut(lo,hi,old.x1-old.x0==widest,widest/2);
    // Order only: try the half with smaller midpoint violations first.
    auto penalty=[&](Rect r){
        Point p=mid(r); Z worst=0;
        for(M m=r.required;m;m&=m-1)worst=max(worst,distance(p,dots[idx(m)])-outer2);
        for(int j=0;j<k;j++)if(j!=split)
            worst=max(worst,(4*unit2-distance(p,mid(boxes[j])))/2);
        return worst;
    };
    if(penalty(hi)<penalty(lo))swap(lo,hi);
    // Child exploration may contract every box, not just the split one.
    Rect saved[63];copy_n(boxes,k,saved);
    boxes[split]=lo;
    bool found=explore(k,depth+1);
    if(!found && !stop){copy_n(saved,k,boxes);boxes[split]=hi;found=explore(k,depth+1);}
    return found;
}
// Choose one owner per dot, breaking ties on shared rims.
// Any mask contained in open and containing its least bit must itself
// have that least bit, so the indexed list suffices. narrow only mutates
// the newly added box here; explore gets a private snapshot below.
bool choose(M open,int k){
    if(++nodes>limit){stop=true;return false;}
    peak=max(peak,k);
    if(!open){
        ++partitions;
        startUnresolved=unresolved;
        Rect saved[63];copy_n(boxes,k,saved);
        bool ok=explore(k,0);copy_n(saved,k,boxes);return ok;
    }
    for(Rect a:options[idx(open)]){
        if(a.required&~open)continue;
        boxes[k]=a;
        if(!narrow(k,k+1))continue;
        if(choose(open^a.required,k+1))return true;
        if(stop)return false;
    }
    return false;
}
template<typename T> bool decimal(const string &s,T &out){
    auto end=s.data()+s.size();
    auto parsed=from_chars(s.data(),end,out);
    return parsed.ec==errc{} && parsed.ptr==end;
}
template<typename T> bool number(T &out){
    string s;return (cin>>s) && decimal(s,out);
}
int main(int argc,char **argv){

    if(argc==1){
        scale=1; R=5; inner2=outer2=unit2=25; n=3;
        dots[0]={-5,0}; dots[1]={0,0}; dots[2]={5,0};
        tile({-5,-5,0,0,0},7); tile({5,5,0,0,0},7);
        // Each disk must take its own center and MAY take the shared rim.
        for(M m:{1,3,4,6})if(!envelopes.count(m))return 1;
        if(envelopes.size()!=4 || !localPossible(7))return 1;
        boxes[0]=envelopes.at(3); boxes[1]=envelopes.at(4);
        if(impossible(boxes[0],0,2) || !tryMid(2))return 1;
        dots[0]={-4,-3}; dots[1]={4,-3}; dots[2]={0,5};
        return localPossible(7) ? 0 : 1;
    }
    Z unit=100000;
    leftHalf=argc==4 && string(argv[3])=="--left";
    bool owner=argc==6 && string(argv[3])=="--owner";
    rims=argc==4 && !leftHalf;
    if((argc!=3 && !rims && !owner && !leftHalf) || !decimal(argv[1],limit) || !decimal(argv[2],unit)
       || unit!=100000 || !number(n) || n<1 || n>63)return 2;
    if(owner && (!decimal(argv[4],watch) || !decimal(argv[5],take) || !watch
                 || (watch&1) || watch>=tag(n) || (take&~watch)))return 2;
    scale=max<Z>(64,(6400000+unit-1)/unit);
    R=unit*scale;unit2=sq(R);
    Z e=0; if(rims && (!decimal(argv[3],e) || e<0 || e>100))return 2;
    e*=scale;
    inner2=sq(R-e);outer2=sq(R+e);
    for(int i=0;i<n;i++){
        Z x,y;if(!number(x) || !number(y) || x< -4*unit || x>4*unit || y< -4*unit || y>4*unit)return 2;
        dots[i]={x*scale,y*scale};
        for(int j=0;j<i;j++)if(!distance(dots[i],dots[j]))return 2;
    }
    string extra;if((cin>>extra) || !cin.eof() || cin.bad())return 2;
    // Start near centroid.
    Z x=0,y=0; for(int i=0;i<n;i++){x+=dots[i].x;y+=dots[i].y;}
    Point mean{x/n,y/n};
    if(!owner && !leftHalf)
        sort(dots,dots+n,[mean](Point a,Point b){return distance(a,mean)<distance(b,mean);});
    M all=tag(n)-1;
    tile({-5*R-e,5*R+e,-5*R-e,5*R+e,0},all);
    if(!stop)for(auto [mask,a]:envelopes){
        if(mask&1){
            if((mask&watch)!=take)continue;
            if(leftHalf){
                a.x1=min<Z>(a.x1,0);
                if(a.x0>a.x1)continue;
            }
        }
        if(!localPossible(mask))continue;
        ++groups;
        options[idx(mask)].push_back(a);
    }
    for(auto &v:options)sort(v.begin(),v.end(),[](Rect a,Rect b){return __builtin_popcountll(a.required)>__builtin_popcountll(b.required);});
    bool ok=!stop && choose(all,0);
    cout<<"{\"status\":\""<<(ok?"covered":stop||unresolved?"inconclusive":"excluded")<<"\",\"unit\":"<<R
        <<",\"nodes\":"<<nodes<<",\"peak\":"<<peak<<",\"tiles\":"<<tiles<<",\"partitions\":"<<partitions<<",\"groups\":"<<groups
        <<",\"unresolved\":"<<unresolved<<",\"stopped\":"<<(stop?"true":"false")<<",\"centers\":[";
    for(size_t i=0;i<witness.size();i++)cout<<(i?",":"")<<"["<<witness[i].x<<","<<witness[i].y<<"]";
    cout<<"]}\n";
}
