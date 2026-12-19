// Input: point count, then integer x y pairs. One unit = 100000. See README.md.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using I = int64_t;
using Wide = __int128;
using Mask = uint64_t;
#ifndef UNIT_TICKS
#define UNIT_TICKS 100000
#endif
constexpr I R=UNIT_TICKS;
I coverRadius=R, minRadius=R, U=R*R, V=4*U;
static_assert(R>0 && R<=320000,"Circle sign test uses signed 128-bit products");
constexpr int MAX=43;
struct Pt { I x,y; } p[MAX];
struct Box { I l,r,b,t; };
int n;
I sq(I x){return x*x;}
I dist2(Pt a,Pt b){return sq(a.x-b.x)+sq(a.y-b.y);}
I span(I l,I r,I x){return max<I>({0,l-x,x-r});}
I far(I l,I r,I a,I b){return max(r-a,b-l);}
I near2(Box a,Pt q){return sq(span(a.l,a.r,q.x))+sq(span(a.b,a.t,q.y));}
I far2(Box a,Box b){return sq(far(a.l,a.r,b.l,b.r))+sq(far(a.b,a.t,b.b,b.t));}
int bit(Mask m){return __builtin_ctzll(m);}
Mask one(int i){return Mask(1)<<i;}
I root(I x){ // floor sqrt, verified with integer comparisons
  I r=sqrt(double(x));while(sq(r)>x)--r;while(sq(r+1)<=x)++r;return r;
}
// Sign of A+B sqrt((4 R^2-D)/D). Coordinates bounded by 2R, so
// |A| <= 128R², |B| <= 64R² and products fit signed 128 bits.
int signAt(I a,I b,I d,I diameter2){
  if(!b || d==diameter2) return (a>0)-(a<0);
  if(!a || (a>0)==(b>0)) return b>0?1:-1;
  Wide delta=Wide(a)*a*d-Wide(b)*b*(diameter2-d);
  return ((delta>0)-(delta<0))*(a>0?1:-1);
}
set<Mask> candidates;
bool enumerate(){
  for(int i=0;i<n;++i){
    bool isolated=true;
    for(int j=0;j<n;++j)if(j!=i && dist2(p[i],p[j])<=V)isolated=false;
    if(isolated)candidates.insert(one(i));
    for(int j=0;j<i;++j){
      I dx=p[j].x-p[i].x,dy=p[j].y-p[i].y,d=dx*dx+dy*dy;
      if(d>4*U)continue;
      if(!d)return false;
      for(int s:{-1,1}){
        Mask inside=0,rim=0;
        for(int k=0;k<n;++k){
          I x=p[i].x+p[j].x-2*p[k].x,y=p[i].y+p[j].y-2*p[k].y;
          I a=x*x+y*y-d,b=2*s*(y*dx-x*dy);
          int z=signAt(a,b,d,4*U);
          // At an intersection the sign expression varies monotonically
          // with radius. Give every ambiguous point both memberships.
          int z0=V==4*U?z:signAt(a,b,d,max(V,d));
          if(z<0 && z0<0)inside|=one(k);
          else if(z<=0 || z0<=0)rim|=one(k);
        }
        if(__builtin_popcountll(rim)>14)return false;
        for(Mask m=rim;;m=(m-1)&rim){if(m|inside)candidates.insert(m|inside);if(!m)break;}
      }
    }
  }
  return true;
}
// All real-valued centers in this box satisfying the assigned points stay
// inside the new box. Never round an upper bound down or a lower bound up.
bool tighten(Box &a,Mask m){
  if(a.l>a.r || a.b>a.t)return false;
  for(;m;m&=m-1){
    Pt q=p[bit(m)];
    I x=span(a.l,a.r,q.x),y=span(a.b,a.t,q.y);
    if(x*x+y*y>=U)return false;
    I w=root(U-y*y-1)+1,h=root(U-x*x-1)+1;
    a.l=max(a.l,q.x-w);a.r=min(a.r,q.x+w);
    a.b=max(a.b,q.y-h);a.t=min(a.t,q.y+h);
  }
  return true;
}
struct Group{Mask m;Box a;};
vector<Group> groups;
vector<int> byPoint[MAX];
array<Mask,MAX> assigned;
using Boxes=array<Box,MAX>;
array<Pt,MAX> answer;
int diskCount=0;
uint64_t nodes=0,parts=0,prunes=0,uncertain=0,limit=8000000;
bool stopped=false, audit=false;
// Necessary separation in x from the greatest achievable separation in y,
// and vice versa. If just one side is possible, trim both intervals.
bool separate(I &l,I &r,I &a,I &b,I other){
  if(other>=2*minRadius)return true;
  I needed=V-other*other;
  bool ab=r>=a && sq(r-a)>=needed,ba=b>=l && sq(b-l)>=needed;
  if(!ab&&!ba)return false;
  if(ab&&ba)return true;
  I gap=root(needed);
  if(ab){l=max(l,a+gap);b=min(b,r-gap);}else{a=max(a,l+gap);r=min(r,b-gap);}
  return true;
}
bool fits(Pt q,Mask m){for(;m;m&=m-1)if(dist2(q,p[bit(m)])>=U)return false;return true;}
bool place(Boxes &boxes,int k,int depth){
  if(++nodes>limit || depth>220){stopped=true;return false;}
  for(int pass=0;pass<5;++pass){
    I change=0;
    for(int i=0;i<k;++i){
      Box &a=boxes[i];
      change+=a.r-a.l+a.t-a.b;
      if(!tighten(a,assigned[i]))return false;
      for(int j=0;j<i;++j){
        Box &b=boxes[j];
        if(!separate(a.l,a.r,b.l,b.r,far(a.b,a.t,b.b,b.t)) ||
           !separate(a.b,a.t,b.b,b.t,far(a.l,a.r,b.l,b.r)))return false;
      }
    }
    for(int i=0;i<k;++i){Box a=boxes[i];change-=a.r-a.l+a.t-a.b;}
    if(!change)break;
  }
  bool ok=true;int split=-1;I biggest=1;
  for(int i=0;i<k;++i){
    Box &a=boxes[i];Mask m=assigned[i];
    if(a.r>a.l || a.t>a.b){
      for(Pt q:{Pt{a.l,a.b},Pt{a.r,a.b},Pt{a.l,a.t},Pt{a.r,a.t}}){
        if(!fits(q,m))continue;
        bool free=true;
        for(int j=0;j<k;++j)if(i!=j && near2(boxes[j],q)<V){free=false;break;}
        if(free){a={q.x,q.x,q.y,q.y};break;}
      }
    }
    Pt q={(a.l+a.r)/2,(a.b+a.t)/2};answer[i]=q;
    if(!fits(q,m))ok=false;
    for(int j=0;j<i;++j)if(dist2(q,answer[j])<V)ok=false;
    I width=max(a.r-a.l,a.t-a.b);if(width>biggest){biggest=width;split=i;}
  }
  if(ok){diskCount=k;return true;}
  if(split<0){++uncertain;return false;}
  Boxes right;copy_n(boxes.begin(),k,right.begin());
  Box &a=boxes[split],&b=right[split];
  if(a.r-a.l>=a.t-a.b)a.r=b.l=a.l+(a.r-a.l)/2;
  else a.t=b.b=a.b+(a.t-a.b)/2;
  return place(boxes,k,depth+1)||(!stopped&&place(right,k,depth+1));
}
Boxes working;
bool partitionSearch(Mask remaining,int k){
  if(stopped)return false;
  if(!remaining){
    ++parts;Boxes boxes;copy_n(working.begin(),k,boxes.begin());
    return place(boxes,k,0);
  }
  for(int id:byPoint[bit(remaining)]){
    const auto &g=groups[id];
    if(g.m & ~remaining)continue;
    if(!audit){
      bool bad=false;
      for(int j=0;j<k;++j)if(far2(working[j],g.a)<V){bad=true;break;}
      if(bad){++prunes;continue;}
    }
    working[k]=g.a;assigned[k]=g.m;
    if(partitionSearch(remaining^g.m,k+1))return true;
    if(stopped)break;
  }
  return false;
}
#ifndef ARRANGEMENT_LIBRARY
int main(int argc,char **argv){
  audit=argc>1 && string(argv[1])=="--audit";
  if(argc>2)limit=strtoull(argv[2],nullptr,10);
  // Optional interval for the normalized problem, with radii <= R. A
  // surviving relaxed placement is NOT necessarily a real cover.
  if(argc==5){
    minRadius=atoll(argv[3]);coverRadius=atoll(argv[4]);
    if(minRadius<=0||minRadius>coverRadius||coverRadius>R)return 2;
    U=sq(coverRadius);V=4*sq(minRadius);
  }
  if(!(cin>>n)||n<1||n>MAX)return 2;
  for(int i=0;i<n;i++)if(!(cin>>p[i].x>>p[i].y)||p[i].x < -2*R || p[i].x>2*R || p[i].y < -2*R || p[i].y>2*R)return 2;
  if(!enumerate()){cout<<"{\"status\":\"inconclusive\"}\n";return 0;}
  for(auto m:candidates){
    Box a={-3*R,3*R,-3*R,3*R};
    if(!audit){bool ok=true;for(int i=0;i<5 && ok;++i)ok=tighten(a,m);if(!ok)continue;}
    for(Mask bits=m;bits;bits&=bits-1)byPoint[bit(bits)].push_back(groups.size());
    groups.push_back({m,a});
  }
  for(int i=0;i<n;++i)sort(byPoint[i].begin(),byPoint[i].end(),[](int a,int b){return __builtin_popcountll(groups[a].m)>__builtin_popcountll(groups[b].m);});
  bool found=partitionSearch(one(n)-1,0);
  cout<<"{\"status\":\""<<(found?(coverRadius==minRadius?"covered":"relaxed"):stopped||uncertain?"inconclusive":"excluded")<<"\",\"partitions\":"<<parts<<",\"pruned\":"<<prunes<<",\"nodes\":"<<nodes<<",\"unresolved\":"<<uncertain<<",\"stopped\":"<<(stopped?"true":"false")<<",\"centers\":[";
  for(int i=0;i<diskCount;++i)cout<<(i?",":"")<<"["<<answer[i].x<<","<<answer[i].y<<"]";
  cout<<"]}\n";
}
#endif
