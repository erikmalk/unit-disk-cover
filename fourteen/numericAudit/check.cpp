// Standalone integer audit for Loss.md (diameters <= 24). See ../NumericAudit.md.
// Integer arithmetic only. Compile with assertions and signed 128-bit support.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using std::min;
using std::max;
using std::sort;
using std::vector;
using I = int64_t;
using W = __int128;
constexpr I Q = I(1)<<40, B = I(1)<<30;
constexpr I H = 1904410002820, PI = 3454217652357; // floors at scale Q
I mag(I a) { return a < 0 ? -a : a; }
I mul(I a, I b) { return W(a)*b/Q; } // truncate toward zero
I ratio(I a, I b) { return W(a)*Q/b; }
I up(I a, I b) { return (W(a)*Q+b-1)/b; } // a >= 0, b > 0
I root(W z) {
    assert(z >= 0 && z < (W(1)<<108));
    if (!z) return 0;
    auto hi=uint64_t(z>>64);
    int bits=hi ? 128-__builtin_clzll(hi) : 64-__builtin_clzll(uint64_t(z));
    I a=I(1)<<((bits+1)/2);
    for (;;) {
        I b=(a+I(z/a))/2;
        if (b>=a) break;
        a=b;
    }
    assert(a>=0 && W(a)*a<=z && W(a+1)*(a+1)>z);
    return a;
}
I atanQ(I t) { // t >= 0
    assert(t>=0);
    bool inv=t>Q;
    if (inv) t=ratio(Q,t);
    bool shift=t>414*Q/1000;
    if (shift) t=ratio(Q-t,Q+t);
    assert(t<=42*Q/100);
    I w=mul(t,t), s=Q/29;
    for (int k=27;k>=1;k-=2) s=Q/k-mul(w,s);
    I v=mul(t,s);
    if (shift) v=PI/4-v;
    return inv ? PI/2-v : v;
}
// Angle in [0,pi/2], reducing BEFORE division, including at the axes.
I angle(I y,I x) {
    assert(x>=0 && y>=0 && (x||y));
    return y<=x ? atanQ(ratio(y,x)) : PI/2-atanQ(ratio(x,y));
}
struct CS { I c,s; };
CS trig(I t) { // degree 14,15
    assert(mag(t)<=53*Q/100);
    I w=mul(t,t), c=Q, s=Q;
    for(int j=14;j>=2;j-=2) {
        c=Q-mul(w,c)/(j*(j-1));
        s=Q-mul(w,s)/(j*(j+1));
    }
    return {c,mul(t,s)};
}
struct Pt { I x,y; }; // scale B
Pt operator-(Pt a, Pt b) { return {a.x-b.x,a.y-b.y}; }
W dot(Pt a, Pt b) { return W(a.x)*b.x+W(a.y)*b.y; }
W det(Pt a, Pt b) { return W(a.x)*b.y-W(a.y)*b.x; }
struct Table {
    int n,k; // radius k/(1000 n)
    bool small;
    I c,delta,t,base,P; // c exact in units 1/2000, others Q
    vector<int> g;
    I near=0, boxes=0, negative=0, count=0;
    int maxHull=0;
    Table(int n,int k,bool small):n(n),k(k),small(small),c(small?24:51),
        delta(up(k,1000*n)),g(n*n,-100000000) {
        I a=root(W(Q)*Q*c/1000);
        t=atanQ(a);
        base=(1000+c)*t/2000-a/2;
        P=PI*c/1000-12*base;
    }
    I corr(I u) const {
        constexpr I period=PI/3;
        I m=(u+(u<0?-1:1)*(period/2))/period;
        assert(mag(m)<=5);
        u-=m*period;
        if(mag(u)>t) return 2*m*base+(u<0?-base:base);
        CS z=trig(u);
        return 2*m*base+(1000+c)*u/2000-ratio(z.s,z.c)/2;
    }
    int eval(int x,int y) { // center (x,sqrt(3)y)/n
        count++;
        if ((I(x)*x+3*I(y)*y)*250000<I(n)*n) {
            near++;
            return small?270000:-1000000;
        }
        Pt pts[48]; int np=0;
        for (I i:{-1,1}) {
            pts[np++]={i*(B+8),0};
            for(I j:{-1,1}) pts[np++]={i*(B/2+4),j*mul(H,B/2+4)};
        }
        I A=P;
        for (int j=-1;j<=1;j++) for(int i=-3;i<=2;i++) if((i+j)%2==0) {
            I X=x+i*n,Y=y+j*n,D=X*X+3*Y*Y;
            if (D*1000000>I(n)*n*2312*2312) continue;
            I d=root(W(D)*(Q/n)*(Q/n));
            assert(d>5*delta && d>199*Q/100000);
            // Inverted center, component errors < 2/B (H floored).
            I px=W(2)*n*X*B/D, py=W(2)*n*Y*B*H/(W(D)*Q);
            I e=up(2*delta,mul(d,d-delta));
            constexpr I pad=32*(Q/B);
            if (e>3*Q/10) {
                boxes++;
                I z=up(delta,d-delta)+pad;
                assert(z<26*Q/100);
                for (I a:{-1,1}) for(I b:{-1,1})
                    pts[np++]={px+a*mul(z,px)-b*mul(z,py),
                               py+a*mul(z,py)+b*mul(z,px)};
            } else {
                I z=Q+up(e,H/2-e)+pad;
                assert(z<154*Q/100);
                pts[np++]={mul(z,px),mul(z,py)};
            }
            // Narrowed guaranteed inactive arc. u and s rounded up, roots down.
            I u=(d+1+delta+1)/2;
            if (u<Q) {
                I s=up(delta,d);
                I w=max(I(0),angle(root(W(Q)*Q-W(u)*u),u)-
                            angle(s,root(W(Q)*Q-W(s)*s)));
                I ph=angle(mag(Y)*H,mag(X)*Q);
                if (X<0) ph=PI-ph;
                if (Y<0) ph=-ph;
                A+=corr(ph+w)-corr(ph-w)-c*w/1000;
            }
        }
        assert(np<=42);
        for (int i=0;i<np;i++) assert(mag(pts[i].x)<2000*B && mag(pts[i].y)<2000*B);
        sort(pts,pts+np,[](Pt a,Pt b){return a.x!=b.x?a.x<b.x:a.y<b.y;});
        Pt h[96]; int m=0;
        for(int sign:{1,-1}) {
            int start=m;
            for(int i=0;i<np;i++) {
                Pt p=pts[sign>0?i:np-1-i];
                while(m-start>=2 && det(h[m-1]-h[m-2],p-h[m-2])<=0) --m;
                h[m++]=p;
            }
            --m;
        }
        assert(m>=3 && m<=np);
        maxHull=max(maxHull,m);
        I J=0,E=0;
        for(int i=0;i<m;i++) {
            Pt p=h[i]; W R=dot(p,p);
            constexpr W BB=W(B)*B;
            assert(R*4>=3*BB);
            // Independently validate that each edge supports the whole point set.
            Pt edge=h[(i+1)%m]-p;
            for(int j=0;j<np;j++) assert(det(edge,pts[j]-p)>=0);
            I T[2],U[2];
            for(int j=0;j<2;j++) {
                Pt v=h[(i+(j?m-1:1))%m]-p;
                W cross=det(p,v)*(j?-1:1);
                assert(cross>0);
                W t0=-dot(p,v)*Q/cross;
                assert(t0>=-4000*Q && t0<=4000*Q);
                T[j]=I(t0); U[j]=atanQ(mag(T[j]));
                negative+=T[j]<0;
            }
            auto sides=[&](I z) { // z in thousandths
                W r=z*R-1000*BB;
                I b=r>0?root(r*(Q/B)*(Q/B)/1000):0;
                I ab=atanQ(b), sum=0;
                for(int j=0;j<2;j++) if(mag(T[j])>b) {
                    I v=(mag(T[j])-b)*BB/R;
                    I area=(v-z*(U[j]-ab)/1000)/2;
                    sum+=T[j]<0?-area:area;
                }
                return sum;
            };
            J+=sides(1000); E+=sides(1000+c);
        }
        assert(J>=-Q/10000 && J<17*Q/100 && E>=-Q/10000 && E<17*Q/100);
        assert(A>=-Q/10000 && A<12*Q/100);
        I f=A-J+E;
        if(!small) f-=W(max(I(0),20000*J-230*Q))*E/(7521*W(Q));
        // Reserve 2e-7 including integer rounding (truncation toward zero).
        I bound=W(f)*100000000/Q+20;
        assert(bound>-100000000 && bound<100000000);
        return int(bound);
    }
    void run() {
        int lo=100000000,hi=-100000000,ai=-1,aj=-1;
        for(int j=0;3*j<=n;j++) for(int i=j;2*i+j<=n;i++) {
            int f=eval(2*i+j,j);
            if(f>hi) hi=f,ai=i,aj=j;
            lo=min(lo,f);
            int a=i,b=j;
            for(int t=0;t<6;t++) {
                int x=(a+n)%n,y=(b+n)%n;
                assert(x>=0 && y>=0);
                g[x+n*y]=g[y+n*x]=f;
                int z=a+b; a=-b; b=z;
            }
        }
        for(int z:g) assert(z>=lo && z<=hi);
        printf("N=%d k=%d reps=%lld near=%lld boxes=%lld neg=%lld hull<=%d lo=%d hi=%d at (%d,%d)\n",
            n,k,(long long)count,(long long)near,(long long)boxes,(long long)negative,maxHull,lo,hi,ai,aj);
        fflush(stdout);
        if(small) assert(hi<=289000);
    }
    vector<int> coarse(int m) const {
        assert(n==4096 && n%m==0);
        int w=n/m;
        vector<int> out(m*m,-100000000);
        for(int a=0;a<m;a++) for(int b=0;b<m;b++) {
            int f=-100000000;
            for(int i=-w;i<=w;i++) for(int j=-w;j<=w;j++)
                f=max(f,g[(w*a+i+n)%n+n*((w*b+j+n)%n)]);
            out[a+m*b]=f;
        }
        return out;
    }
};
void radial(const vector<int>& g,int n,int k,int D,int l,int u) {
    assert(n*n==int(g.size()) && (n&(n-1))==0);
    assert(I(1156)*D+I(1000)*n<I(k)*D);
    int b=(I(u)*524*D+999)/1000;
    vector<I> X(b),Y(b);
    for(int i=0;i<b;i++) {
        CS z=trig(I(2*i+1)*PI/(12*b));
        I s=ratio(z.s,H);
        X[i]=(z.c-s)*n/(4*D); Y[i]=s*n/(2*D);
        assert(X[i]>=0 && X[i]<=Q && Y[i]>=0 && Y[i]<=Q);
    }
    I best=-(I(1)<<50); int where=-1;
    for(int j=l*D;j<u*D;j++) {
        I sum=0;
        for(int i=0;i<b;i++) {
            I x=(2*j+1)*X[i], y=(2*j+1)*Y[i];
            int a=int((x+Q/2)/Q),d=int((y+Q/2)/Q);
            x-=a*Q; y-=d*Q;
            if(x+y+max(x,y)>Q) {
                if(x>=y) ++a,x-=Q; else ++d,y-=Q;
            } else if(x+y+min(x,y)<-Q) {
                if(x<=y) --a,x+=Q; else --d,y+=Q;
            }
            // 4(x²+xy+y²) <= (1.155 Q)^2, checked even on ties.
            assert(4000000*(W(x)*x+W(x)*y+W(y)*y)<=W(1155)*1155*Q*Q);
            assert(a>=0 && d>=0);
            sum+=g[(a&(n-1))+n*(d&(n-1))];
        }
        if(sum>best) best=sum, where=j;
    }
    printf("[%d,%d] max=%lld / %d at j=%d D=%d slack=%lld\n",l,u,(long long)best,b,where,D,(long long)(304000LL*b-best));
    fflush(stdout);
    assert(best<304000LL*b);
}
int main(int argc,char** argv) {
    static_assert(sizeof(unsigned long long)==8 && sizeof(int)==4);
    assert(W(H)*H<3*W(Q)*Q && W(H+1)*(H+1)>3*W(Q)*Q);
    int test=argc==1?0:argv[1][0]-'0';
    assert(argc==1 || (argc==2 && test>=1 && test<=3));
    if(!test || test==1) Table(16384,1156,true).run();
    if(!test || test==2) {
        Table fine(16384,1590,false); fine.run();
        for(int i=0;i<3;i++) radial(fine.g,16384,1590,38000,i,i+1);
    }
    if(!test || test==3) {
        Table med(4096,1650,false); med.run();
        radial(med.coarse(1024),1024,1730,1800,3,8);
        radial(med.coarse(512),512,1730,900,8,24);
    }
}
