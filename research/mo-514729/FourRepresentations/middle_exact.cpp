// Exact arithmetic for the compact middle-band inequality. See four-middle.md.
// Uses signed integers in units 2^-42 and 128-bit intermediate products.
// Build with MSVC x64 (compile_exact.cmd), or C++20 with 128-bit integers.
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <algorithm>
#include <limits>
#include <stdexcept>
#ifdef _MSC_VER
#include <intrin.h>
#endif
using I=int64_t;
using U=uint64_t;
using std::max;
using std::min;
using std::printf;
constexpr int SHIFT=42;
constexpr I S=I(1)<<SHIFT;
static_assert(sizeof(I)==8 && std::numeric_limits<I>::digits==63);

inline I times(I a,I b) {
    // Mathematical floor of a*b/S.
#ifdef _MSC_VER
    I hi;
    I lo=_mul128(a,b,&hi);
    if(hi< -(S/2) || hi>=S/2)std::abort();
    return I(__shiftright128(U(lo),U(hi),SHIFT));
#else
    __int128 h=(__int128(a)*b)>>SHIFT;
    if(h<INT64_MIN || h>INT64_MAX)std::abort();
    return I(h);
#endif
}
inline I quotient(I a,I b,I c) {
    // Positive operands, exact floor of a*b/c.
    if(a<0||b<0||c<=0)std::abort();
#ifdef _MSC_VER
    U hi,rem,lo=_umul128(U(a),U(b),&hi);
    if(hi>=U(c))std::abort();
    U q=_udiv128(hi,lo,U(c),&rem);
    if(q>INT64_MAX)std::abort();
    return I(q);
#else
    __int128 h=__int128(a)*b/c;
    if(h>INT64_MAX)std::abort();
    return I(h);
#endif
}
inline bool discriminant_negative(I a,I b,I c) {
    if(a<=0||c<=0)return false;
#ifdef _MSC_VER
    U lhi,rhi;
    U llo=_umul128(U(4*a),U(c),&lhi);
    U rlo=_umul128(U(b<0?-b:b),U(b<0?-b:b),&rhi);
    return lhi>rhi || (lhi==rhi && llo>rlo);
#else
    return 4*__int128(a)*c > __int128(b)*b;
#endif
}
struct R {
    I l,h;
    R():l(0),h(0){}
    R(I a,I b):l(a),h(b){}
};
inline R pt(I a){return R(a,a);}
inline R operator+(R a,R b){return {a.l+b.l,a.h+b.h};}
inline R operator-(R a,R b){return {a.l-b.h,a.h-b.l};}
inline R operator-(R a){return {-a.h,-a.l};}
inline R operator*(R a,R b){
    I ll=times(a.l,b.l),hh=times(a.h,b.h);
    if(a.l>=0&&b.l>=0)return {ll,hh+1};
    if(a.h<=0&&b.h<=0)return {hh,ll+1};
    I lh=times(a.l,b.h),hl=times(a.h,b.l);
    return {min(min(ll,lh),min(hl,hh)),max(max(ll,lh),max(hl,hh))+1};
}
inline R operator*(I k,R a) {
    if(k<0)return {-(-k)*a.h,-(-k)*a.l};
    return {k*a.l,k*a.h};
}
inline R operator/(R a,I n){
    if(n<=0)std::abort();
    return {a.l/n-1,a.h/n+1};
}
inline R rat(I a,I b){return pt(a*S)/b;}
const R ONE=pt(S), c=rat(-105,100), d=rat(3,10), eps=rat(1,500), rmax=rat(1,5);

R exponent(I x) {
    // Arguments are multiples of 2^-11 with |x|/S <= 12.
    if(x<0) {
        R a=exponent(-x);
        return {quotient(S,S,a.h),quotient(S,S,a.l)+1};
    }
    if(x%16 || x>12*S)std::abort();
    R t=pt(x/16),v=ONE;
    for(I i=22;i>=1;--i)v=ONE+(v*t)/i;
    ++v.h; // sum after degree 22 at t<=3/4 is less than 2^-42
    for(int i=0;i<4;i++)v=v*v;
    return v;
}
inline I log_floor(I t){
    // t=floor(S*(x-1)/(x+1)), 1<=x<=2. Error below 16 units.
    I t2=times(t,t);
    I h=0;
    for(int j=39;j>0;j-=2)h=S/j+times(t2,h);
    return 2*times(t,h);
}
const I L2=log_floor(S/3);
inline R log_point(I x) {
    if(x<=0)std::abort();
    I b=S;
    int k=0;
    while(b>x){b/=2;--k;}
    while(2*b<=x){b*=2;++k;}
    I h=log_floor(quotient(x-b,S,x+b))+I(k)*L2;
    return {h+16*min(k,0),h+16*(1+max(k,0))};
}
inline R ln(R a) {
    return {log_point(a.l).l,log_point(a.h).h};
}
inline R square_div(R a,R b){
    I lo=(a.h<0?-a.h:(a.l>0?a.l:0));
    I hi=max(-a.l,a.h);
    return {quotient(lo,lo,b.h),quotient(hi,hi,b.l)+1};
}

constexpr int DEPTH=14;
constexpr int B=1<<(DEPTH-1);
constexpr I h0=4*S/B;
struct Row { R y,sy,py,ny,cosh1,cosh3; };
Row rows[2*B+1];
R LM[5];
void init() {
    for(int k=1;k<=4;k++)LM[k]=ln(pt(k*S));
    for(int j=-B;j<=B;j++){
        I y=h0*j;
        R p=exponent(y),n=exponent(-y);
        rows[B+j]={pt(y),pt(times(y,y)),p,n,(p+n)/2,(exponent(3*y)+exponent(-3*y))/2};
    }
}
struct Poly { I a,b,c; };
inline bool positive(I a,I b,I C) {
    // Test a+b*s+C*s^2 >0 on 3/125 <= s <= 1/2.
    if(a+(b/2)+(C/4)<=2)return false;
    if(a+(3*b)/125+(9*C)/15625<=2)return false;
    if(C<=0 || b+C<=0 || b+(6*C)/125>=0)return true;
    return discriminant_negative(a,b,C);
}

struct Data { U key=0; I a=0,b0=0,c0=0,b1=0,c1=0; };
constexpr int CT=17;
Data table[1<<CT];
U nv,actual,passed[DEPTH+1];
template<int M>
void evaluate(const int *ix,Data &v) {
    ++actual;
    R sum,m2,m4,A,E3,P,P1,P2,P3,Q,Q1,Q2,Q3;
    for(int i=0;i<M;i++){
        const Row &z=rows[B+ix[i]];
        sum=sum+z.y;m2=m2+z.sy;m4=m4+z.sy*z.sy;
        A=A+z.cosh1;E3=E3+z.cosh3;
        R u=z.py*z.sy,w=z.ny*z.sy;
        P=P+z.py;P1=P1+z.py*z.y;P2=P2+u;P3=P3+u*z.y;
        Q=Q+z.ny;Q1=Q1-z.ny*z.y;Q2=Q2+w;Q3=Q3-w*z.y;
    }
    const R p=ln(P),q=ln(Q);
    R L0=(p*P-P1+q*Q-Q1)/2;
    R L1=(p*P1-P2+q*Q1-Q2)/2;
    R L2=(p*P2-P3+q*Q2-Q3)/2;
    R V=(P2-square_div(P1,P)+Q2-square_div(Q1,Q))/2;
    R H=(LM[M]-ONE)*m2+(sum*sum)/M;
    R K=M*(ONE-LM[M]);
    R a=L2-V-H+d*m4+eps*(E3-M*ONE-(9*m2)/2);
    R b=A-L0-2*L1+2*H-K+c*m2;
    R C=L0+2*K-M*(c+3*d+25*eps);
    R b1=b+2*rmax*L1;
    R C1=C+rmax*(-(4*L0)/3-A+(2*M)*d+(2*pt(min(I(0),L1.l)))/3);
    v.a=a.l;v.b0=b.l;v.c0=C.l;v.b1=b1.l;v.c1=C1.l;
}
template<int M>
inline bool corner(const int *ix,const Poly &cost) {
    ++nv;
    U key=0;
    for(int i=0;i<M;i++)key=(key<<15)|U(ix[i]+B+1);
    Data &v=table[(key*U(11400714819323198485ull))>>(64-CT)];
    if(v.key!=key) {
        evaluate<M>(ix,v);
        v.key=key;
    }
    return positive(v.a-cost.a,v.b0-cost.b,v.c0-cost.c)
        && positive(v.a-cost.a,v.b1-cost.b,v.c1-cost.c);
}

template<int M>
bool certify(const int *lo,int side){
    int T=max(lo[0]+side,-lo[M-1]);
    const Row &row=rows[B+T];
    R y=row.y,w=row.sy,g=row.cosh1;
    R K0=LM[M]-ONE+ONE/M,K=K0+2*y;
    R H0=6*g*w*(K+2*ONE)+12*d*w+9*eps*(row.cosh3-ONE);
    R H1=g*(ONE+2*y*(K+2*ONE))+4*K0;
    R H2=g*(K+((2*rmax)/3)*(2*K+y*(K+2*ONE)));
    R h=pt(h0*side);
    R cost=(M*h*h)/8;
    Poly upper={(cost*H0).h,(cost*H1).h,(cost*H2).h};
    int ix[M];
    for(int bits=0;bits<(1<<M);bits++){
        for(int i=0;i<M;++i)ix[i]=lo[i]+((bits>>i)&1)*side;
        if(!corner<M>(ix,upper))return false;
    }
    return true;
}
template<int M>
void recurse(int *lo,int side,int depth){
    if(depth>0){
        if(lo[0]<0 || lo[0]+lo[M-1]+2*side<=0)return;
        for(int i=1;i<M;i++)if(lo[i]>lo[i-1])return;
    }
    if(depth>0 && certify<M>(lo,side)){passed[depth]++;return;}
    if(side==1){
        printf("UNCERTIFIED M=%d",M);
        for(int i=0;i<M;++i)printf(" %d",lo[i]);
        printf("\n");
        std::exit(1);
    }
    int ix[M];
    for(int bits=0;bits<(1<<M);bits++){
        for(int i=0;i<M;++i)ix[i]=lo[i]+((bits>>i)&1)*(side/2);
        recurse<M>(ix,side/2,depth+1);
    }
}
template<int M>
void run(){
    int ix[M]; for(int i=0;i<M;i++)ix[i]=-B;
    nv=actual=0;
    for(auto &s:table)s.key=0;
    for(int j=0;j<=DEPTH;j++)passed[j]=0;
    recurse<M>(ix,2*B,0);
    printf("M=%d, %llu corner tests (%llu computed). Terminal boxes by depth:",M,
        (unsigned long long)nv,(unsigned long long)actual);
    U tot=0;
    for(int j=0;j<=DEPTH;j++)if(passed[j]){
        tot+=passed[j];
        printf(" %d:%llu",j,(unsigned long long)passed[j]);
    }
    printf(" total=%llu\n",(unsigned long long)tot);
    std::fflush(stdout);
}
int main(){
    init();
    run<1>();run<2>();run<3>();run<4>();
}
