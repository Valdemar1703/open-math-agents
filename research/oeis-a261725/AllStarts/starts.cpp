// Explore the finite-start tree for a greedy no-carry decimal scan.
// For a child, only a bounded window before its first mark needs saving.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cassert>
#include <vector>
#include <cstdint>
#include <ctime>
using std::min;
using std::max;
constexpr int pow10(int d){return d==0?1:10*pow10(d-1);}
using Count=std::int64_t;
struct Child {int before,y;};
template<int D> struct Tree {
 static constexpr int N=pow10(D);
 std::vector<int> seen,trail;
 int size=0,mex=0,cap,winner=-1;
 Count steps=0,nodes=0,isdead=0,equal=0;
 int da=0;
 Tree(int m):seen(N),trail(N),cap(m){}
 template<int j> inline int down(int x) const {
    if constexpr(j<0)return -1;
    else {constexpr int h=pow10(j);
      if(x>=h && x/h%10 && !seen[x-h])return x-h;
      return down<j-1>(x);
    }
 }
 template<int j> inline int up(int x) const {
    if constexpr(j>=D)return -1;
    else {constexpr int h=pow10(j);
      if(x/h%10!=9 && !seen[x+h])return x+h;
      return up<j+1>(x);
    }
 }
 int next(int x)const{int y=down<D-1>(x);return y<0?up<0>(x):y;}
 void mark(int x){
    assert(seen[x]==0);
    trail[size++]=x;seen[x]=size;
    while(mex<N && seen[mex])++mex;
 }
 void rollback(int n){
    assert(size>=n);
    while(size>n){int x=trail[--size];seen[x]=0;mex=min(mex,x);}
 }
 void dfs(int x,int keep,int dep){
    ++nodes;
    da=max(da,dep);
    int h=size;
    while(mex<cap){
        int y=next(trail[size-1]);
        if(y<0)break;
        mark(y);
    }
    steps+=size-h;
    if(mex<cap){
        ++isdead;
        if(winner<0 || mex+1<cap){cap=mex+1;winner=x;equal=0;}
        ++equal;
        if(equal<=25){
          std::printf("min %d start %d end %d length %d nodes %lld steps %lld sec %.2f\n",mex,x,trail[size-1],size+dep,(long long)nodes,(long long)steps, double(clock())/CLOCKS_PER_SEC);
          std::fflush(stdout);
        }
    }
    Child kids[D+1];int n=0;
    for(int q=1;q<N;q*=10)if(x<9*q){
       int y=x+q;int r=seen[y];
       // A top child has x as smallest neighbor. A premark of this child
       // has no effect unless the old walk reaches the child.
       // The test r<size also drops a last child, already covered on descent.
       if(r>0 && r<size)kids[n++]={r-1,y};
    }
    std::sort(kids,kids+n,[](Child a,Child b){return a.before>b.before;});
    for(int i=0;i<n;++i){
        auto [p,y]=kids[i];
        assert(p>=keep && p>=1 && seen[y]==p+1);
        rollback(p);
        int safe=max(keep,p-9*D);
        int mem[9*D+1];
        for(int j=safe;j<p;j++)mem[j-safe]=trail[j];
        seen[y]=-1;
        while(mex<N && seen[mex])++mex;
        dfs(y,safe,dep+1);
        assert(size==safe && seen[y]==-1);
        seen[y]=0;mex=min(mex,y);
        for(int j=safe;j<p;++j)mark(mem[j-safe]);
    }
    rollback(keep);
 }
 void run(){
    mark(0);
    dfs(0,1,0);
    std::printf("finished d %d, guaranteed [0,%d) witness %d, listed minimal starts %lld, visited tree nodes %lld, forward steps %lld, depth %d, sec %.2f\n",D,cap-(winner>=0),winner,(long long)equal,(long long)nodes,(long long)steps,da,double(clock())/CLOCKS_PER_SEC);
    std::fflush(stdout);
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 1;
 int d=std::atoi(argv[1]),m=std::atoi(argv[2]);
 if(d<1||d>8||m<=0||m>pow10(d))return 1;
 #define CASE(i) case i: Tree<i>(m).run();break
 switch(d){CASE(1);CASE(2);CASE(3);CASE(4);CASE(5);CASE(6);CASE(7);CASE(8);}
}
