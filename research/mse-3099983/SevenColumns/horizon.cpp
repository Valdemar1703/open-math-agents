// Bounded-denominator check for columns of square-additive grids.
// Input from seven.py. See Seven.md for the factor-pair argument.
#include <cstdint>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <numeric>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <chrono>
#include <utility>
using namespace std;
using ll=int64_t;
struct Pair{int a,b;};
vector<Pair>rat;
void setup(int B){
  for(int a=1;a<=B;a++)for(int b=1;b<=B/a;b++)
    if(gcd(a,b)==1)rat.push_back({a,b});
}

constexpr int S=402,K=32;
struct Prime{
 int p,inv[S],sq[S];vector<uint16_t> frac;
 void init(int z){
   p=z;fill_n(sq,p,0);inv[0]=0;inv[1]=1;
   for(int i=2;i<p;i++)inv[i]=p-p/i*inv[p%i]%p;
   for(int i=0;i*2<p;i++)sq[i*i%p]=1;
   for(auto r:rat)frac.push_back((r.a%p)*inv[r.b%p]%p);
 }
};
vector<Prime> fields;
struct Filter{
 int p,score;
 bool ok[S];
 const uint16_t *idx;
 bool init(const Prime&f,const ll *w){
   p=f.p;
   int t[4];
   for(int i=0;i<4;i++){
     t[i]=int(w[i]%p);t[i]=t[i]*t[i]%p;
     for(int k=0;k<i;k++)if(t[k]==t[i])return false;
   }
   int g1=(t[2]+p-t[0])%p,g2=(t[3]+p-t[0])%p;
   int d=(t[1]+p-t[0])%p;
   idx=f.frac.data();
   ok[0]=true;
   int y=1;
   for(int b=1;b<p;b++){
      int x=(d*f.inv[b]+p-b)%p;
      x=(x*x)%p*f.inv[4]%p;
      ok[b]=f.sq[(x+g1)%p]&&f.sq[(x+g2)%p];
      y+=ok[b];
   }
   score=10000*y/p;
   return true;
 }
};
ll tested,hits;
ofstream out;
struct Lines{
 int id;
 Filter F[90];
 int order[90];
 ll plus[6],minus[6];
 void run(const ll*w,istream& in){
   
   int n=0;
   for(const auto&f:fields)if(F[n].init(f,w))n++;
   assert(n>=K);
   iota(order,order+n,0);
   sort(order,order+n,[&](int a,int b){return F[a].score<F[b].score;});
   int m;in>>m;assert(in && m>0);
   while(m-->0){ll c;in>>c;assert(in && c>0 && c<14000000000LL);test(c);}
 }
 void test(ll c){
   tested+=rat.size();
   int mult[K];
   for(int i=0;i<K;i++)mult[i]=int(c%F[order[i]].p);
   bool pass[3][S];const uint16_t *h[3];
   for(int i=0;i<3;i++){
     auto &f=F[order[i]];h[i]=f.idx;
     for(int j=0;j<f.p;j++)pass[i][j]=f.ok[j*mult[i]%f.p];
   }
   for(int z=0;z<int(rat.size());z++){
     if(!pass[0][h[0][z]]||!pass[1][h[1][z]]||!pass[2][h[2][z]])continue;
     int i=3;
     for(;i<K;i++){
       auto&f=F[order[i]];
       if(!f.ok[mult[i]*f.idx[z]%f.p])break;
     }
     if(i!=K)continue;
     int a=rat[z].a,b=rat[z].b;
     bool old=false;
     for(int j=0;j<6;j++)old|=c*a==b*plus[j]||c*a==b*minus[j];
     if(old)continue;
     hits++;
     out<<id<<" "<<c<<" "<<a<<" "<<b<<"\n";
   }
 }

};
int main(int argc,char**argv){
 if(argc<4)return 1;
 auto t=chrono::steady_clock::now();
 int B=atoi(argv[3]);assert(B>0&&B<=200000);setup(B);
 ifstream in(argv[1]);out.open(argv[2]);
 assert(in && out);
 for(int p=13;p<S;p+=2){
   bool prime=true;
   for(int a=3;a*a<=p;a+=2)if(p%a==0){prime=false;break;}
   if(!prime)continue;
   Prime f{};f.init(p);fields.push_back(move(f));
 }
 Lines s;ll U[4];int count=0;
 while(in>>s.id){
   assert(s.id==count);++count;
   for(auto&w:U)in>>w;for(int j=0;j<6;j++)in>>s.plus[j]>>s.minus[j];
   s.run(U,in);
   if(s.id%10==0)cerr<<"id "<<s.id<<", "<<tested<<" trials, "<<hits<<" survivors, "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<" s"<<endl;
 }
 assert(in.eof() && count==83);
 assert(tested==66248LL*rat.size());
 cerr<<"done "<<tested<<" trials, "<<hits<<" survivors, "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<" s"<<endl;
}
