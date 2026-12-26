// Prime products bounding the height of any fifth row under the pair square-class test.
// Input is seeds.py in compact validated form. Assertions must be enabled.
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <vector>
#include <array>
#include <algorithm>
using namespace std;
using ll=long long;
struct Grid {ll root[4][5];vector<int> primes[5],aligned[5];};
bool read(Grid &g,FILE*f){
  char buf[128];
  for(int i=0;i<9;i++)if(fscanf(f,"%127s",buf)!=1)return false;
  for(auto&r:g.root)for(auto&x:r){int k=fscanf(f,"%lld",&x);assert(k==1&&x>0);}
  return true;
}
bool prime(int p){
  if(p<2)return false;
  for(int q=2;q*q<=p;q++)if(p%q==0)return false;
  return true;
}

struct Field{
 int p;
 vector<int> roots,sq,chi;
 int R[10],cnt[1024],tab[1024];
 void init(int P){
    p=P;roots.assign(2*p,-1);chi.assign(2*p,1);sq.resize(p/2+1);
    for(int r=0;r<=p/2;r++){
       int z=r*r%p;sq[r]=z;
       roots[z]=roots[p+z]=r;chi[z]=chi[p+z]=0;
    }
 }
 int reduce(int w)const{
    for(int k=9;k>=0;k--)if(w>>k&1)w^=R[k];
    return w;
 }
 void add(int v){
    int u=reduce(v);if(!u)return;
    for(int k=9;k>=0;k--)if(u>>k&1){R[k]=u;return;}
 }
 int signature(const int*z)const{
    int w=0;
    for(int i=0,e=0;i<5;i++)for(int j=i+1;j<5;j++,e++)
       w|=chi[z[i]+z[j]]<<e;
    return tab[w];
 }
 void test(Grid&g){
    int B[5],r[4][5];
    for(int j=0;j<5;j++){
       for(int i=0;i<4;i++)r[i][j]=int(g.root[i][j]%p);
       B[j]=r[0][j]*r[0][j]%p;
    }
    int s[5]{};
    for(int i=0,e=0;i<5;i++)for(int j=i+1;j<5;j++,e++){
       if(B[i]==B[j])return;
       s[i]|=chi[p+B[j]-B[i]]<<e;
       s[j]|=chi[p+B[i]-B[j]]<<e;
    }
    fill(R,R+10,0);add(1023);
    for(int k:s)add(k);
    tab[0]=0;
    for(int j=0;j<10;j++){
       int u=reduce(1<<j);
       for(int l=0;l<(1<<j);l++)tab[l+(1<<j)]=tab[l]^u;
    }
    for(int j=1;j<5;j++)B[j]=(p+B[j]-B[0])%p;
    B[0]=0;
    fill(cnt,cnt+1024,0);cnt[0]++; // The projective point at infinity.
    int z[5];
    for(int d=0;d<=p/2;d++){
       int t=sq[d];z[0]=d;
       z[1]=roots[t+B[1]];if(z[1]<0)continue;
       z[2]=roots[t+B[2]];if(z[2]<0)continue;
       z[3]=roots[t+B[3]];if(z[3]<0)continue;
       z[4]=roots[t+B[4]];if(z[4]<0)continue;
       cnt[signature(z)]++;
    }
    int varying=0;
    for(int k=1;k<16;k++){
       int z=0;
       for(int j=0;j<4;j++)if(k>>j&1)z^=s[j];
       if(z==0||z==1023)varying|=(1<<k);
    }
    for(int i=0;i<5;i++){
       int u=i==4?0:signature(r[i]);
       assert(cnt[u]>0);
       if(cnt[u]!=1)continue;
       g.primes[i].push_back(p);
       int nonzero=31;
       if(i<4)for(int j=0;j<5;j++)if(!r[i][j])nonzero^=1<<j;
       bool ok=true;
       for(int k=1;k<16;k++)if((varying>>k&1)&&(k&nonzero)&&(k&nonzero)!=nonzero){ok=false;break;}
       if(ok)g.aligned[i].push_back(p);
    }
 }
};
int main(int argc,char**argv){
 if(argc<2)return 1;
 int L=atoi(argv[1]);assert(L>=11&&L<=40000);
 int last=argc>=3?atoi(argv[2]):426;
 FILE*in=fopen(argc>=4?argv[3]:"records.txt","r");assert(in);
 vector<Grid>grids(last);
 for(auto &g:grids){bool ok=read(g,in);assert(ok);}
 fclose(in);
 Field c;
 for(int p=3;p<=L;p+=2)if(prime(p)){
   c.init(p);
   for(auto&g:grids)c.test(g);
   if(p==997||p==4999||p==9973||p==19997||p==29989){
     printf("prime %d sec %.2f\n",p,double(clock())/CLOCKS_PER_SEC);
     fflush(stdout);
   }
 }
 FILE*out=fopen("height_primes.txt","w");assert(out);
 int lo=L,hi=0;
 for(auto&g:grids)for(auto&v:g.primes){
   for(auto p:v)fprintf(out,"%d ",p);
   fprintf(out,"\n");
   lo=min(lo,int(v.size()));hi=max(hi,int(v.size()));
 }
 fclose(out);
 out=fopen("height_aligned.txt","w");assert(out);
 for(auto&g:grids)for(auto&v:g.aligned){
   for(auto p:v)fprintf(out,"%d ",p);
   fprintf(out,"\n");
 }
 fclose(out);
 printf("grid count %d last bound %d prime counts %d-%d sec %.2f\n",last,L,lo,hi,double(clock())/CLOCKS_PER_SEC);
}
