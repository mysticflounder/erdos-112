// circulant search: digraph on Z_N with connection set S (S cap -S = 0); want alpha<n and tt<m
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
int N,n,m; u64 FULL;
static inline u64 rot(u64 x,int k){k%=N; if(!k) return x; return ((x<<k)|(x>>(N-k)))&FULL;}
u64 out[64],adj[64];
int hasind(u64 c,int need,int last){ if(need==0) return 1; if(__builtin_popcountll(c)<need) return 0;
 while(c){int x=__builtin_ctzll(c); c&=c-1; if(hasind(c&~adj[x],need-1,x)) return 1; if(__builtin_popcountll(c)<need) return 0;} return 0;}
int hastt(u64 c,int need){ if(need==0) return 1; if(__builtin_popcountll(c)<need) return 0; u64 d=c; while(d){int x=__builtin_ctzll(d); d&=d-1; if(hastt(c&out[x],need-1)) return 1;} return 0;}
int half; long found=0; int S[64];
void set(int k){u64 s=0; for(int i=1;i<=half;i++){ if(S[i]==1) s|=1ULL<<i; if(S[i]==2) s|=1ULL<<(N-i);} for(int x=0;x<N;x++) out[x]=rot(s,x);
 u64 t=0; for(int i=1;i<=half;i++) if(S[i]) t|=(1ULL<<i)|(1ULL<<(N-i)); for(int x=0;x<N;x++) adj[x]=rot(t,x);}
int main(int c,char**v){N=atoi(v[1]);n=atoi(v[2]);m=atoi(v[3]);FULL=(N==64)?~0ULL:((1ULL<<N)-1);half=(N-1)/2;
 // odometer DFS with TT pruning; S[1..]
 // iterative recursion
 int i=1; memset(S,-1,sizeof S);
 while(i>0){ S[i]++; if(S[i]>2){S[i]=-1;i--;continue;} for(int j=i+1;j<=half;j++) S[j]=0; set(0);
  if(S[i]&&hastt(out[0],m-1)) {for(int j=i+1;j<=half;j++) S[j]=-1; continue;}
  for(int j=i+1;j<=half;j++) S[j]=-1;
  if(i<half){ // independence pruning: treat undecided as arcs
    u64 t=0; for(int j=1;j<=half;j++) if(j>i||S[j]) t|=(1ULL<<j)|(1ULL<<(N-j)); for(int x=0;x<N;x++) adj[x]=rot(t,x);
    if(N%2==0){} 
    if(hasind(FULL&~adj[0]&~1ULL,n-1,0)) continue; i++; continue;}
  for(int j=i+1;j<=half;j++) S[j]=0; set(0);
  if(hasind(FULL&~adj[0]&~1ULL,n-1,0)) continue;
  found++; if(found==1){printf("N=%d (%d,%d): S={",N,n,m); for(int j=1;j<=half;j++){ if(S[j]==1)printf("%d ",j); if(S[j]==2)printf("%d ",N-j);} printf("}\n"); fflush(stdout); return 0;}
 }
 printf("N=%d (%d,%d): none\n",N,n,m); return 0;}
