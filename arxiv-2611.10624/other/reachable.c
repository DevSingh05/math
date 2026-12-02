// Does instance A admit any infinite valid schedule (from the all-fresh start) that has an idle day?
// Explore ALL reachable states under moves {serve task j, idle}; no pruning except that a
// task whose remaining slack hits 0 kills the state. Then greatest fixed point for "alive".
// State: r_i in [1..a_i] = number of days (including today) within which task i must be served.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 16
static int n,a[MAXN]; static uint64_t rad[MAXN];
static uint64_t *keys; static uint8_t *alive; static uint64_t tsize,tmask,cnt=0;
static uint64_t enc(const int*r){uint64_t k=0;for(int i=0;i<n;i++)k=k*a[i]+(r[i]-1);return k+1;}
static void dec(uint64_t k,int*r){k--;for(int i=n-1;i>=0;i--){r[i]=k%a[i]+1;k/=a[i];}}
static uint64_t hh(uint64_t x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}
static int64_t lookup(uint64_t k,int ins){uint64_t i=hh(k)&tmask;while(keys[i]){if(keys[i]==k)return i;i=(i+1)&tmask;}if(!ins)return -1;keys[i]=k;cnt++;if(cnt*2>tsize){fprintf(stderr,"table full\n");exit(2);}return -(int64_t)i-2;}
// successor by move j (j==n: idle). returns 0 if illegal
static int succ(const int*r,int j,int*o){for(int i=0;i<n;i++){if(i==j)o[i]=a[i];else{if(r[i]<2)return 0;o[i]=r[i]-1;}}return 1;}
int main(int argc,char**argv){
  int lg=atoi(argv[1]); n=argc-2; for(int i=0;i<n;i++)a[i]=atoi(argv[i+2]);
  tsize=1ULL<<lg;tmask=tsize-1;keys=calloc(tsize,8);
  uint64_t *queue=malloc((tsize/2+2)*8); uint64_t qh=0,qt=0;
  int r[MAXN],o[MAXN]; for(int i=0;i<n;i++)r[i]=a[i];
  uint64_t k0=enc(r); lookup(k0,1); queue[qt++]=k0;
  while(qh<qt){ uint64_t k=queue[qh++]; dec(k,r);
    for(int j=0;j<=n;j++){ if(!succ(r,j,o))continue; uint64_t k2=enc(o); int64_t t=lookup(k2,1); if(t<=-2)queue[qt++]=k2; } }
  printf("reachable states (all moves incl. idle): %llu\n",(unsigned long long)cnt);
  alive=malloc(tsize); memset(alive,1,tsize);
  int changed=1,pass=0; uint64_t na=cnt;
  while(changed){ changed=0; pass++;
    for(uint64_t q=0;q<qt;q++){ uint64_t k=queue[q]; int64_t s=lookup(k,0); if(!alive[s])continue; dec(k,r); int any=0;
      for(int j=0;j<=n&&!any;j++){ if(!succ(r,j,o))continue; int64_t t=lookup(enc(o),0); if(alive[t])any=1; }
      if(!any){alive[s]=0;changed=1;na--;} } }
  printf("alive states: %llu (passes %d); start alive: %d\n",(unsigned long long)na,pass,alive[lookup(k0,0)]);

  // Buchi check: is there an infinite path of alive states from the start using idle infinitely often?
  // index alive states reachable from start
  uint32_t *idx=malloc(tsize*4); uint64_t *q2=malloc((na+2)*8); uint64_t h2=0,t2=0; memset(idx,0xff,tsize*4);
  int64_t s0=lookup(k0,0); if(!alive[s0]){printf("RESULT: unschedulable\n");return 0;}
  idx[s0]=0;q2[t2++]=k0;
  while(h2<t2){ uint64_t k=q2[h2++]; dec(k,r); for(int j=0;j<=n;j++){ if(!succ(r,j,o))continue; uint64_t k2=enc(o); int64_t t=lookup(k2,0); if(!alive[t])continue; if(idx[t]==0xffffffffu){idx[t]=t2;q2[t2++]=k2;} } }
  uint64_t K=t2; printf("alive states reachable from start: %llu\n",(unsigned long long)K);
  // edges
  uint32_t *eto=malloc(K*(n+1)*4); uint8_t *eidle=malloc(K*(n+1)); uint32_t *deg=calloc(K+1,4);
  for(uint64_t v=0;v<K;v++){ dec(q2[v],r); int d=0; for(int j=0;j<=n;j++){ if(!succ(r,j,o))continue; int64_t t=lookup(enc(o),0); if(!alive[t])continue; eto[v*(n+1)+d]=idx[t]; eidle[v*(n+1)+d]=(j==n); d++; } deg[v]=d; }
  // reverse CSR
  uint64_t *rs=calloc(K+2,8); for(uint64_t v=0;v<K;v++)for(uint32_t d=0;d<deg[v];d++)rs[eto[v*(n+1)+d]+1]++;
  for(uint64_t v=0;v<K;v++)rs[v+1]+=rs[v]; uint32_t *rv=malloc((rs[K]+1)*4); uint64_t *fill=malloc((K+1)*8); memcpy(fill,rs,(K+1)*8);
  for(uint64_t v=0;v<K;v++)for(uint32_t d=0;d<deg[v];d++)rv[fill[eto[v*(n+1)+d]]++]=v;
  uint8_t *Z=malloc(K),*Y=malloc(K); memset(Z,1,K); uint32_t *bq=malloc(K*4); uint64_t zc=K; int it=0;
  while(1){ it++; memset(Y,0,K); uint64_t bh=0,bt=0;
    for(uint64_t v=0;v<K;v++){ if(!Z[v])continue; for(uint32_t d=0;d<deg[v];d++){ uint32_t t=eto[v*(n+1)+d]; if(eidle[v*(n+1)+d]&&Z[t]){ Y[v]=1; bq[bt++]=v; break; } } }
    while(bh<bt){ uint32_t v=bq[bh++]; for(uint64_t e=rs[v];e<rs[v+1];e++){ uint32_t u=rv[e]; if(Z[u]&&!Y[u]){Y[u]=1;bq[bt++]=u;} } }
    // also Y must be closed: states in Y are those in Z that can reach an idle edge into Z -- but path must stay in Z: predecessors restricted to Z (done)
    uint64_t yc=bt; if(yc==zc)break; memcpy(Z,Y,K); zc=yc; if(zc==0)break; }
  printf("Buchi fixed point: %llu states can idle infinitely often (iterations %d); start in set: %d\n",(unsigned long long)zc,it,zc?Z[0]:0);
  printf((zc&&Z[0])? "RESULT: a valid schedule with infinitely many idle days exists (A + (M) schedulable for some M)\n" : "RESULT: NO valid schedule has infinitely many idle days => A + (M) unschedulable for every M\n");
  return 0;
}
