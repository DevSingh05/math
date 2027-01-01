// Exhaustive comparison of all pairs of isogeny classes (conductor < 500000).
// For each pair i<j: first index t (0..24) of a prime p_t not dividing N_i N_j with a_p(i) != a_p(j);
// t = 25 if no such prime below 100.  Outputs the histogram over all pairs and lists every pair with t >= KEEP.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <arm_neon.h>
#define NP 25
static long n, npad; static uint8_t *col[NP];
static int KEEP, NT;
typedef struct { int id; unsigned long long hist[NP+1]; long nkeep, cap; int32_t *keep; } targ;
static long nexti = 0; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static inline int firstdiff(long i, long j){
  for(int t=0;t<NP;t++){ uint8_t x=col[t][i], y=col[t][j]; if(x!=255 && y!=255 && x!=y) return t; }
  return NP;
}
static void *work(void *v){
  targ *a=(targ*)v; uint8_t one=1; uint8x16_t ones=vdupq_n_u8(one), ff=vdupq_n_u8(255);
  for(;;){
    pthread_mutex_lock(&mu); long i0=nexti; nexti+=256; pthread_mutex_unlock(&mu);
    if(i0>=n) break; long i1=i0+256; if(i1>n) i1=n;
    for(long i=i0;i<i1;i++){
      uint8_t xi[NP]; for(int t=0;t<NP;t++) xi[t]=col[t][i];
      long jb=((i+1)+15)/16*16;                       // first full block
      for(long j=i+1;j<jb && j<n;j++){ int t=firstdiff(i,j); a->hist[t]++; if(t>=KEEP && a->nkeep<a->cap){a->keep[3*a->nkeep]=i;a->keep[3*a->nkeep+1]=j;a->keep[3*a->nkeep+2]=t;a->nkeep++;} else if(t>=KEEP) a->nkeep++; }
      for(long j=jb;j<npad;j+=16){
        uint8x16_t acc=vdupq_n_u8(255); int cnt=16; int t;
        if(j+16>n){ // last block: mask padding
          uint8_t m[16]; for(int k=0;k<16;k++) m[k]=(j+k<n)?255:0; acc=vld1q_u8(m); cnt=0; for(int k=0;k<16;k++) cnt+=(j+k<n);
        }
        for(t=0;t<NP;t++){
          if(xi[t]==255) continue;                    // prime bad for i: no condition
          uint8x16_t y=vld1q_u8(col[t]+j);
          uint8x16_t ok=vorrq_u8(vceqq_u8(y,vdupq_n_u8(xi[t])), vceqq_u8(y,ff));
          acc=vandq_u8(acc,ok);
          int c=vaddvq_u8(vandq_u8(acc,ones));
          a->hist[t]+= (unsigned long long)(cnt-c); cnt=c;
          if(c==0) break;
        }
        if(cnt){ // survivors of all 25 primes
          a->hist[NP]+=cnt;
        }
        if(t>=KEEP || cnt){ // some pair in this block has first index >= KEEP : rescan scalar
          for(int k=0;k<16 && j+k<n;k++){ int tt=firstdiff(i,j+k); if(tt>=KEEP){ if(a->nkeep<a->cap){a->keep[3*a->nkeep]=i;a->keep[3*a->nkeep+1]=j+k;a->keep[3*a->nkeep+2]=tt;} a->nkeep++; } }
        }
      }
    }
  }
  return NULL;
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); KEEP=atoi(argv[2]); NT=atoi(argv[3]);
  long hdr[2]; fread(hdr,8,2,f); n=hdr[0]; npad=hdr[1];
  if(argc>5){ long lim=atol(argv[5]); if(lim<n){ n=lim; } }
  for(int t=0;t<NP;t++){ col[t]=malloc(hdr[1]+32); fread(col[t],1,hdr[1],f); }
  if(n<hdr[0]){ npad=(n+15)/16*16; }
  pthread_t th[64]; targ ta[64];
  for(int k=0;k<NT;k++){ memset(&ta[k],0,sizeof(targ)); ta[k].id=k; ta[k].cap=20000000; ta[k].keep=malloc(sizeof(int32_t)*3*ta[k].cap); pthread_create(&th[k],NULL,work,&ta[k]); }
  unsigned long long hist[NP+1]; memset(hist,0,sizeof(hist)); long nk=0;
  FILE*o=fopen(argv[4],"wb");
  for(int k=0;k<NT;k++){ pthread_join(th[k],NULL); for(int t=0;t<=NP;t++) hist[t]+=ta[k].hist[t]; nk+=ta[k].nkeep; long w=ta[k].nkeep<ta[k].cap?ta[k].nkeep:ta[k].cap; fwrite(ta[k].keep,sizeof(int32_t)*3,w,o); }
  fclose(o);
  unsigned long long tot=0; for(int t=0;t<=NP;t++){ printf("hist %d %llu\n",t,hist[t]); tot+=hist[t]; }
  printf("total_pairs %llu expected %llu\nkept(t>=%d) %ld\n",tot,(unsigned long long)n*(n-1)/2,KEEP,nk);
  return 0;
}
