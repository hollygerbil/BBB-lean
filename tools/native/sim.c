#include <stdio.h>
#include <stdlib.h>
int N,C1; int W[4000][2],M[4000][2],J[4000][2],X[4000][2];
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); fscanf(f,"%d %d",&N,&C1);
  int i,b,w,m,j,x; while(fscanf(f,"%d %d %d %d %d %d",&i,&b,&w,&m,&j,&x)==6){W[i][b]=w;M[i][b]=m;J[i][b]=j;X[i][b]=x;}
  long long maxsteps=atoll(argv[2]); int rounds=atoi(argv[3]);
  long long T=1LL<<27; unsigned char*tp=calloc(T,1); long long h=T/2; int st=0; int r=0;
  for(long long s=0;s<maxsteps;s++){
    int c=tp[h]; tp[h]=W[st][c]; int xx=X[st][c]; int nx=J[st][c]; h+= M[st][c]?1:-1;
    if(h<1||h>=T-1){printf("tape out\n");return 1;}
    if(xx){ r++; printf("round %d: %s at step %lld\n",r,xx==2?"BEEP":"quiet",s); fflush(stdout);
      if(xx==2){ /* beep: (s,R) then back (s,L) */ h+=1; h-=1; }
      if(r>=rounds) return 0; }
    st=nx;
  }
  printf("step limit\n"); return 0;
}
