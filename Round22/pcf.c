// Polynomial continued fraction search:  x = a(0) + b(1)/(a(1) + b(2)/(a(2) + ...)),
// a(n) = a0 + a1 n + a2 n^2,  b(n) = b0 + b1 n + b2 n^2 + b3 n^3 + b4 n^4, small integer coefficients.
// Limits are matched (long double, relative 3e-15) against Moebius images of a list of constants.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef long double LD;
typedef struct { LD v; int ci,A,B,C,D; } T;
static T *tg; static int nt, nc; static char names[128][64];
static int lookup(LD x, LD tol){ int lo=0,hi=nt-1; LD a=x-tol*fabsl(x), b=x+tol*fabsl(x); if(a>b){LD t=a;a=b;b=t;}
  while(lo<hi){int m=(lo+hi)/2; if(tg[m].v<a) lo=m+1; else hi=m;}
  if(lo<nt && tg[lo].v>=a && tg[lo].v<=b) return lo; return -1; }
int main(int argc,char**argv){
  int Ra=atoi(argv[1]), Rb=atoi(argv[2]), part=atoi(argv[3]), nparts=atoi(argv[4]); int degb=atoi(argv[5]);
  FILE*f=fopen("targets.txt","r"); fscanf(f,"%d %d",&nt,&nc); for(int i=0;i<nc;i++) fscanf(f,"%63s",names[i]);
  tg=malloc(sizeof(T)*nt); for(int i=0;i<nt;i++){ fscanf(f,"%Lf %d %d %d %d %d",&tg[i].v,&tg[i].ci,&tg[i].A,&tg[i].B,&tg[i].C,&tg[i].D);} fclose(f);
  long tested=0, conv=0; const int N1=300,N2=450;
  int b3lo=degb>=3?-Rb:0,b3hi=degb>=3?Rb:0,b4lo=degb>=4?-Rb:0,b4hi=degb>=4?Rb:0;
  for(int a2=-Ra;a2<=Ra;a2++){ if(((a2+Ra)%nparts)!=part) continue;
  for(int a1=-Ra;a1<=Ra;a1++) for(int a0=-Ra;a0<=Ra;a0++)
  for(int b4=b4lo;b4<=b4hi;b4++) for(int b3=b3lo;b3<=b3hi;b3++) for(int b2=-Rb;b2<=Rb;b2++) for(int b1=-Rb;b1<=Rb;b1++) for(int b0=-Rb;b0<=Rb;b0++){
    if(!b0&&!b1&&!b2&&!b3&&!b4) continue; if(!a0&&!a1&&!a2) continue;
    tested++;
    LD p0=1,p1=a0,q0=0,q1=1, x1=0; int ok=1;
    for(int n=1;n<=N2;n++){
      LD an=a0+n*(a1+(LD)n*a2), bn=b0+n*(b1+n*(b2+n*(b3+(LD)n*b4)));
      if(bn==0){ok=0;break;}                       // terminating: rational
      LD p2=an*p1+bn*p0, q2=an*q1+bn*q0; p0=p1;p1=p2;q0=q1;q1=q2;
      LD s=fabsl(q1)+fabsl(p1); if(s>1e2000L){p0/=s;p1/=s;q0/=s;q1/=s;} if(s==0){ok=0;break;}
      if(n==N1){ if(q1==0){ok=0;break;} x1=p1/q1; }
    }
    if(!ok||q1==0) continue; LD x2=p1/q1; if(!isfinite((double)x2)||x2==0) continue;
    if(fabsl(x2-x1)>1e-16L*fabsl(x2)) continue;     // not converged to working precision
    conv++;
    int k=lookup(x2,3e-15L);
    if(k>=0) printf("HIT %s  (%d%+d*c)/(%d%+d*c)  a=[%d,%d,%d] b=[%d,%d,%d,%d,%d]  x=%.18Lg\n",names[tg[k].ci],tg[k].A,tg[k].B,tg[k].C,tg[k].D,a0,a1,a2,b0,b1,b2,b3,b4,x2);
  }}
  fprintf(stderr,"part %d: tested %ld, converged %ld\n",part,tested,conv); return 0; }
