// Crack-A search: factorial-rate polynomial continued fractions  x = a(0) + b(1)/(a(1) + b(2)/(a(2) + ...)),
// deg b <= 2 deg a - 1 (the regime where convergence is super-geometric, i.e. the arithmetic of E-function values).
// a(n) of exact degree da with positive leading coefficient, b(n) of degree <= db.  Limits matched against targets.txt.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long double LD;
typedef struct { LD v; int ci,A,B,C,D; } T;
static T *tg; static int nt, nc; static char names[160][64];
static int lookup(LD x, LD tol){ int lo=0,hi=nt-1; LD a=x-tol*fabsl(x), b=x+tol*fabsl(x); if(a>b){LD t=a;a=b;b=t;}
  while(lo<hi){int m=(lo+hi)/2; if(tg[m].v<a) lo=m+1; else hi=m;}
  if(lo<nt && tg[lo].v>=a && tg[lo].v<=b) return lo; return -1; }
int main(int argc,char**argv){
  int da=atoi(argv[1]), Ra=atoi(argv[2]), db=atoi(argv[3]), Rb=atoi(argv[4]), part=atoi(argv[5]), nparts=atoi(argv[6]);
  FILE*f=fopen("targets.txt","r"); if(fscanf(f,"%d %d",&nt,&nc)!=2) return 1; for(int i=0;i<nc;i++) if(fscanf(f,"%63s",names[i])!=1) return 1;
  tg=malloc(sizeof(T)*nt); for(int i=0;i<nt;i++){ if(fscanf(f,"%Lf %d %d %d %d %d",&tg[i].v,&tg[i].ci,&tg[i].A,&tg[i].B,&tg[i].C,&tg[i].D)!=6) return 1;} fclose(f);
  long tested=0, conv=0; const int N1=70,N2=110;
  int a[4]={0,0,0,0}, b[6]={0,0,0,0,0,0}; long idx=0;
  int alo[4],ahi[4],blo[6],bhi[6];
  for(int i=0;i<4;i++){ if(i<da){alo[i]=-Ra;ahi[i]=Ra;} else if(i==da){alo[i]=1;ahi[i]=Ra;} else {alo[i]=ahi[i]=0;} }
  for(int i=0;i<6;i++){ if(i<=db){blo[i]=-Rb;bhi[i]=Rb;} else {blo[i]=bhi[i]=0;} }
  for(a[3]=alo[3];a[3]<=ahi[3];a[3]++) for(a[2]=alo[2];a[2]<=ahi[2];a[2]++) for(a[1]=alo[1];a[1]<=ahi[1];a[1]++) for(a[0]=alo[0];a[0]<=ahi[0];a[0]++){
   if((idx++ % nparts)!=part) continue;
   for(b[5]=blo[5];b[5]<=bhi[5];b[5]++) for(b[4]=blo[4];b[4]<=bhi[4];b[4]++) for(b[3]=blo[3];b[3]<=bhi[3];b[3]++)
   for(b[2]=blo[2];b[2]<=bhi[2];b[2]++) for(b[1]=blo[1];b[1]<=bhi[1];b[1]++) for(b[0]=blo[0];b[0]<=bhi[0];b[0]++){
    if(!b[0]&&!b[1]&&!b[2]&&!b[3]&&!b[4]&&!b[5]) continue;
    tested++;
    LD p0=1,p1=a[0],q0=0,q1=1,x1=0; int ok=1;
    for(int n=1;n<=N2;n++){
      LD an=a[0]+n*(a[1]+n*(a[2]+(LD)n*a[3])), bn=b[0]+n*(b[1]+n*(b[2]+n*(b[3]+n*(b[4]+(LD)n*b[5]))));
      if(bn==0){ok=0;break;}
      LD p2=an*p1+bn*p0, q2=an*q1+bn*q0; p0=p1;p1=p2;q0=q1;q1=q2;
      LD s=fabsl(q1)+fabsl(p1); if(s>1e2000L){p0/=s;p1/=s;q0/=s;q1/=s;} if(s==0){ok=0;break;}
      if(n==N1){ if(q1==0){ok=0;break;} x1=p1/q1; }
    }
    if(!ok||q1==0) continue; LD x2=p1/q1; if(!isfinite((double)x2)||x2==0) continue;
    if(fabsl(x2-x1)>4e-18L*fabsl(x2)) continue;
    conv++;
    int k=lookup(x2,2e-16L);
    if(k>=0){ printf("HIT %s  (%d%+d*c)/(%d%+d*c)  a=[%d,%d,%d,%d] b=[%d,%d,%d,%d,%d,%d]  x=%.19Lg\n",names[tg[k].ci],tg[k].A,tg[k].B,tg[k].C,tg[k].D,a[0],a[1],a[2],a[3],b[0],b[1],b[2],b[3],b[4],b[5],x2); fflush(stdout);} 
  }}
  fprintf(stderr,"da=%d Ra=%d db=%d Rb=%d part %d: tested %ld, converged %ld\n",da,Ra,db,Rb,part,tested,conv); return 0; }
