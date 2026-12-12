// Records of s(q)=u+v over "cone points": u=qe+m>0, v=q*pi+n>0 minimal, 1/4<u/v<e/2.
// mode 0: Gamma_0 lattice (4|q, m,n free).  mode 1: free family (q free, n in 4Z).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int c,char**a){
  uint64_t E=strtoull(a[1],0,10),P=strtoull(a[2],0,10),P4=strtoull(a[3],0,10);
  int mode=atoi(a[4]); uint64_t lim=strtoull(a[5],0,10);
  const double S=1.0/18446744073709551616.0, hi=1.3591409142295225;
  double best=10; uint64_t step=mode?1:4;
  for(uint64_t q=step;q<=lim;q+=step){
    uint64_t fe=q*E, fp=mode? q*P4 : q*P;
    double sc=mode?4.0:1.0;
    double u=fe*S, v=sc*(fp*S);
    if(u+v<best && 4*u>v && u<hi*v){best=u+v; printf("%llu + %.6e %.4f\n",(unsigned long long)q,best,u/v);}
    u=1.0-u; v=sc-v;
    if(u+v<best && 4*u>v && u<hi*v){best=u+v; printf("%llu - %.6e %.4f\n",(unsigned long long)q,best,u/v);}
  }
  return 0;}
