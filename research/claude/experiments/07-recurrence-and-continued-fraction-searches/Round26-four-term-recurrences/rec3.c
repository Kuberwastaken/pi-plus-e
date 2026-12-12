// Search S-A: four-term recurrences  d(n) u_{n+1} = a(n) u_n + b(n) u_{n-1} + c(n) u_{n-2}  with small integer polynomial
// coefficients.  Two directions are computed in long double:
//   v      = limit of (u1_n : u2_n : u3_n) for the three fundamental solutions (type II: simultaneous approximation), and
//   lambda = initial vector of the minimal solution, by backward recurrence (type I: one small linear form).
// A direction is a HIT for a triple (1,x,y) if it is the image of (1,x,y) under a rational 3x3 matrix with entries |.|<=X
// (rank 3).  A hit for (1,e,pi) would be a holonomic certificate for the linear independence of 1, e, pi.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef long double LD;
#define X 3
#define TS ((2*X+1)*(2*X+1)*(2*X+1))
typedef struct { LD v; signed char i,j,k; } E;
typedef struct { char name[40]; LD x,y; E t[TS]; int news; } TR;
static TR tr[64]; static int ntr=0;
static int cmpE(const void*a,const void*b){ LD d=((const E*)a)->v-((const E*)b)->v; return d<0?-1:d>0; }
static void add(const char*nm,LD x,LD y,int news){ TR*T=&tr[ntr++]; strcpy(T->name,nm); T->x=x;T->y=y;T->news=news; int m=0;
  for(int i=-X;i<=X;i++)for(int j=-X;j<=X;j++)for(int k=-X;k<=X;k++){T->t[m].v=i+j*x+k*y;T->t[m].i=i;T->t[m].j=j;T->t[m].k=k;m++;}
  qsort(T->t,TS,sizeof(E),cmpE); }
static int find(const TR*T,LD val){ int lo=0,hi=TS-1; LD a=val-2e-15L,b=val+2e-15L; while(lo<hi){int m=(lo+hi)/2; if(T->t[m].v<a)lo=m+1; else hi=m;} return (T->t[lo].v>=a&&T->t[lo].v<=b)?lo:-1; }
typedef struct { LD v; short t,s0,s1; } RT;
static RT *rt; static long nrt=0;
static int cmpR(const void*a,const void*b){ LD d=((const RT*)a)->v-((const RT*)b)->v; return d<0?-1:d>0; }
static void build(void){ rt=malloc(sizeof(RT)*(size_t)ntr*TS*TS/2+16);
  for(int t=0;t<ntr;t++) for(int s0=0;s0<TS;s0++){ LD l0=tr[t].t[s0].v; if(l0<=1e-9L) continue; for(int s1=0;s1<TS;s1++){ LD l1=tr[t].t[s1].v; if(fabsl(l1)>l0*(1+1e-12L)) continue; rt[nrt].v=l1/l0; rt[nrt].t=t; rt[nrt].s0=s0; rt[nrt].s1=s1; nrt++; } }
  qsort(rt,nrt,sizeof(RT),cmpR); }
// direction w (3 comps): prints every triple for which w is a rank-3 rational image of (1,x,y); returns number of hits
static int test(const LD*w,const char*kind,const char*desc){ int m=0; for(int i=1;i<3;i++) if(fabsl(w[i])>fabsl(w[m])) m=i; int p=(m+1)%3,q=(m+2)%3; LD r1=w[p]/w[m], r2=w[q]/w[m];
  LD a=r1-4e-16L,b=r1+4e-16L; long lo=0,hi=nrt-1; while(lo<hi){long mid=(lo+hi)/2; if(rt[mid].v<a)lo=mid+1; else hi=mid;}
  int nh=0; int seen[64]={0};
  for(long k=lo;k<nrt&&rt[k].v<=b;k++){ int t=rt[k].t; if(seen[t]) continue; const TR*T=&tr[t]; const E*l0=&T->t[rt[k].s0],*l1=&T->t[rt[k].s1]; int f2=find(T,r2*l0->v); if(f2<0) continue; const E*l2=&T->t[f2];
    long det=(long)l0->i*((long)l1->j*l2->k-(long)l1->k*l2->j)-(long)l0->j*((long)l1->i*l2->k-(long)l1->k*l2->i)+(long)l0->k*((long)l1->i*l2->j-(long)l1->j*l2->i);
    if(det==0) continue; seen[t]=1; nh++;
    printf("HIT %s %s  w[%d]:w[%d]:w[%d] = (%d%+d x%+d y):(%d%+d x%+d y):(%d%+d x%+d y) | %s\n",kind,T->name,m,p,q,l0->i,l0->j,l0->k,l1->i,l1->j,l1->k,l2->i,l2->j,l2->k,desc); fflush(stdout); }
  return nh; }
static inline LD pol(const int*c,int deg,int n){ LD s=0; for(int i=deg;i>=0;i--) s=s*n+c[i]; return s; }
int main(int argc,char**argv){
  int da=atoi(argv[1]),db=atoi(argv[2]),dc=atoi(argv[3]),R=atoi(argv[4]),part=atoi(argv[5]),nparts=atoi(argv[6]); int dd=argc>7?atoi(argv[7]):0, Rd=argc>8?atoi(argv[8]):0;
  LD e=expl(1),pi=acosl(-1.0L),g=0.577215664901532860606512090082402431L,z3=1.202056903159594285399738161511449991L,l2=logl(2.0L);
  LD I01=1.26606587775200833559824462521471753760767L,I11=0.565159103992485027207696027609863307328899L,I02=2.27958530233606726743720444081153335328584L,I12=1.59063685463732906338225442499966624795447L,J01=0.765197686557966551449717526102663220909274L,J11=0.440050585744933515959682203718914913127372L;
  add("(1,e,pi)",e,pi,1); add("(1,pi,pi^2)",pi,pi*pi,1); add("(1,e,log2)",e,l2,1); add("(1,pi,log2)",pi,l2,1); add("(1,e,gamma)",e,g,1); add("(1,pi,zeta3)",pi,z3,1);
  add("(1,pi,e^pi)",pi,expl(pi),1); add("(1,pi,pi*e)",pi,pi*e,1); add("(1,e,pi*e)",e,pi*e,1); add("(1,e,e^e)",e,expl(e),1); add("(1,pi,sqrt(pi))",pi,sqrtl(pi),1); add("(1,e+pi,e*pi)",e+pi,e*pi,1);
  add("CTRL(1,e,e^2)",e,e*e,0); add("CTRL(1,e,1/e)",e,1/e,0); add("CTRL(1,e,sqrt(e))",e,sqrtl(e),0); add("CTRL(1,cos1,sin1)",cosl(1.0L),sinl(1.0L),0); add("CTRL(1,e,e^3)",e,e*e*e,0);
  add("CTRL(1,I0(1),I1(1))",I01,I11,0); add("CTRL(1,I0(2),I1(2))",I02,I12,0); add("CTRL(1,J0(1),J1(1))",J01,J11,0); add("CTRL(1,sqrt(e),e^(3/2))",sqrtl(e),e*sqrtl(e),0); add("CTRL(1,e^2,e^4)",e*e,e*e*e*e,0);
  add("CTRL(1,I0(2)^2,I0(2)I1(2))",I02*I02,I02*I12,0); add("CTRL(1,e,I0(1))",e,I01,0);
  build();
  const int N1=60,N2=90; long tested=0,convF=0,convB=0,hits=0; long idx=0;
  int a[4]={0},b[4]={0},c[4]={0},d[2]={1,0};
  int alo[4],ahi[4],blo[4],bhi[4],clo[4],chi[4];
  for(int i=0;i<4;i++){ alo[i]=i<=da?-R:0; ahi[i]=i<=da?R:0; blo[i]=i<=db?-R:0; bhi[i]=i<=db?R:0; clo[i]=i<=dc?-R:0; chi[i]=i<=dc?R:0; }
  int d1lo=dd?0:0,d1hi=dd?Rd:0,d0lo=dd?-Rd:1,d0hi=dd?Rd:1;
  for(d[1]=d1lo;d[1]<=d1hi;d[1]++) for(d[0]=d0lo;d[0]<=d0hi;d[0]++){ if(dd && (d[1]==0)) continue;
  for(a[3]=alo[3];a[3]<=ahi[3];a[3]++)for(a[2]=alo[2];a[2]<=ahi[2];a[2]++)for(a[1]=alo[1];a[1]<=ahi[1];a[1]++)for(a[0]=alo[0];a[0]<=ahi[0];a[0]++){
   if((idx++%nparts)!=part) continue;
   for(b[3]=blo[3];b[3]<=bhi[3];b[3]++)for(b[2]=blo[2];b[2]<=bhi[2];b[2]++)for(b[1]=blo[1];b[1]<=bhi[1];b[1]++)for(b[0]=blo[0];b[0]<=bhi[0];b[0]++)
   for(c[3]=clo[3];c[3]<=chi[3];c[3]++)for(c[2]=clo[2];c[2]<=chi[2];c[2]++)for(c[1]=clo[1];c[1]<=chi[1];c[1]++)for(c[0]=clo[0];c[0]<=chi[0];c[0]++){
    if(!c[0]&&!c[1]&&!c[2]&&!c[3]) continue;
    // leading sign normalisation: first nonzero top coefficient of c positive (u_n -> (-1)^n u_n symmetry is not exact; keep simple)
    tested++;
    LD An[N2+2],Bn[N2+2],Cn[N2+2],Dn[N2+2]; int bad=0;
    for(int n=2;n<=N2;n++){ An[n]=pol(a,da,n);Bn[n]=pol(b,db,n);Cn[n]=pol(c,dc,n);Dn[n]=d[0]+(LD)d[1]*n; if(Cn[n]==0||Dn[n]==0){bad=1;break;} }
    if(bad) continue;
    // forward
    LD x[3]={0,0,1},y[3]={0,1,0},z[3]={1,0,0},v1[3],v2[3]; int okF=1;
    for(int n=2;n<=N2;n++){ LD mx=0; for(int i=0;i<3;i++){ LD t=(An[n]*x[i]+Bn[n]*y[i]+Cn[n]*z[i])/Dn[n]; z[i]=y[i];y[i]=x[i];x[i]=t; if(fabsl(t)>mx)mx=fabsl(t);} 
      if(mx==0||!isfinite((double)mx)){ if(mx==0){okF=0;break;} }
      if(mx>1e1000L||mx<1e-1000L){ for(int i=0;i<3;i++){x[i]/=mx;y[i]/=mx;z[i]/=mx;} }
      if(n==N1){ LD m=0; for(int i=0;i<3;i++) if(fabsl(x[i])>m)m=fabsl(x[i]); if(m==0){okF=0;break;} for(int i=0;i<3;i++)v1[i]=x[i]/m; } }
    if(okF){ LD m=0; for(int i=0;i<3;i++) if(fabsl(x[i])>m)m=fabsl(x[i]); if(m==0) okF=0; else { for(int i=0;i<3;i++)v2[i]=x[i]/m; LD s1=0,s2=0; for(int i=0;i<3;i++){ s1+=fabsl(v1[i]-v2[i]); s2+=fabsl(v1[i]+v2[i]); } if(s1>3e-17L&&s2>3e-17L) okF=0; } }
    // backward (Miller) from N1 and N2
    LD lam1[3],lam2[3]; int okB=1;
    for(int pass=0;pass<2&&okB;pass++){ int N=pass?N2:N1; LD u3=0,u2=0,u1=1; // u_{N},u_{N-1},u_{N-2}
      for(int n=N-1;n>=2;n--){ LD u0=(Dn[n]*u3-An[n]*u2-Bn[n]*u1)/Cn[n]; u3=u2;u2=u1;u1=u0; LD mx=fabsl(u1)+fabsl(u2)+fabsl(u3); if(mx>1e1000L||mx<1e-1000L){ if(mx==0){okB=0;break;} u1/=mx;u2/=mx;u3/=mx; } }
      // now u3=u_2,u2=u_1,u1=u_0
      LD m=fabsl(u1); if(fabsl(u2)>m)m=fabsl(u2); if(fabsl(u3)>m)m=fabsl(u3); if(m==0||!isfinite((double)m)){okB=0;break;}
      LD*L=pass?lam2:lam1; L[0]=u1/m;L[1]=u2/m;L[2]=u3/m; }
    if(okB){ LD s1=0,s2=0; for(int i=0;i<3;i++){ s1+=fabsl(lam1[i]-lam2[i]); s2+=fabsl(lam1[i]+lam2[i]); } if(s1>3e-17L&&s2>3e-17L) okB=0; }
    convF+=okF; convB+=okB; if(!okF&&!okB) continue;
    char desc[160]; sprintf(desc,"d=[%d,%d] a=[%d,%d,%d,%d] b=[%d,%d,%d,%d] c=[%d,%d,%d,%d]",d[0],d[1],a[0],a[1],a[2],a[3],b[0],b[1],b[2],b[3],c[0],c[1],c[2],c[3]);
    if(okF) hits+=test(v2,"typeII",desc);
    if(okB) hits+=test(lam2,"typeI ",desc);
  }}}
  fprintf(stderr,"deg(a,b,c)=(%d,%d,%d) R=%d dd=%d Rd=%d part %d/%d: tested %ld, forward-converged %ld, backward-converged %ld, hits %ld\n",da,db,dc,R,dd,Rd,part,nparts,tested,convF,convB,hits); return 0; }
