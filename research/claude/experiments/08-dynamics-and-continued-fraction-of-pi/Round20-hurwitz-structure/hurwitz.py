# Hurwitz structure of rational translates of e: find the quasi-period L (a_{k+2L} - 2a_{k+L} + a_k = 0 eventually).
import sys, math
from flint import arb, ctx
ctx.dps=int(sys.argv[1])+30
def ball(x):
    mm,me=x.mid().man_exp(); rm,re_=x.rad().man_exp(); mm,me,rm,re_=int(mm),int(me),int(rm),int(re_)
    E=min(me,re_); m=mm<<(me-E); r=rm<<(re_-E); return m-r,m+r,1<<(-E)
def cf(lo,hi,den):
    out=[]; ln,ld,hn,hd=lo,den,hi,den
    while True:
        a=ln//ld
        if a!=hn//hd or ln%ld==0: break
        out.append(a); ln,ld,hn,hd=hd,hn-a*hd,ld,ln-a*ld
    return out
e=arb(1).exp()
print("  a/b - e      terms   quasi-period L   onset index   slots that grow / L   growth per period (distinct)")
for p,q in [(6,1),(11,2),(17,3),(23,4),(29,5),(41,7),(59,10),(293,50)]:
    a=cf(*ball(arb(p)/q-e)); n=len(a); found=None
    for L in range(1,min(n//4,6000)):
        k0=n-3*L-1
        if all(a[k+2*L]-2*a[k+L]+a[k]==0 for k in range(max(k0-2*L,0),k0)):
            found=L; break
    if not found: print(f"{p:>4}/{q:<4} - e {n:7d}   not found below {min(n//4,6000)}"); continue
    L=found; k=n-3*L-1
    while k>0 and a[k+2*L]-2*a[k+L]+a[k]==0: k-=1
    gr=[a[j+L]-a[j] for j in range(n-2*L-1,n-L-1)]
    print(f"{p:>4}/{q:<4} - e {n:7d}   {L:8d}        {k+1:8d}        {sum(1 for g in gr if g)}/{L}            {sorted(set(g for g in gr if g))}")
