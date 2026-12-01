# Round 20: ChatGPT's "divergence on average" consequence of H, tested on the adversarial family
# x_b = a/b - e with a/b a convergent of pi+e (these agree with pi to about 2*log10(b) digits).
import sys, math
from fractions import Fraction as Fr
from flint import arb, ctx
D=int(sys.argv[1]); ctx.dps=D+30
def ball(x):
    mm,me=x.mid().man_exp(); rm,re_=x.rad().man_exp(); mm,me,rm,re_=int(mm),int(me),int(rm),int(re_)
    E=min(me,re_); m=mm<<(me-E); r=rm<<(re_-E); return m-r,m+r,1<<(-E)
def cf(lo,hi,den,maxn=10**7):
    out=[]; ln,ld,hn,hd=lo,den,hi,den
    while len(out)<maxn:
        a=ln//ld
        if a!=hn//hd or ln%ld==0: break
        out.append(a); ln,ld,hn,hd=hd,hn-a*hd,ld,ln-a*ld
    return out
pi=arb.pi(); e=arb(1).exp()
th=cf(*ball(pi+e),maxn=12)
conv=[]; p0,q0,p1,q1=0,1,1,0
for a in th:
    p0,q0,p1,q1=p1,q1,a*p1+p0,a*q1+q0; conv.append((p1,q1))
print("convergents of pi+e:",[f"{p}/{q}" for p,q in conv[:8]])
tests=[("pi",pi),("e",e)]
for p,q in conv:
    if q in (1,7,50) or 80<q<400:
        tests.append((f"{p}/{q} - e",arb(p)/q-e))
LEVY=math.pi**2/(12*math.log(2))
print(f"\nnumber of convergents n(T) with ln q_n <= T, shown as n(T)/T   (generic value 1/Levy = {1/LEVY:.4f})")
cps=[30,100,300,1000,3000,10000,30000,100000]
print(f"{'x':>16} "+" ".join(f"T={c:<7d}" for c in cps)+"  max partial quotient (index)")
for name,x in tests:
    a=cf(*ball(x))
    lq=[]; q0,q1=0,1
    for t in a[1:]:
        q0,q1=q1,t*q1+q0; lq.append(q1)
    row=[]
    import bisect
    lnq=[v.bit_length()*math.log(2) for v in lq]
    for c in cps:
        if lnq[-1]<c: row.append("   -     ")
        else: row.append(f"{bisect.bisect_right(lnq,c)/c:9.4f}")
    mx=max(a[1:]); print(f"{name:>16} "+" ".join(row)+f"  {mx} ({a.index(mx)})")
