# Numerical frontier (Arb ball arithmetic, NOT Lean): smallest possible denominator of a rational in a certified
# interval around pi + e.  Any rational value a/b of pi+e must have b >= the denominator printed.
import sys, time, math
from flint import arb, ctx, fmpz
digits=int(sys.argv[1]); ctx.dps=digits+30
t0=time.time()
x=arb.pi()+arb(1).exp()
mm,me=x.mid().man_exp(); rm,re_=x.rad().man_exp()
mm,me,rm,re_=int(mm),int(me),int(rm),int(re_)
E=min(me,re_); num_mid=mm<<(me-E); num_rad=rm<<(re_-E)
lo_n,hi_n,den=num_mid-num_rad,num_mid+num_rad,1<<(-E)
assert E<0
# simplest fraction in [lo,hi]: walk the common continued fraction
def simplest(ln,ld,hn,hd):
    # returns denominators only; iterative
    p0,q0,p1,q1=0,1,1,0; steps=0
    while True:
        a=ln//ld
        if a!=hn//hd or ln%ld==0:
            # differ: simplest has next partial quotient a+1 (or a if lo is integer)
            a2=a if ln%ld==0 else a+1
            return a2*q1+q0, steps
        p0,q0,p1,q1=p1,q1,a*p1+p0,a*q1+q0; steps+=1
        ln,ld,hn,hd=hd,hn-a*hd,ld,ln-a*ld      # reciprocals swap the order
q,steps=simplest(lo_n,den,hi_n,den)
k=int((q.bit_length()-1)*0.30102999566)
while 10**(k+1)<=q: k+=1
while 10**k>q: k-=1
assert 10**k<=q<10**(k+1)
print(f"digits={digits}: common CF terms={steps}; any rational in the interval has denominator >= 10^{k} (exact comparison)   ({time.time()-t0:.1f}s)")
