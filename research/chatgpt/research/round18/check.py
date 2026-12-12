from fractions import Fraction as Q
from math import factorial, comb
from sympy import primerange

def vp(n,p):
    assert n != 0
    n=abs(n); v=0
    while n%p==0: n//=p; v+=1
    return v

def rational_mod(x,p,m):
    assert x.denominator % p != 0, x
    mod=p**m
    return x.numerator * pow(x.denominator,-1,mod)%mod

def arctan_mod(t,p,m):
    assert vp(t.numerator,p)>=1 and t.denominator%p!=0
    mod=p**m
    s=0
    # For n >= m, 2*n+1-v_p(2*n+1) >= n+1 >= m.
    for n in range(m):
        v=vp(2*n+1,p)
        denom=(2*n+1)//(p**v)
        num=pow(t.numerator,2*n+1,mod*p**v)//p**v
        assert pow(t.numerator,2*n+1,p**v)==0
        s += (-1)**n*num*pow(t.denominator,-(2*n+1),mod)*pow(denom,-1,mod)
    return s%mod

def exp_mod(d,p,m):
    s=Q(0)
    # For n >= 2*m, v_p(d^n/n!) >= n/2 >= m (p odd),
    # and v_2(4^n/n!) >= n for p=2.
    for n in range(2*m): s += Q(d**n,factorial(n))
    return rational_mod(s,p,m)

def machin(p):
    d=4 if p==2 else p
    M=d*d+1
    a,b=1,0; k=0
    while True:
        a,b=M*a-d*b,d*a+M*b; k+=1
        if a<0 and b<0: break
        assert k<10000
    t=Q(d,M); beta=Q(b,a)
    assert 0<beta<t<1 and vp(beta.numerator,p)>=vp(d,p) and beta.denominator%p!=0
    return d,k,t,beta

checks=0
for p in primerange(2,102):
    p=int(p); d,k,t,beta=machin(p)
    for m in (2,4,8,16,32):
        assert (k*arctan_mod(t,p,m)-arctan_mod(beta,p,m))%p**m==0
        checks+=1
    u=exp_mod(d,p,4 if p==2 else 2)
    if p==2:
        assert u==13
        assert u not in {pow(x,4,16) for x in range(16)}
    else:
        assert u==1+p
        assert u not in {pow(x,p,p*p) for x in range(p*p)}
    print(f'p={p:3} k={k:3} beta_den_bits={beta.denominator.bit_length():4} G_p(1)=0 mod p^32; exp residue={u}')
print(f'Passed {checks} p-adic Machin residue tests and 26 power-residue obstructions.')

# Borel kernel for xD(x)^2: (1/2)/((s+2)*sqrt(1+s)).
f=[Q((-1)**n*comb(2*n,n),2*4**n) for n in range(81)]
h=[sum(f[k]*Q((-1)**(n-k),2**(n-k+1)) for k in range(n+1)) for n in range(81)]
for n in range(81):
    assert factorial(n)*h[n] == sum(factorial(k)*f[k]*factorial(n-k)*f[n-k] for k in range(n+1))
print('Passed 81 exact Borel convolution coefficient identities.')
