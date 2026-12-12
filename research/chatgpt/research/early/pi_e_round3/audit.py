from fractions import Fraction as F
import json, math, random
from pathlib import Path

N=250
A=[1,3]; B=[1,1]
for n in range(1,N+1):
    c=4*n+2
    A.append(c*A[-1]+A[-2]); B.append(c*B[-1]+B[-2])
for n in range(1,N+2):
    assert A[n]*B[n-1]-B[n]*A[n-1]==2*(-1)**(n-1)
    assert A[n]%2==B[n]%2==1

rng=random.Random(20261130)
cramer_cases=0
for n in range(1,101):
    for _ in range(20):
        C,d=[rng.randint(-10000,10000) for _ in range(2)]
        s=(-1)**(n-1)
        u=s*(A[n]*d-A[n-1]*C)
        v=s*(B[n-1]*C-B[n]*d)
        assert 2*C==u*B[n]+v*A[n]
        assert 2*d==u*B[n-1]+v*A[n-1]
        assert (u+v)%2==0
        for j in range(n,n+8):
            C,d=(4*j+2)*C+d,C
            assert 2*C==u*B[j+1]+v*A[j+1]
        cramer_cases+=1

# Independent rational interval for e. The tail of its Taylor series is
# bounded above by 1/(K!*K), since each later ratio is at most 1/(K+1).
K=1100
lo=sum((F(1,math.factorial(j)) for j in range(K+1)), F(0))
hi=lo+F(1,K*math.factorial(K))
for n in range(1,N):
    elo=B[n]*lo-A[n]; ehi=B[n]*hi-A[n]
    assert max(abs(elo),abs(ehi)) < F(1,2*n*B[n])
    assert elo*ehi>0

checks=0
rows=[]
for m in range(9):
    C=[0,0]
    for n in range(1,N+1): C.append((4*n+2)*C[-1]+C[-2]+m)
    for n in range(1,N+1):
        D=C[n+1]*B[n]-C[n]*B[n+1]
        Dprev=C[n]*B[n-1]-C[n-1]*B[n]
        assert D==m*B[n]-Dprev
        assert 5*abs(D)<=6*m*B[n]
    xlo=F(C[N],B[N])-F(2*m,B[N+1]); xhi=F(C[N],B[N])+F(2*m,B[N+1])
    for n in range(10,N):
        L=B[n]*xlo-C[n]; U=B[n]*xhi-C[n]
        assert -F(1,2)<L<=U<F(1,2)
        checks+=1
        # exact integer recurrence forcing, independently of real rounding
        if n>=11 and n<N-1:
            assert C[n+1]-(4*n+2)*C[n]-C[n-1]==m
    n=200
    L=n*(B[n]*xlo-C[n]); U=n*(B[n]*xhi-C[n]); target=F(m,4)
    assert max(abs(L-target),abs(U-target))<F(max(m,1),100)
    rows.append(dict(m=m, target=f'{m}/4', scaled_error_display=round(float((L+U)/2),8)))

result={"exact_arithmetic":"PASS", "pade_determinants":N+1,"cramer_propagation_cases":cramer_cases,"independent_e_error_interval_checks":N-1,"sharpness_nearest_integer_certificates":checks,"sharpness_samples":rows,"lean_kernel":"NOT RUN"}
Path(__file__).with_name('audit_results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
