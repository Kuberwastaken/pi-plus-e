import sys
sys.set_int_max_str_digits(0)
sys.path.insert(0,"/home/claude/hunch/r15/audit")
from math import gcd, lcm, factorial
from compact import Hk, D, E, v2
k=32
h0,h1,Lam,_=Hk(k)
G=gcd(abs(h0),abs(h1)); q=abs(h1)//G
B=D(k-1)*E(k)*2**(2*k*k)*Lam**(2*k)
print("digits q32",len(str(q)),"digits G32",len(str(G)),"v2(G)",v2(G),"v2(D31)",v2(D(31)),"v2(B)",v2(B))
W=G//gcd(G,B); print("W32 == 2^547 ?", W==2**547)
# residual after removing primes <=187
g=G
for p in range(2,188):
    while g%p==0: g//=p
print("G32 residual after primes<=187:",g)
