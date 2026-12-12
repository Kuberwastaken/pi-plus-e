# Neon direction 1: the interpolation / zero-estimate count, actually computed (standard heuristic count;
# exponents are powers of S = size of the point box, logs ignored).
#   D0=S^a degree in z, D1=S^b in e^z, D2=S^c in each order-2 (elliptic) coordinate, T=S^t multiplicity.
#   n = number of parameters, l = rank of the point group (all points must be rational over the field K_H that the
#   hypothesis H provides), k = number of transcendental generators of K_H whose independence measure is needed.
#   gain   = (l + n t)/n ;  Siegel: l + n t <= a + b + 2c ;  growth: max(b+1, c+2) <= gain
#   delta  = max(b+1, a if points involve pi, t and c if an elliptic factor is present) ; sigma = max(a, b+1, t, c+1)
#   need   : gain >= k*delta + max(sigma, delta).      deficit = min [k*delta + max(sigma,delta) - gain]  (proof needs < 0)
import itertools
g=[i/4 for i in range(0,33)]
def best(n,l,k,ell,pts_pi):
    bd=(9e9,None)
    for a,b,t in itertools.product(g,g,g):
        for c in (g if ell else [None]):
            cc=c if ell else 0
            if l+n*t>a+b+(2*cc if ell else 0)+1e-9: continue
            gain=(l+n*t)/n
            if max(b+1,(cc+2) if ell else 0)>gain+1e-9: continue
            delta=max(b+1, a if pts_pi else 0, t if ell else 0, cc if ell else 0)
            sigma=max(a,b+1,t,(cc+1) if ell else 0)
            d=k*delta+max(sigma,delta)-gain
            if d<bd[0]-1e-9: bd=(d,(a,b,c,t))
    return bd
rows=[("G_a x G_m, points Z (H unused)",1,1,1,False,False),
      ("G_a x G_m, points Z + Z i pi (H makes them rational)",1,2,1,False,True),
      ("G_a x G_m x E^nat (CM), 1 parameter, points Z",1,1,2,True,False),
      ("G_a x G_m x E^nat (CM), 2 parameters, product points rank 4",2,4,2,True,True),
      ("G_a x G_m x Tate curve q=1/e (periods 1, 2 pi i), points Z + 2 pi i Z",1,2,3,True,True)]
print(f"{'configuration':68s} deficit   at (a,b,c,t)")
for name,n,l,k,ell,pp in rows:
    d,p=best(n,l,k,ell,pp); print(f"{name:68s} {d:+.2f}    {p}")
