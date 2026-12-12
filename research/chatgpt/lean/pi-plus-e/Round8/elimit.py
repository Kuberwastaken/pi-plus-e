# pi as an exponentially fast limit of an E-function with coefficients in Q(sqrt3):
# E_1(z)+Ein(z)+log z = -gamma  =>  i*pi/3 = [Ein(zbar)-Ein(z)]*(-1) ... check numerically, z = m e^{i pi/6}
import mpmath as mp
mp.mp.dps=120
def Ein(z,N=4000):
    s=mp.mpc(0); t=mp.mpc(1)
    for k in range(1,N):
        t=t*(-z)/k            # (-z)^k/k!
        s-=t/k                # Ein(z) = sum_{k>=1} (-1)^{k+1} z^k/(k k!)
        if abs(t)<mp.mpf(10)**(-mp.mp.dps-20) and k>abs(z)*3: break
    return s
for m in [2,5,10,20,40,80]:
    mp.mp.dps=120+int(m)
    z=m*mp.expjpi(mp.mpf(1)/6)
    Ev=6*mp.im(Ein(z))          # E-function value, coefficients in Q(sqrt3)/(k k!)
    err=mp.pi-Ev
    exact=6*mp.im(mp.e1(z))     # the Э-part: -(E1(z)) imaginary part
    print(m, mp.nstr(Ev,25), mp.nstr(err,8), "predicted",mp.nstr(-exact,8), "bound e^{-0.866m}/m:",mp.nstr(6*mp.e**(-m*mp.sqrt(3)/2)/m,5))
