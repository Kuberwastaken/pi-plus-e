import json, math
def load(f): 
    R=[]
    for l in open(f):
        q,sg,s,r=l.split(); R.append((int(q),sg,float(s),float(r)))
    return R
def best_upto(R,Q):
    b=None
    for q,sg,s,r in R:
        if q<=Q: b=(q if sg=='+' else -q,s)
    return b
for name,f,inst,key in (("Bernstein (Gamma_0, 4|q)","rec_gamma0.txt","../Round12/instances2.json",'I'),("free family","rec_free.txt","../Round13/free_instances.json",'I')):
    R=load(f); print("==",name,": records of the Diophantine quantity s(q) alone")
    for q,sg,s,r in R:
        if q>50: print(f"   q={sg}{q:<14d} s={s:.3e}  u/v={r:.3f}  eta=-log s/log q={-math.log(s)/math.log(q):.3f}")
    print("   certificate found by lattice search      vs   best cone point with |q'|<=|q|")
    for x in json.load(open(inst)):
        q=x['q']
        if abs(q)<50: continue
        b=best_upto(R,abs(q))
        print(f"   N={x['N']:2d} q={q:14d} form={x[key]:.4e}   record q'={b[0]:14d} s={b[1]:.4e}   {'SAME q' if b[0]==q else 'ratio %.1f'%(x[key]/b[1])}")
