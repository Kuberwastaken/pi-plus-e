"""Exact arithmetic checks for the rational-translation obstruction.
Does not test or prove irrationality. No numerical value of pi is used.
"""
from fractions import Fraction
from math import gcd
import json


def oddpart(m):
    while m % 2 == 0:
        m //= 2
    return m


def states(m):
    """n=1,...,2m modulo odd m; each state has (A_n,B_n)."""
    assert m > 0 and m % 2 == 1
    a, b, c, d = 3 % m, 1 % m, 1 % m, 1 % m
    initial = a, b, c, d
    for n in range(1, 2*m+1):
        yield a, b
        a, b, c, d = ((4*n+2)*a+c)%m, ((4*n+2)*b+d)%m, a, b
    assert (a, b, c, d) == initial


def factors(p, q):
    assert q >= 1 and gcd(p, q) == 1
    m = oddpart(q*q)
    gs = {gcd(p*b-q*a, q*b, m) for a,b in states(m)}
    assert all(q*q % g == 0 and gcd(g, 30) == 1 for g in gs)
    return sorted(gs)


def spectrum(p,q):
    """Predicted finite accumulation set for pi IF pi+e=p/q."""
    return sorted({Fraction(q*q, 2*g*g) for g in factors(p,q)})


def test(qmax=60):
    # Independent ordinary integer recurrence and direct fraction reduction.
    a, b, c, d = 3, 1, 1, 1
    for n in range(1, 251):
        assert gcd(a,b) == 1 and abs(a*d-b*c)==2 and gcd(b,30)==1
        for q in range(1,qmax+1):
            for p in (1, q-1):
                if gcd(p,q) != 1:
                    continue
                g = gcd(p*b-q*a,q*b)
                assert q*q % g == 0 and gcd(g,30)==1
                assert g == gcd(p*b-q*a,q*b,oddpart(q*q))
                assert Fraction(p,q)-Fraction(a,b)==Fraction(p*b-q*a,q*b)
        a,b,c,d=(4*n+2)*a+c,(4*n+2)*b+d,a,b
    # Exhaust all reduced residues and a complete modular block per q.
    records=[]
    for q in range(1,qmax+1):
        m = oddpart(q*q)
        orbit = list(states(m))
        for p in range(q):
            if gcd(p,q)!=1:
                continue
            gs=sorted({gcd(p*b-q*a,q*b,m) for a,b in orbit})
            assert all(q*q%g==0 and gcd(g,30)==1 for g in gs)
            records.append({'p_mod_q':p,'q':q,'odd_modulus':m,'tested_block':2*m,
                            'factors':gs,'predicted_spectrum':
                            [str(v) for v in sorted(Fraction(q*q,2*g*g) for g in gs)]})
    return records

if __name__=='__main__':
    records=test()
    print(f'PASS: exact recurrence and direct fraction checks at n=1..250; '
          f'{len(records)} complete modular residue cases, q<=60.')
    with open('modular_results.json','w') as out:
        json.dump(records,out,indent=2)
    for q in [1,2,3,5,7,11,14,35]:
        print(f'q={q}: g={factors(1,q)}, possible constants={list(map(str,spectrum(1,q)))}')
