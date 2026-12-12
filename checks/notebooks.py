"""Replay selected finite checks using Python 3.10+ and the standard library.

No imported project code, network, Lean installation or floating-point decision.
The nested archives are read in memory. Use --write-index to refresh the report.
"""
import argparse
import json
import re
import tarfile
import zipfile
from fractions import Fraction as F
from hashlib import sha256
from math import comb, factorial, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CLAUDE, GPT, GEMINI = [ROOT / "research" / x for x in ("claude", "chatgpt", "gemini")]
PROJECT = GPT / "lean/pi-plus-e"
INDEX = ROOT / "analysis/snapshot-variants.md"


def digest(contents):
    return sha256(contents).hexdigest()


def files(base):
    return {p.relative_to(base).as_posix(): digest(p.read_bytes())
            for p in base.rglob("*") if p.is_file() and ".lake" not in p.parts
            and "__pycache__" not in p.parts}


def archived_files(path):
    if path.suffix == ".zip":
        with zipfile.ZipFile(path) as bundle:
            for item in bundle.infolist():
                if not item.is_dir():
                    yield item.filename, bundle.read(item)
    else:
        with tarfile.open(path, "r:gz") as bundle:
            for item in bundle:
                if item.isfile():
                    yield item.name, bundle.extractfile(item).read()


def provenance(write):
    current = files(GPT)
    manifest = [row.split("  ", 1) for row in (GPT / "SHA256SUMS").read_text("utf8").splitlines()]
    assert len(manifest) == 319 and all(current[p] == h for h, p in manifest)
    a, b, g = files(CLAUDE), files(PROJECT), files(GEMINI)
    shared = set(a.values()) & set(b.values())
    assert sum(h in shared for h in g.values()) == 62
    for ext, total in [(".lean", 13), (".py", 22), (".txt", 18)]:
        subset = [h for name, h in g.items() if name.endswith(ext)]
        assert len(subset) == total and set(subset) <= shared
    lean = [h for name, h in b.items() if name.endswith(".lean")]
    assert len(lean) == 24 and len(set(lean)) == 23 and set(lean) <= shared
    print("319 archival hashes OK. Shared with both trees: 62 Gemini files, including 13 Lean.")

    entries = {}
    archives = sorted((GPT / "archive/originals").iterdir())
    for path in archives:
        for name, data in archived_files(path):
            entries.setdefault(digest(data), []).append((name, path.name))
    sixth = {h for h, lst in entries.items()
             if any(p == "pi-plus-e (6).tar.gz" and not name.endswith(".pyc") for name, p in lst)}
    assert len(sixth) == 68 and sixth <= set(g.values())
    assert {n for n, h in g.items() if h not in sixth} == {
        ".gitignore", "README.md", "RESULTS_SUMMARY.md", "experiments/README.md",
        "lean/README.md", "research_log/README.md"}
    print("All 68 non-cache files in snapshot (6) match the Gemini export.")
    extra = sorted((lst[0][0], h, [p for _, p in lst]) for h, lst in entries.items()
                   if h not in current.values())
    assert (len(archives), len(set(digest(p.read_bytes()) for p in archives)),
            len(entries), len(extra)) == (23, 22, 265, 18)
    result = [
        "# Inside the older snapshots", "",
        "These 18 distinct contents occur in the [compressed originals](../research/chatgpt/archive/originals/) "
        "and have no byte-identical file in the expanded ChatGPT tree. They include superseded versions "
        "and Python bytecode. Each row gives one member path, its full SHA-256 and every enclosing snapshot. "
        "All member paths start with `pi-plus-e/`. Snapshot numbers refer to `pi-plus-e (n).tar.gz`, "
        "where 0 means the unnumbered copy and 10b means `pi-plus-e (10).tar(1).gz`.", "",
        "Member | Snapshot numbers | SHA-256", "--- | --- | ---",
    ]
    def label(name):
        match = re.search(r"\((\d+)\)", name)
        return (int(match[1]) if match else 0, "b" if "tar(1)" in name else "")
    for name, h, paths in extra:
        labels = ", ".join(str(n) + suffix for n, suffix in sorted(map(label, paths)))
        result.append(f"`{name.removeprefix('pi-plus-e/')}` | {labels} | `{h}`")
    result.extend(["", "Rebuild with `python checks/notebooks.py --write-index`. "
                   "See the [technical history](two-notebooks.md) for the changes that mattered.", ""])
    report = "\n".join(result)
    if write:
        INDEX.write_text(report, encoding="utf8", newline="\n")
    assert INDEX.read_text("utf8") == report
    print("23 nested archives, 22 distinct. 265 distinct member hashes, 18 indexed variants.")


def constants():
    # Alternating arctan series, combined via Machin's identity.
    def atan(k, n):
        value = sum(F((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(n))
        return sorted((value, value + F((-1)**n, (2*n+1)*k**(2*n+1))))
    a, b = atan(5, 610)
    c, d = atan(239, 180)
    pi = 16*a - 4*d, 16*b - 4*c
    # Positive tail after N is strictly smaller than 1/(N*N!).
    n = 440
    low = sum(F(1, factorial(j)) for j in range(n+1))
    e = low, low + F(1, n*factorial(n))
    assert all(0 < hi-lo < F(1, 10**840) for lo, hi in (pi, e))
    return pi, e


def bounds(pi, e):
    lo, hi = [x+y for x, y in zip(pi, e)]
    def test(a, b, c, d, claimed):
        assert b > 0 and d > 0 and b*c - a*d == 1
        assert F(a, b) < lo < hi < F(c, d) and b+d == claimed
    early = json.loads((GPT / "research/early/pi_e/certificates.json").read_bytes())
    assert len(early) == 6
    for item in early:
        test(*(int(item[k]) for k in ("a", "b", "c", "d", "minimum_denominator")))
    basic = (GEMINI / "PiPlusE/Basic.lean").read_text("utf8")
    pairs = re.findall(r"theorem den_ge_d\d+ .*? : (\d+) ≤ q := by.*?have := farey_bound ([^\n]+)",
                       basic, re.S)
    assert len(pairs) == 6
    for bound, line in pairs:
        test(*map(int, re.findall(r":= (\d+)\)", line)), int(bound))
    print(f"12 Farey brackets OK. Largest lower bounds: {len(str(bound))} and "
          f"{len(early[-1]['minimum_denominator'])} digits.")

    source = (PROJECT / "Round19/HeightIndep_500.lean").read_text("utf8")
    rows = re.findall(r"refine form_vanishes A B C (\d+) (\d+) (\d+)", source)
    assert len(rows) == 3
    for row in rows:
        q, p, s = map(int, row)
        assert all(abs(q*x - y) <= F(1, 4*10**163) for (interval, y) in ((e, p), (pi, s))
                   for x in interval)
    (a,b,c), (d,f,g), (h,i,j) = [list(map(int, row)) for row in rows]
    det = a*(f*j-g*i) - b*(d*j-g*h) + c*(d*i-f*h)
    assert det != 0
    print(f"Three simultaneous approximations OK for height 10^163. det(q,p,s) = {det}.")


def kernels(pi, e):
    # Expand the proposed H in ordinary powers, then evaluate the *normalized*
    # Bernstein coefficients of the lower and upper polynomials from scratch.
    certificates = json.loads((GPT / "research/round15/two-kernel-certificates.json").read_bytes())
    assert len(certificates) == 4
    for item in certificates:
        q, m, h = item["q"], item["m"], item["H_bernstein"]
        n = len(h)-1
        assert q > 0 and q % 4 == 0 and all(type(k) is int for k in h)
        power = [sum(h[j]*comb(n-j, k-j)*(-1)**(k-j) for j in range(k+1))
                 for k in range(n+1)] + [0]
        assert power[0] == m and sum(power) == 0
        a = [power[k] + (k+1)*power[k+1] for k in range(n+1)]
        a[0] += q
        assert a[0] == sum(a) == 0

        def control(order):
            # (1+t²)A + 2qt(1-t)² T_order(-t), T is the exponential partial sum.
            size = n+2
            poly = [x+y for x, y in zip(a + [0, 0], [0, 0] + a)]
            for k in range(order+1):
                for shift, mult in enumerate([1, -2, 1], start=1):
                    poly[k+shift] += F(2*q*mult*(-1)**k, factorial(k))
            scaled = [F(x, comb(size, k)) for k,x in enumerate(poly)]
            b = [sum(scaled[k] * comb(j, k) for k in range(j+1)) for j in range(size+1)]
            assert b[0] == b[-1] == 0
            return b[1:-1]

        lower, upper = min(control(25)), 3*max(control(26))
        assert lower == F(item["lower_min"]) > 0 and upper == F(item["upper"])
        assert all(0 < q*(x+y-4)-m < upper for x,y in zip(pi,e))
        print(f"Degree {n:3}, q={q:3}, m={m:3}. Strict interior positivity OK. "
              f"Uniform upper bound {float(upper):.8g}.")


def branches():
    # sqrt(1-9/25) from the germ at 0. The omitted term after k is
    # divisible by 3^(2k+2) since binomial(1/2,j) has only powers of 2 below.
    s = term = F(1)
    for k in range(1, 101):
        term *= F(3-2*k, 2*k)*F(-9, 25)
        s += term
        assert s > F(4, 5) and (s+F(4,5)).numerator % 3**(2*k+2) == 0
    assert s - F(4,5) < F(1, 10**45)
    # Cubes among the units and the partial sums of exp_3(3).
    assert {pow(j, 3, 9) for j in range(9)} == {0, 1, 8}
    s = F(1)
    for j in range(1, 101):
        s += F(3**j, factorial(j))
        assert (s - 4).numerator % 9 == 0 and s.denominator % 3
    print("3-adic controls OK for 100 truncations each. Square-root branches differ.")


def artin_hasse():
    # Alternative derivation by truncated product, without using the notebook
    # recurrence n*a_n = sum(a_(n-3^k)). Here z is evaluated at 1.
    n = 243
    coeff = [F(1)] + [F(0)]*n
    for stride in (1, 3, 9, 27, 81, 243):
        factor = [F(1, stride**j * factorial(j)) for j in range(n//stride+1)]
        coeff = [sum(coeff[k-j*stride]*v for j, v in enumerate(factor[:1+k//stride]))
                 for k in range(n+1)]
    ah = sum(coeff)
    common = lcm(*(v.denominator for v in coeff))
    plain = sum(F(3**k, factorial(k)) for k in range(n+1))
    assert common % 3 and 10**418 <= common < 10**419
    assert ah.denominator == plain.denominator and 10**417 <= plain.denominator < 10**418
    # Next term lower bound, geometric majorant upper bound.
    first = F(3**244, factorial(244))
    assert 185 < first * 10**364 < first * F(245, 242) * 10**364 < 189
    low = sum(F(3**k, 2**k * factorial(k)) for k in range(61))
    high = low + F(3**61, 2**61 * factorial(61)) * F(124, 121)
    assert F(23465, 10**6) < low-ah < high-ah < F(23466, 10**6)
    print("Order 243. Equal 418-digit reduced denominators. Coefficient LCM: 419 digits.")
    print("Error for exp(3) between 1.85e-362 and 1.89e-362. Artin-Hasse between .023465 and .023466.")


def calibration(pi, e):
    # Integer interval arithmetic at fixed point. Reproduce the raw height
    # convention of Round 6. For the control H is c_0, before combining N,D.
    scale = 10**350
    def enclose(interval):
        a, b = interval
        return a*scale//1, -((-b)*scale//1)
    def product(a, b):
        terms = [x*y for x in a for y in b]
        return min(terms)//scale, -((-max(terms))//scale)
    def times(k, a):
        return sorted([k*x for x in a])
    def plus(a, b):
        return tuple(x+y for x,y in zip(a,b))

    p, y = enclose(pi), enclose(e)
    source = GEMINI / "experiments/pade_and_determinants/r06_output.txt"
    logged = re.findall(r"^ *(\d+) +\+0\.(\d{3}) +\+0\.(\d{3}) *$",
                        source.read_text("utf8"), re.M)
    assert [int(row[0]) for row in logged] == [10, 20, 40, 80]
    for order, mixed, control in logged:
        n = int(order)
        # N(z) = sum(c_k z^k), D(z) = N(-z). After z = r + i*pi,
        # compute coefficients of N(z)-exp(z)D(z) in powers of i*pi.
        c = [factorial(2*n-k)//(factorial(k)*factorial(n-k)) for k in range(n+1)]
        assert int(control) > int(mixed)
        for r, target in [(1, int(mixed)), (0, int(control))]:
            H = 0
            real = imag = (0, 0)
            power = (scale, scale)
            for j in range(n+1):
                terms = [c[k]*comb(k,j)*r**(k-j) for k in range(j, n+1)]
                a = sum(terms)
                b = sum((-1)**k*t for k,t in enumerate(terms, j))
                H = max(H, abs(a), abs(b))
                coeff = plus((a*scale, a*scale), times(b, y if r else (scale, scale)))
                z = times((-1)**(j//2), product(coeff, power))
                if j % 2:
                    imag = plus(imag, z)
                else:
                    real = plus(real, z)
                power = product(power, p)
            def square(bounds):
                a, b = bounds
                return 0 if a <= 0 <= b else min(a*a, b*b), max(a*a, b*b)
            low, high = plus(square(real), square(imag))
            # Compare eta with (target +/- 0.5)/1000 using integer powers.
            # Round outward to reduce operand sizes before raising to 1000.
            size = 10**220
            low = low*size // scale**2
            high = -((-high)*size // scale**2)
            assert 0 < low <= high
            assert high**1000 * H**(2*target-1) < size**1000 < low**1000 * H**(2*target+1)
        print(f"Order {n:2}. Certified raw exponent rounding: 0.{mixed} mixed, 0.{control} pi-only.")



if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. Checks require assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-index", action="store_true")
    provenance(parser.parse_args().write_index)
    pi, e = constants()
    bounds(pi, e)
    kernels(pi, e)
    branches()
    artin_hasse()
    calibration(pi, e)
