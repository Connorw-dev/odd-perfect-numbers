
"""Good/dead classification for a prime r with a dead root (r = 179 first).

Global argument (replaces the split on the least outside prime): call an odd prime u (u != r, u != 1 mod r)
GOOD if the forced graph from [r, u] contains a hub h0 whose reach alone already forces |T| > 2*beta
(known T-vertices + phantom cofactors - 1 >= 2*beta + 1) and every vertex = 1 mod 4 in reach([r, u]) passes the
deep kill. If u were in S, that reach would be forced: contradiction. So no good prime divides N, and all primes
of W (outside {r} and 1 mod r) are dead or >= X. Contradiction if
    prod_{u < X not good} u/(u-1) * tail(X, Y) <= R = 2 / (pmin/(pmin-1) * r/(r-1) * B_T(r)).
"""
import sys, json, time, math
sys.path.insert(0, "families")
import numpy as np, flint
import famlib2, famlib3, deepkill, phantom
from fractions import Fraction
pari = famlib3.pari
pari.allocatemem(300 * 10**6, 800 * 10**6, silent=True)
MR_LIMIT = 3317044064679887385961981
TIERS = (40, 52)

def pratt_cert(n, certs, depth=0):
    if n < MR_LIMIT or n in certs: return True
    if depth > 20: return False
    m = n - 1; fac = []
    for q, e in flint.fmpz(m).factor_smooth(bits=64):
        q, e = int(q), int(e)
        if not pari.isprime(q): return False
        if q >= MR_LIMIT and not pratt_cert(q, certs, depth + 1): return False
        fac.append((q, e))
    prod = 1
    for q, e in fac: prod *= q ** e
    if prod != m: return False
    for a in range(2, 2000):
        if pow(a, m, n) == 1 and all(pow(a, m // q, n) != 1 for q, _ in fac):
            certs[n] = {"a": a, "f": [[q, e] for q, e in fac]}; return True
    return False

def run(r, X, hub, per_prime=30, total_limit=40000, seed_dead=(), max_digits=2500, B0=5 * 10**4):
    beta = (r - 1) // 2; need = r; Y = deepkill.yamada(beta)
    P = famlib2.primes_upto(10**8); C = P[(P % r == 1)]
    cache, ecache, pcache = f"certs/r{r}_children.json", f"certs/r{r}_effort.json", f"certs/r{r}_pratt.json"
    kids = {int(k): v for k, v in json.load(open(cache)).items()}
    try: eff = {int(k): v for k, v in json.load(open(ecache)).items()}
    except Exception: eff = {q: 48 for q in kids}
    try: pratt = {int(k): v for k, v in json.load(open(pcache)).items()}
    except Exception: pratt = {}
    for q in seed_dead: kids.setdefault(q, []); eff[q] = 999
    extra = {}
    try:
        for k, v in json.load(open(f"certs/r{r}_deepecm.json")).items(): extra[int(k)] = v
    except Exception: pass
    def save():
        json.dump({str(k): v for k, v in kids.items()}, open(cache, "w"))
        json.dump({str(k): v for k, v in eff.items()}, open(ecache, "w"))
        json.dump({str(k): v for k, v in pratt.items()}, open(pcache, "w"))
    def expand(q, bits):
        hits = set(kids.get(q, [])) | set(extra.get(q, []))
        if q not in kids:
            x = famlib3.q_mod(q, C); ok = (x != 0) & (x != 1)
            hits |= set(int(t) for t in C[ok & (famlib3.vpow(x, r, C) == 1)].tolist())
        if (r - 1) * math.log10(q) <= max_digits:
            v = int(pari.polcyclo(r, q))
            for l in sorted(hits) + [r]:
                while v % l == 0: v //= l
            if v > 1:
                for pr, e in flint.fmpz(v).factor_smooth(bits=bits):
                    pr = int(pr)
                    if 1 < pr < 10**100 and pr % r == 1 and pari.isprime(pr) and pratt_cert(pr, pratt): hits.add(pr)
            eff[q] = max(eff.get(q, 0), bits)
        else:
            eff[q] = 999
        hits.discard(q); kids[q] = sorted(hits)
    for q, fs in extra.items():                       # deep-ECM finds on already expanded roots
        if q in kids: kids[q] = sorted(set(kids[q]) | set(fs))
    def reach(roots):
        seen = set(roots); st = list(roots); fr = []
        while st:
            q = st.pop()
            if q in kids:
                for l in kids[q]:
                    if l not in seen: seen.add(l); st.append(l)
            else: fr.append(q)
        return seen, fr
    # 1. certify the hub (grow from it if needed)
    t0 = time.time()
    while True:
        Rh, fr = reach([hub]); kT, ph, tot = phantom.count(r, Rh)
        if tot >= need or not fr: break
        expand(min(fr), TIERS[0])
    print(f"hub {hub}: known T {kT}, phantoms {ph}, |T| >= {tot} (need {need}), {time.time()-t0:.0f}s", flush=True)
    assert tot >= need, "hub not certified"
    def hubreachers():
        rev = {}
        for q, ls in kids.items():
            for l in ls: rev.setdefault(l, []).append(q)
        A = {hub}; st = [hub]
        while st:
            v = st.pop()
            for q in rev.get(v, []):
                if q not in A: A.add(q); st.append(q)
        return A
    A = hubreachers()
    # 2. classify
    try: res = {int(k): v for k, v in json.load(open(f"certs/r{r}_classes.json")).items()}
    except Exception: res = {}
    us = [int(u) for u in pari.primes([3, X - 1]) if int(u) != r and int(u) % r != 1]
    n = 0
    for u in us:
        if res.get(u) == "good": continue
        tu = time.time(); status = "dead"
        while True:
            seen, fr = reach([r, u])
            if seen & A: status = "good"; break
            if time.time() - tu > per_prime: status = "open"; break
            if fr: expand(min(fr), TIERS[0]); continue
            cands = [v for v in seen if eff.get(v, 0) < TIERS[-1]]
            if not cands: status = "dead"; break
            v = min(cands); expand(v, next(t for t in TIERS if t > eff.get(v, 0)))
        if status == "good": A = hubreachers()
        res[u] = status; n += 1
        if n % 25 == 0:
            save(); json.dump({str(k): v for k, v in res.items()}, open(f"certs/r{r}_classes.json", "w"))
            bad = [k for k, v in res.items() if v != "good"]
            print(f"  up to {u}: good {sum(v == 'good' for v in res.values())}, not good {len(bad)}, {time.time()-t0:.0f}s", flush=True)
        if time.time() - t0 > total_limit: print("time budget reached", flush=True); break
    save(); json.dump({str(k): v for k, v in res.items()}, open(f"certs/r{r}_classes.json", "w"))
    # 3. abundancy test
    xmin = deepkill.pmin(r)
    R = Fraction(2) / (Fraction(xmin, xmin - 1) * Fraction(r, r - 1) * deepkill.BT(r))
    D = Fraction(1)
    for u in us:
        if res.get(u) != "good": D *= Fraction(u, u - 1)
    tail = deepkill.tail(X, Y)
    print(f"dead/open below {X}: {sum(1 for u in us if res.get(u) != 'good')}, product {float(D):.5f}; tail {float(tail):.5f}; "
          f"product*tail = {float(D*tail):.5f} vs R = {float(R):.5f} -> {'CLOSED' if D * tail <= R else 'not yet'}", flush=True)
    return res
