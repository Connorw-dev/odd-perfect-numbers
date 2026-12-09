
"""deeprun4: deeprun3 plus phantom counting (families/phantom.py) as the stopping rule; certificates carry "phantoms": true.
derived from deeprun3: deeprun2 plus large prime children (up to 10^100) proved by Lucas-Pratt certificates.
derived from deeprun2: like deeprun (prime r, forced-prime graphs closed by the deep-kill lemma) with tiered ECM.

Every new vertex gets the sieve (primes < 1e8, = 1 mod r) and cheap partial ECM (tier 0, default 40 bits).
Only when a branch runs out of unexpanded vertices is the smallest vertex re-factored at the next tier
(default 52 bits). Children found at any tier are proved primes dividing Phi_r(q), so the certificate is
the same kind as deeprun's. Split mode skips u0 = 2 (N is odd).
Usage: python deeprun2.py r mode time_limit_s [branch_limit_s]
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
    """Lucas-Pratt certificate for a prime n >= MR_LIMIT (recursively for large prime factors of n - 1);
    True if one exists in `certs` afterwards. Small n need none (deterministic Miller-Rabin in the checker)."""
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

def main(r, mode, time_limit, branch_limit=1200, max_digits=2500, B0=5 * 10**4, seed_dead=()):
    beta = (r - 1) // 2; need = r; Y = deepkill.yamada(beta)
    P = famlib2.primes_upto(10**8); C = P[(P % r == 1)]
    cache, ecache = f"certs/r{r}_children.json", f"certs/r{r}_effort.json"
    pcache = f"certs/r{r}_pratt.json"
    try: pratt = {int(k): v for k, v in json.load(open(pcache)).items()}
    except Exception: pratt = {}
    try: kids = {int(k): v for k, v in json.load(open(cache)).items()}
    except Exception: kids = {}
    try: eff = {int(k): v for k, v in json.load(open(ecache)).items()}
    except Exception: eff = {q: 48 for q in kids}          # entries from deeprun used 48 bits (root 64)
    for q in seed_dead: kids.setdefault(q, []); eff[q] = 999
    def save():
        json.dump({str(k): v for k, v in kids.items()}, open(cache, "w"))
        json.dump({str(k): v for k, v in eff.items()}, open(ecache, "w"))
        json.dump({str(k): v for k, v in pratt.items()}, open(pcache, "w"))
    def expand(q, bits):
        hits = set(kids.get(q, []))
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
            eff[q] = 999                                     # too big for ECM: the sieve is all we do
        hits.discard(q); kids[q] = sorted(hits)
    def grow(roots, tlim):
        t0 = time.time(); n = 0
        while True:
            seen = set(roots); stack = list(roots); frontier = []
            while stack:
                q = stack.pop()
                if q in kids:
                    for l in kids[q]:
                        if l not in seen: seen.add(l); stack.append(l)
                else: frontier.append(q)
            cnt = sum(1 for v in seen if v % r == 1)
            if cnt >= need: return "closed", cnt, seen
            if cnt >= need // 2 - 5 and (n % 8 == 0 or not frontier):
                tot = cnt + len(phantom.phantoms(r, seen)) - 1
                if tot >= need: return "closed", tot, seen
            if time.time() - t0 > tlim: return "open", cnt, seen
            if frontier:
                expand(min(frontier), TIERS[0])
            else:
                cands = [v for v in seen if eff.get(v, 0) < TIERS[-1]]
                if not cands: return "stuck", cnt, seen
                v = min(cands); expand(v, next(t for t in TIERS if t > eff.get(v, 0)))
            n += 1
            if n % 10 == 0: save()
    deep = {}
    def deepcheck(seen, roots):
        bad = {}
        for x in seen:
            if x % 4 == 1 and x not in roots:
                if x not in deep: deep[x] = deepkill.deep_witness(x, r, B0)
                if deep[x] is not None: bad[x] = deep[x]
        return bad
    ok_bound, lhs = deepkill.bound(r, B0)
    print(f"r={r} beta={beta} Yamada={Y} B0={B0} deep-kill bound {lhs:.5f} ok={ok_bound} tiers={TIERS}", flush=True)
    t0 = time.time(); union = set()
    if mode == "root":
        st, cnt, seen = grow([r], time_limit); union |= seen
        bad = deepcheck(seen, [r]) if st == "closed" else {}
        res = {"status": st, "count": cnt, "vertices": len(seen), "flagged": {str(k): v for k, v in bad.items()},
               "expanded": sum(1 for v in seen if v in kids), "seconds": round(time.time() - t0)}
        print(f"root: {res}", flush=True)
        roots = [r]; extra = {}
    else:
        xmin = deepkill.pmin(r)
        R = Fraction(2) / (Fraction(xmin, xmin - 1) * Fraction(r, r - 1) * deepkill.BT(r))
        branches = []
        for u in (int(x) for x in pari.primes([3, 5000])):
            if u == r or u % r == 1: continue
            if deepkill.tail(u, Y) > R: branches.append(u)
            else: break
        print(f"pmin={xmin}, R={float(R):.6f}, odd branches u0 < {branches[-1] + 1}: {len(branches)}", flush=True)
        try: res = json.load(open(f"certs/r{r}_split4_results.json"))
        except Exception: res = {}
        roots = [r]; extra = {"pmin": xmin, "branches": branches}
        for u0 in branches:
            if res.get(str(u0), {}).get("status") == "closed" and not res[str(u0)]["flagged"]:
                st, cnt, seen = grow([r, u0], 0); union |= seen; continue
            tb = time.time()
            st, cnt, seen = grow([r, u0], branch_limit); union |= seen
            bad = deepcheck(seen, [r, u0]) if st == "closed" else {}
            res[str(u0)] = {"status": st, "count": cnt, "vertices": len(seen), "flagged": {str(k): v for k, v in bad.items()},
                            "seconds": round(time.time() - tb)}
            print(f"u0={u0}: {st}, T-primes {cnt}, vertices {len(seen)}, flagged {bad}, {time.time() - tb:.0f}s (total {time.time() - t0:.0f}s)", flush=True)
            save(); json.dump(res, open(f"certs/r{r}_split4_results.json", "w"))
            if time.time() - t0 > time_limit: print("time budget reached", flush=True); break
        print("closed:", sum(v["status"] == "closed" and not v["flagged"] for v in res.values()), "of", len(branches), flush=True)
    save()
    cert = {"kind": "prime-r deep-kill certificate", "mode": mode, "phantoms": True, "r": r, "beta": beta, "roots": roots, "B0": B0,
            "yamada_bound": Y, "results": res, **extra, "pratt": {str(k): v for k, v in pratt.items()},
            "adj": {str(q): kids[q] for q in sorted(union) if q in kids}}
    json.dump(cert, open(f"certs/prime_{r}_{mode}_deep.json", "w"))
    print("certificate written", flush=True)

if __name__ == "__main__":
    a = sys.argv
    main(int(a[1]), a[2], float(a[3]), float(a[4]) if len(a) > 4 else 1200)
