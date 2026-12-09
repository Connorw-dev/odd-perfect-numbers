
"""Prime r = 2*beta + 1: forced-prime graphs closed with the deep-kill lemma (families/deepkill.py).

mode root : graph from [r] (r is in S by Lemma G'), grown smallest-first until 2*beta + 1 primes = 1 (mod r)
            are reached; every reached vertex = 1 (mod 4) must pass the deep kill (so it is not p).
mode split: case split on u0 = least prime of N that is not r and not = 1 (mod r) (all such primes are
            non-special, since p = 1 mod r). Abundancy bounds u0: prod_W w/(w-1) > R needs tail(u0, Y) > R.
            Each branch grows the graph from [r, u0].
Usage: python deeprun.py r mode time_limit_s [branch_limit_s]
"""
import sys, json, time, math
sys.path.insert(0, "families")
import numpy as np, flint
import famlib2, famlib3, deepkill
from fractions import Fraction
pari = famlib3.pari
pari.allocatemem(300 * 10**6, 800 * 10**6, silent=True)
MR_LIMIT = 3317044064679887385961981

def main(r, mode, time_limit, branch_limit=1200, bits=48, root_bits=64, max_digits=2500, B0=5 * 10**4):
    beta = (r - 1) // 2; need = r; Y = deepkill.yamada(beta)
    P = famlib2.primes_upto(10**8); C = P[(P % r == 1)]
    cache = f"certs/r{r}_children.json"
    try: kids = {int(k): v for k, v in json.load(open(cache)).items()}
    except Exception: kids = {}
    def save(): json.dump({str(k): v for k, v in kids.items()}, open(cache, "w"))
    def children(q):
        if q in kids: return kids[q]
        x = famlib3.q_mod(q, C); ok = (x != 0) & (x != 1)
        hits = set(int(t) for t in C[ok & (famlib3.vpow(x, r, C) == 1)].tolist())
        if (r - 1) * math.log10(q) <= max_digits:
            v = int(pari.polcyclo(r, q))
            for l in sorted(hits) + [r]:
                while v % l == 0: v //= l
            if v > 1:
                for pr, e in flint.fmpz(v).factor_smooth(bits=(root_bits if q == r else bits)):
                    pr = int(pr)
                    if 1 < pr < MR_LIMIT and pr % r == 1 and pari.isprime(pr): hits.add(pr)
        hits.discard(q); kids[q] = sorted(hits); return kids[q]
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
            if not frontier: return "stuck", cnt, seen
            if time.time() - t0 > tlim: return "open", cnt, seen
            children(min(frontier)); n += 1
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
    print(f"r={r} beta={beta} Yamada={Y} B0={B0} deep-kill bound {lhs:.5f} ok={ok_bound}", flush=True)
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
        for u in (int(x) for x in pari.primes([2, 5000])):
            if u == r or u % r == 1: continue
            if deepkill.tail(u, Y) > R: branches.append(u)
            else: break
        print(f"pmin={xmin}, R={float(R):.6f}, branches u0 < {branches[-1] + 1}: {len(branches)}", flush=True)
        res = {}; roots = [r]; extra = {"pmin": xmin, "branches": branches}
        for u0 in branches:
            tb = time.time()
            st, cnt, seen = grow([r, u0], branch_limit); union |= seen
            bad = deepcheck(seen, [r, u0]) if st == "closed" else {}
            res[str(u0)] = {"status": st, "count": cnt, "vertices": len(seen), "flagged": {str(k): v for k, v in bad.items()},
                            "seconds": round(time.time() - tb)}
            print(f"u0={u0}: {st}, T-primes {cnt}, vertices {len(seen)}, flagged {bad}, {time.time() - tb:.0f}s (total {time.time() - t0:.0f}s)", flush=True)
            save(); json.dump(res, open(f"certs/r{r}_split_results.json", "w"))
            if time.time() - t0 > time_limit: print("time budget reached", flush=True); break
        print("closed:", sum(v["status"] == "closed" and not v["flagged"] for v in res.values()), "of", len(branches), flush=True)
    save()
    cert = {"kind": "prime-r deep-kill certificate", "mode": mode, "r": r, "beta": beta, "roots": roots, "B0": B0,
            "yamada_bound": Y, "results": res, **extra,
            "adj": {str(q): kids[q] for q in sorted(union) if q in kids}}
    json.dump(cert, open(f"certs/prime_{r}_{mode}_deep.json", "w"))
    print("certificate written", flush=True)

if __name__ == "__main__":
    a = sys.argv
    main(int(a[1]), a[2], float(a[3]), float(a[4]) if len(a) > 4 else 1200)
