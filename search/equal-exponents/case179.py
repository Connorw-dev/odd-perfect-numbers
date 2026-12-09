
"""beta = 89 (g = r = 179) by a case split on the smallest non-special prime u0 that is not = 1 (mod r).
Abundancy + Yamada's bound force u0 < M; each branch u0 roots a forced-prime graph at {r, u0}."""
import sys, json, time, math
sys.path.insert(0, "families")
import numpy as np, cypari2, flint
import famlib2, famlib3
from famlib2 import analyse
pari = famlib3.pari
pari.allocatemem(300 * 10**6, 900 * 10**6, silent=True)
r = 179; beta = (r - 1) // 2
YAMADA = 2 * beta * beta + 8 * beta + 2            # |S| <= this (Yamada)
P = famlib2.primes_upto(10**8); C = P[(P % r == 1)]
CACHE = "certs/case179_children.json"
try:
    kids = {int(k): v for k, v in json.load(open(CACHE)).items()}
except Exception:
    kids = {}
def children(q):
    if q in kids: return kids[q]
    x = famlib3.q_mod(q, C); ok = (x != 0) & (x != 1)
    hits = set(C[ok & (famlib3.vpow(x, r, C) == 1)].tolist())
    if (r - 1) * math.log10(q) <= 2500:
        v = int(pari.polcyclo(r, q))
        for pr, e in flint.fmpz(v).factor_smooth(bits=48):
            pr = int(pr)
            if pr > 1 and pr != r and pari.isprime(pr): hits.add(pr)
    hits.discard(q); kids[q] = sorted(hits); return kids[q]
def save(): json.dump({str(k): v for k, v in kids.items()}, open(CACHE, "w"))
# --- abundancy cutoff ---
Tsmall = [int(t) for t in C[:r - 1]]
BT = math.prod(t / (t - 1) for t in Tsmall)
pmin = next(int(q) for q in C if q % 4 == 1)          # p = 1 mod 4r
Areq = 2 / ((pmin / (pmin - 1)) * (r / (r - 1)) * BT)
def tail_product(M, count):
    lp = math.log(M) ; ps = pari.primes([M, 10**7]); prod = 1.0
    for q in ps[:count]: prod *= int(q) / (int(q) - 1)
    return prod
M = 50
while tail_product(M, YAMADA) * 1.0000001 >= Areq: M += 50
print(f"B_T = {BT:.6f}, p >= {pmin}, required U-abundancy > {Areq:.6f}; smallest U-prime < M = {M}", flush=True)
# --- branches ---
branches = [int(u) for u in pari.primes([2, M]) if int(u) != r and int(u) % r != 1]
print("branches:", len(branches), flush=True)
results = {}; t0 = time.time()
for u0 in branches:
    roots = [r, u0]; adj = {}
    tb = time.time(); status = "open"
    while time.time() - tb < 1200:
        # expand the reachable frontier, smallest first, a few at a time
        seen = set(roots); stack = list(roots); frontier = []
        while stack:
            q = stack.pop()
            if q not in adj:
                if q in kids: adj[q] = kids[q]
                else: frontier.append(q); continue
            for l in adj[q]:
                if l not in seen: seen.add(l); stack.append(l)
        res = analyse(roots, adj, [r], {r: r}, [r, u0])
        if res[0]: status = "closed"; break
        if not frontier: status = "stuck"; break
        for q in sorted(frontier)[:5]: adj[q] = children(q)
    results[u0] = {"status": status, "vertices": res[3], "worst": res[1], "failing": res[2][:6]}
    print(f"u0={u0}: {status}, vertices {res[3]}, worst margin {res[1]}, failing {res[2][:4]}, {time.time()-t0:.0f}s", flush=True)
    save(); json.dump(results, open("certs/case179_results.json", "w"))
    if time.time() - t0 > 13000: print("time budget reached"); break
print("closed:", sum(v["status"] == "closed" for v in results.values()), "of", len(branches), flush=True)
