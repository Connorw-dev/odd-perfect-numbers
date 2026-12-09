
import numpy as np, time, json, heapq, math
import cypari2, flint
from sympy import factorint, divisors, totient
from famlib2 import analyse, primes_upto
import famlib3
pari = famlib3.pari

def build_g_ecm(g, P, B=10**8, max_expand=4000, time_limit=1800, full_digits=70, ecm_bits=48,
                ecm_max_digits=1500, check_every=50, log=print):
    """Like famlib3.build_g, plus partial ECM (flint factor_smooth) on cyclotomic pieces too big to factor."""
    f = factorint(g); roots = sorted(f)
    needs = {s: (g-1)//f[s] + 1 for s in roots}
    forbid = [roots[0]] if (len(f) == 1 and list(f.values())[0] % 2 == 0) else []
    Q = P[P < B]; C = Q[(np.gcd(Q-1, g) > 1) & (g % Q != 0)]
    pieces = [d for d in divisors(g) if d > 1]
    t0 = time.time(); adj = {}; seen = set(roots); heap = list(roots); heapq.heapify(heap)
    res = None; necm = 0
    while heap and len(adj) < max_expand and time.time()-t0 < time_limit:
        q = heapq.heappop(heap)
        if q in adj: continue
        x = famlib3.q_mod(q, C); ok = (x != 0) & (x != 1)
        hits = set(C[ok & (famlib3.vpow(x, g, C) == 1)].tolist())
        for d in pieces:
            digits = int(totient(d)) * math.log10(q)
            if digits <= full_digits:
                v = int(pari.polcyclo(d, q))
                for pr in pari.factor(v)[0]:
                    pr = int(pr)
                    if g % pr != 0: hits.add(pr)
            elif digits <= ecm_max_digits:
                v = int(pari.polcyclo(d, q)); necm += 1
                for pr, e in flint.fmpz(v).factor_smooth(bits=ecm_bits):
                    pr = int(pr)
                    if g % pr != 0 and pr > 1 and pari.isprime(pr): hits.add(pr)
        hits.discard(q)
        adj[q] = sorted(hits)
        for l in hits:
            if l not in seen: seen.add(l); heapq.heappush(heap, l)
        if len(adj) % check_every == 0:
            res = analyse(roots, adj, roots, needs, forbid)
            log(f"  g={g}: expanded {len(adj)}, vertices {res[3]}, worst margin {res[1]}, failing {res[2][:4]}, {time.time()-t0:.0f}s, ecm calls {necm}")
            if res[0]: break
    res = analyse(roots, adj, roots, needs, forbid)
    return {"g": g, "roots": roots, "needs": needs, "forbid": forbid, "ok": res[0], "worst_margin": res[1],
            "failing_x": res[2], "vertices": res[3], "expanded": len(adj), "seconds": round(time.time()-t0,1)}, adj
