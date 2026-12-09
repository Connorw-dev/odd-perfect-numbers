
import numpy as np, time, json, heapq, math
import cypari2
from sympy import factorint, divisors, totient
from famlib2 import analyse, primes_upto
pari = cypari2.Pari()
pari.allocatemem(200*10**6)
pari.default("factor_proven", 1)

def vpow(x, e, m):
    r = np.ones_like(x); b = x % m
    while e:
        if e & 1: r = (r*b) % m
        b = (b*b) % m; e >>= 1
    return r

def q_mod(q, C):
    if q < 2**63: return np.int64(q) % C
    r = np.zeros_like(C)
    bits = q.bit_length(); k = (bits + 30)//31
    two31 = np.int64(2**31) % C
    for i in reversed(range(k)):
        chunk = (q >> (31*i)) & 0x7FFFFFFF
        r = (r * two31 + np.int64(chunk)) % C
    return r

def build_g(g, P, B=10**8, max_expand=6000, time_limit=60, full_digits=55, check_every=150):
    f = factorint(g); roots = sorted(f)
    needs = {s: (g-1)//f[s] + 1 for s in roots}
    forbid = [roots[0]] if (len(f) == 1 and list(f.values())[0] % 2 == 0) else []
    Q = P[P < B]; C = Q[(np.gcd(Q-1, g) > 1) & (g % Q != 0)]
    pieces = [d for d in divisors(g) if d > 1]
    t0 = time.time(); adj = {}; seen = set(roots); heap = list(roots); heapq.heapify(heap); res = None
    while heap and len(adj) < max_expand and time.time()-t0 < time_limit:
        q = heapq.heappop(heap)
        if q in adj: continue
        x = q_mod(q, C); ok = (x != 0) & (x != 1)
        hits = set(C[ok & (vpow(x, g, C) == 1)].tolist())
        lq = len(str(q))
        for d in pieces:
            if int(totient(d)) * math.log10(q) <= full_digits:
                v = int(pari.polcyclo(d, q))
                for pr in pari.factor(v)[0]:
                    pr = int(pr)
                    if g % pr != 0: hits.add(pr)
        hits.discard(q)
        adj[q] = sorted(hits)
        for l in hits:
            if l not in seen: seen.add(l); heapq.heappush(heap, l)
        if len(adj) % check_every == 0:
            res = analyse(roots, adj, roots, needs, forbid)
            if res[0]: break
    res = analyse(roots, adj, roots, needs, forbid)
    return {"g": g, "roots": roots, "needs": needs, "forbid": forbid, "ok": res[0], "worst_margin": res[1],
            "failing_x": res[2], "vertices": res[3], "expanded": len(adj), "seconds": round(time.time()-t0,1)}, adj
