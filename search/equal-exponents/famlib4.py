
import numpy as np, time, json, heapq
from sympy import factorint, divisors, totient
import famlib3
from famlib2 import dominators

def failing_branches(roots, adj, needs, forbid=()):
    allv = set(roots) | set(adj) | {l for vs in adj.values() for l in vs}
    order = list(roots) + sorted(allv - set(roots))
    idx = {v:i+1 for i,v in enumerate(order)}; n = len(order)+1
    succ = [[] for _ in range(n)]; succ[0] = [idx[r] for r in roots]
    for q, ls in adj.items(): succ[idx[q]] = [idx[l] for l in ls]
    idom, rpo = dominators(n, succ, 0)
    subs = {}
    for s in roots:
        t = [0] + [1 if v % s == 1 else 0 for v in order]; sub = t[:]
        for v in reversed(rpo):
            if v != 0 and idom[v] != v: sub[idom[v]] += sub[v]
        subs[s] = (sum(t), sub)
    fails = []
    for x in [None] + [v for v in order if v % 4 == 1 and v not in forbid]:
        ok = any(subs[s][0] - (0 if x is None else subs[s][1][idx[x]]) >= needs[s] for s in roots if s != x)
        if not ok: fails.append(x)
    return fails

def odd_prime_factors(n):
    return sorted(p for p in factorint(n) if p != 2)

def close_branch(g, x, adj, P, time_limit=60, B=10**8, full_digits=55):
    """Branch p = x (x prime = 1 mod 4). Lemma E: odd primes dividing x+1 lie in S. Every forced prime != x lies in S.
       Expand (reusing adj) from roots_x avoiding x until some s | g, s != x, has #(forced = 1 mod s) >= need_s."""
    f = factorint(g); pf = sorted(f); needs = {s: (g-1)//f[s] + 1 for s in pf}
    extra = [r for r in odd_prime_factors(x + 1) if r not in pf]
    roots_x = [s for s in pf if s != x] + extra
    Q = P[P < B]; C = Q[(np.gcd(Q-1, g) > 1) & (g % Q != 0)]
    pieces = [d for d in divisors(g) if d > 1]
    new_adj = {}
    seen = set(roots_x); heap = list(roots_x); heapq.heapify(heap); t0 = time.time()
    def counts():
        return {s: sum(1 for v in seen if v % s == 1) for s in pf if s != x}
    while heap and time.time() - t0 < time_limit:
        c = counts()
        if any(c[s] >= needs[s] for s in c): break
        q = heapq.heappop(heap)
        if q in adj: ls = adj[q]
        elif q in new_adj: ls = new_adj[q]
        else:
            xm = famlib3.q_mod(q, C); ok = (xm != 0) & (xm != 1)
            hits = set(C[ok & (famlib3.vpow(xm, g, C) == 1)].tolist())
            lq = len(str(q))
            for d in pieces:
                if int(totient(d)) * lq <= full_digits:
                    v = int(famlib3.pari.polcyclo(d, q))
                    for pr in famlib3.pari.factor(v)[0]:
                        pr = int(pr)
                        if g % pr != 0: hits.add(pr)
            hits.discard(q); ls = sorted(hits); new_adj[q] = ls
        for l in ls:
            if l != x and l not in seen: seen.add(l); heapq.heappush(heap, l)
    c = counts()
    ok = any(c[s] >= needs[s] for s in c)
    return ok, extra, new_adj, c, needs
