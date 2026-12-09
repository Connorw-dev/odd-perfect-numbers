
import numpy as np, time, json, heapq, math
import cypari2, flint
from sympy import factorint, divisors, totient
pari = cypari2.Pari()
pari.allocatemem(300*10**6)
pari.default("factor_proven", 1)

def primes_upto(n):
    s = np.ones(n//2, dtype=bool); s[0]=False
    for i in range(1, int(n**0.5)//2+1):
        if s[i]:
            p=2*i+1; s[p*p//2::p]=False
    return np.concatenate(([2], 2*np.nonzero(s)[0]+1)).astype(np.int64)

def cyclotomic_value(d, q):
    return int(pari.polcyclo(d, q))

def proven_prime(n):
    return bool(pari.isprime(n))

def prime_factors_found(v, full_digits=60, smooth_bits=36):
    """Set of proven primes dividing v (complete if v has <= full_digits digits, else those below ~2^smooth_bits plus any prime cofactor)."""
    out = set()
    if v < 2: return out
    if len(str(v)) <= full_digits:
        f = pari.factor(v)
        for pr in f[0]: out.add(int(pr))
        return out
    for pr, e in flint.fmpz(v).factor_smooth(bits=smooth_bits):
        pr = int(pr)
        if proven_prime(pr): out.add(pr)
    return out

def dominators(n, succ, root=0):
    order=[]; seen=[False]*n; stack=[(root,0)]; seen[root]=True
    while stack:
        v,i = stack.pop()
        if i < len(succ[v]):
            stack.append((v,i+1)); w = succ[v][i]
            if not seen[w]: seen[w]=True; stack.append((w,0))
        else: order.append(v)
    rpo = order[::-1]; num = {v:k for k,v in enumerate(rpo)}
    pred = [[] for _ in range(n)]
    for v in rpo:
        for w in succ[v]: pred[w].append(v)
    idom = [-1]*n; idom[root]=root
    def inter(a,b):
        while a!=b:
            while num[a] > num[b]: a = idom[a]
            while num[b] > num[a]: b = idom[b]
        return a
    changed=True
    while changed:
        changed=False
        for v in rpo[1:]:
            ps = [u for u in pred[v] if idom[u] != -1]
            new = ps[0]
            for u in ps[1:]: new = inter(u, new)
            if idom[v] != new: idom[v]=new; changed=True
    return idom, rpo

def analyse(roots, adj, count_primes, needs, forbid_p=()):
    """Super-root 0 -> roots. For every possible special prime x (a vertex = 1 mod 4, or none):
       success if some counting prime s (s in S in that branch) has #(vertices = 1 mod s reachable avoiding x) >= needs[s].
       forbid_p: vertices proved != p by other means (e.g. Lemma P). Returns (ok, worst_margin, failing x list)."""
    verts = list(roots) + [v for v in adj if v not in roots]
    for vs in adj.values():
        for l in vs:
            if l not in verts: pass
    allv = set(roots) | set(adj) | {l for vs in adj.values() for l in vs}
    order = list(roots) + sorted(allv - set(roots))
    idx = {v:i+1 for i,v in enumerate(order)}; n = len(order)+1
    succ = [[] for _ in range(n)]
    succ[0] = [idx[r] for r in roots]
    for q, ls in adj.items(): succ[idx[q]] = [idx[l] for l in ls]
    idom, rpo = dominators(n, succ, 0)
    reach = [v for v in range(1, n) if idom[v] != -1]
    subs = {}
    for s in count_primes:
        t = [0]*n
        for v in reach:
            if order[v-1] % s == 1: t[v] = 1
        sub = t[:]
        for v in reversed(rpo):
            if v != 0 and idom[v] != v: sub[idom[v]] += sub[v]
        subs[s] = (sum(t), sub)
    fails = []; worst = None
    for v in [None] + [v for v in reach if order[v-1] % 4 == 1 and order[v-1] not in forbid_p]:
        x = None if v is None else order[v-1]
        best = None
        for s in count_primes:
            if x == s: continue
            tot, sub = subs[s]
            c = tot - (0 if v is None else sub[v])
            m = c - needs[s]
            best = m if best is None else max(best, m)
        if best is None or best < 0: fails.append(x)
        worst = best if worst is None else (min(worst, best) if best is not None else worst)
    return (len(fails) == 0), worst, fails[:10], len(allv)

def build(roots, pieces, count_primes, needs, forbid_p=(), max_expand=20000, time_limit=600,
          full_digits=60, smooth_bits=36, check_every=300):
    """Forced-prime graph: edge q -> l when l | Phi_d(q) for some d in pieces, l not in count/roots set as a factor of d.
       Expands smallest primes first; checks the branch analysis every check_every expansions."""
    t0 = time.time(); adj = {}; seen = set(roots); heap = list(roots); heapq.heapify(heap)
    last = None
    while heap and len(adj) < max_expand and time.time()-t0 < time_limit:
        q = heapq.heappop(heap)
        if q in adj: continue
        hits = set()
        for d in pieces:
            v = cyclotomic_value(d, q)
            for l in prime_factors_found(v, full_digits, smooth_bits):
                if d % l != 0:            # l | d can only be a root prime; roots are added separately
                    hits.add(l)
        hits.discard(q)
        adj[q] = sorted(hits)
        for l in hits:
            if l not in seen: seen.add(l); heapq.heappush(heap, l)
        if len(adj) % check_every == 0:
            last = analyse(roots, adj, count_primes, needs, forbid_p)
            if last[0]: break
    last = analyse(roots, adj, count_primes, needs, forbid_p)
    return {"ok": last[0], "worst_margin": last[1], "failing_x": last[2], "vertices": last[3],
            "expanded": len(adj), "seconds": round(time.time()-t0,1), "adj": adj}
