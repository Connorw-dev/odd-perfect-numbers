
import numpy as np, time, json, heapq, os
import cypari2
pari = cypari2.Pari()
pari.allocatemem(300*10**6)
pari.default("factor_proven", 1)
LIM64 = 2**64

def primes_upto(n):
    s = np.ones(n//2, dtype=bool); s[0]=False
    for i in range(1, int(n**0.5)//2+1):
        if s[i]:
            p=2*i+1; s[p*p//2::p]=False
    return np.concatenate(([2], 2*np.nonzero(s)[0]+1)).astype(np.int64)

def vpow(x, e, m):
    r = np.ones_like(x); b = x % m
    while e:
        if e & 1: r = (r*b) % m
        b = (b*b) % m; e >>= 1
    return r

def q_mod(q, C):
    if q < 2**63: return np.int64(q) % C
    hi, lo = q >> 32, q & 0xFFFFFFFF
    return ((np.int64(hi) % C) * (np.int64(2**32) % C) + np.int64(lo)) % C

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

def robust_count(order, adj):
    idx = {v:i for i,v in enumerate(order)}; n = len(order)
    succ = [[idx[l] for l in adj.get(v, [])] for v in order]
    idom, rpo = dominators(n, succ, 0)
    sub = [1]*n
    for v in reversed(rpo):
        if v != 0 and idom[v] != v: sub[idom[v]] += sub[v]
    worst = n-1; worst_x = None
    for v in range(1, n):
        if order[v] % 4 == 1:
            c = (n-1) - sub[v]
            if c < worst: worst, worst_x = c, order[v]
    return worst, worst_x, n-1

def build_family(s, B=10**8, max_expand=4000, time_limit=900, full_digits=60, P=None, log=None):
    """Graph of primes forced into S via edges q -> l with l | Phi_s(q); root s."""
    if P is None: P = primes_upto(B)
    Cs = P[(P < B) & (P % s == 1)]
    nodes = {s: 0}; order = [s]; adj = {}
    heap = [s]; t0 = time.time(); nfull = nsieve = 0
    while heap and len(adj) < max_expand and time.time()-t0 < time_limit:
        q = heapq.heappop(heap)
        if q in adj: continue
        v = (q**s - 1)//(q - 1); hits = set()
        if len(str(v)) <= full_digits:
            f = pari.factor(v); nfull += 1
            for pr in f[0]:
                pr = int(pr)
                if pr != s and pr < LIM64: hits.add(pr)
        else:
            x = q_mod(q, Cs); ok = (x != 0) & (x != 1)
            hits = set(Cs[ok & (vpow(x, s, Cs) == 1)].tolist()); nsieve += 1
        adj[q] = sorted(hits)
        for l in hits:
            if l not in nodes:
                nodes[l] = len(order); order.append(l); heapq.heappush(heap, l)
    return {"s": s, "order": order, "adj": {str(k): v for k, v in adj.items()},
            "seconds": round(time.time()-t0,1), "nfull": nfull, "nsieve": nsieve}
