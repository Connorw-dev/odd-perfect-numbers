#!/usr/bin/env python3
"""Checker for combined forced-prime certificates ("several families at once").

Setting. N is an odd perfect number, N = p^a * prod_{q in S} q^{e_q} with p = a = 1 (mod 4).
Hypothesis H(D): every prime d in the list D divides e_q + 1 for every q in S.
Then Phi_d(q) divides sigma(q^{e_q}) for every d in D and q in S, and e_q >= E := lcm(D) - 1.
Each d in D divides N (Kanold: d^4 | N), and d = 3 (mod 4) gives d in S.

Certificate: JSON {"adjacency": [[q, [l, ...]], ...]}, vertex 0 a super-root whose children are the roots
(the primes of D, all = 3 mod 4). Every other edge q -> l must satisfy: l prime, l not in D, and
l | Phi_d(q) for some d in D.

The checker verifies, with its own code and nothing from the search:
  1. every vertex is prime (deterministic Miller-Rabin, first 13 prime bases; all vertices < 3.317e24);
  2. every edge;
  3. every vertex is reachable from the super-root;
  4. for every placement x of p (x = none, or a vertex x = 1 (mod 4) not in D) the set R_x of vertices
     reachable while avoiding x, via a dominator tree (Cooper-Harvey-Kennedy), and optionally by plain
     search over every placement (--bfs);
  5. the forced abundancy A(x) = prod_{v in R_x} sigma(v^E)/v^E * (x+1)/x (last factor only for x != none),
     at 40 significant digits; prints A(none) and min_x A(x);
  6. for each prime s given with --free (s not in D, s != 1 (mod d) for d in D), the two margins
     A_min * sigma(s^E)/s^E (s in S) and, if s = 1 (mod 4), A(none) * (s+1)/s (s = p);
     s is excluded from N when both exceed 2.
Exit status 0 only if 1-3 hold.
Usage: verify_family_multi.py CERT.json --D 7,11 [--free 3,5,13,...] [--bfs]
"""
import sys, json, argparse
from mpmath import mp, mpf, log as mlog, exp as mexp

mp.dps = 40
MR13 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
MR_BOUND = 3317044064679887385961981


def is_prime(n):
    if n < 2:
        return False
    for b in MR13:
        if n % b == 0:
            return n == b
    if n >= MR_BOUND:
        raise ValueError("vertex too large for the deterministic Miller-Rabin bound: %d" % n)
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR13:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def divides_phi(l, d, q):
    """l | Phi_d(q) for prime d: Phi_d(q) = 1 + q + ... + q^(d-1)."""
    return sum(pow(q, i, l) for i in range(d)) % l == 0


def dominators(adj, root):
    preds = {}
    for u, ts in adj.items():
        for w in ts:
            preds.setdefault(w, []).append(u)
    post, seen, stack = [], {root}, [(root, iter(adj.get(root, ())))]
    while stack:
        u, it = stack[-1]
        for w in it:
            if w not in seen:
                seen.add(w)
                stack.append((w, iter(adj.get(w, ()))))
                break
        else:
            stack.pop()
            post.append(u)
    po = {v: i for i, v in enumerate(post)}
    idom = {root: root}

    def meet(a, b):
        while a != b:
            while po[a] < po[b]:
                a = idom[a]
            while po[b] < po[a]:
                b = idom[b]
        return a
    changed = True
    while changed:
        changed = False
        for b in reversed(post[:-1]):
            new = None
            for p in preds.get(b, ()):
                if p in idom:
                    new = p if new is None else meet(p, new)
            if idom.get(b) != new:
                idom[b] = new
                changed = True
    return idom, seen


def reach_avoiding(adj, root, x):
    seen, stack = {root}, [root]
    while stack:
        u = stack.pop()
        for w in adj.get(u, ()):
            if w != x and w not in seen:
                seen.add(w)
                stack.append(w)
    return seen


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--D", required=True)
    ap.add_argument("--free", default="")
    ap.add_argument("--bfs", action="store_true")
    a = ap.parse_args()
    D = [int(t) for t in a.D.split(",")]
    for d in D:
        assert is_prime(d) and d % 4 == 3, "roots must be primes = 3 mod 4"
    L = 1
    for d in D:
        L *= d
    E = L - 1
    adj = {int(q): [int(t) for t in ts] for q, ts in json.load(open(a.cert))["adjacency"]}
    assert sorted(adj.get(0, [])) == sorted(D), "super-root 0 must point to exactly the roots"
    verts = (set(adj) | {t for ts in adj.values() for t in ts}) - {0}
    ok = True
    bad_p = [v for v in verts if not is_prime(v)]
    print("vertices %d, max %d, non-primes %d" % (len(verts), max(verts), len(bad_p)))
    ok &= not bad_p
    nbad = 0
    nedge = 0
    for q, ts in adj.items():
        if q == 0:
            continue
        for l in ts:
            nedge += 1
            if l in D or l == q or not any(divides_phi(l, d, q) for d in D):
                nbad += 1
    print("edges %d, bad edges %d" % (nedge, nbad))
    ok &= nbad == 0
    idom, seen = dominators(adj, 0)
    print("reachable from roots: %d of %d" % (len(seen) - 1, len(verts)))
    ok &= (seen - {0}) == verts
    # Euler tour of the dominator tree: R_x = V minus subtree(x)
    ch = {}
    for v, d in idom.items():
        if v != d:
            ch.setdefault(d, []).append(v)
    tin, tout, order, st = {}, {}, [], [(0, 0)]
    while st:
        v, s = st.pop()
        if s == 0:
            tin[v] = len(order)
            order.append(v)
            st.append((v, 1))
            for c in ch.get(v, ()):
                st.append((c, 0))
        else:
            tout[v] = len(order)

    def logh(v):
        V = mpf(v)
        return mlog((V ** (E + 1) - 1) / ((V - 1) * V ** E)) if E <= 200 else mlog(V / (V - 1) * (1 - V ** (-(E + 1))))
    lh = [mpf(0)] + [logh(v) for v in order[1:]]
    pre = [mpf(0)]
    for t in lh:
        pre.append(pre[-1] + t)
    tot = pre[-1]
    placements = [x for x in order[1:] if x % 4 == 1 and x not in D]
    best = None
    for x in placements:
        la = tot - (pre[tout[x]] - pre[tin[x]]) + mlog(mpf(x + 1) / x)
        if best is None or la < best[0]:
            best = (la, x)
    A_none, A_min, x_min = mexp(tot), mexp(best[0]), best[1]
    A_min = min(A_min, A_none)
    print("E = %d; A(none) = %s; A_min = %s at x = %s" % (E, mp.nstr(A_none, 12), mp.nstr(A_min, 12), x_min))
    if a.bfs:
        # brute force: plain search for every placement, compare with the dominator subtree
        mism = 0
        for x in placements:
            R = reach_avoiding(adj, 0, x) - {0}
            if len(R) != len(verts) - (tout[x] - tin[x]):
                mism += 1
        print("plain search over %d placements: mismatches %d" % (len(placements), mism))
        ok &= mism == 0
    for s in [int(t) for t in a.free.split(",") if t]:
        assert s not in D and all(s % d != 1 for d in D) and s not in verts
        hs = mexp(logh(s))
        mS = A_min * hs
        mp_ = A_none * mpf(s + 1) / s if s % 4 == 1 else None
        ex = mS > 2 and (mp_ is None or mp_ > 2)
        print("free prime %d: in S -> %s%s => %s" % (s, mp.nstr(mS, 10),
              "" if mp_ is None else ", = p -> %s" % mp.nstr(mp_, 10), "EXCLUDED" if ex else "not excluded"))
    print("certificate structure:", "OK" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
