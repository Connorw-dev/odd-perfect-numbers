#!/usr/bin/env python3
"""
verify_opn_certificates.py -- check the certificates behind the equal-exponent odd perfect number results.

Setting: N = p^a * prod_{q in S} q^(g-1) with p prime, p = a = 1 (mod 4), p not in S, g = 2*beta + 1.
The proofs (see README) reduce each case to a finite certificate; this script re-checks every certificate
from scratch in exact integer arithmetic.

Usage:
    python3 verify_opn_certificates.py FILE [FILE ...]
    python3 verify_opn_certificates.py --brute FILE      (also recompute every branch by breadth-first search)

Certificate kinds (detected from the JSON keys):
  * beta-38 certificate   {"edges_child_parent", "witnesses_1_mod_7", ...}
  * family certificate    {"s", "claimed_K", "adjacency"}       edges q -> l with l | Phi_s(q)
  * per-g certificate     {"g", "adjacency", ...}               edges q -> l with l | (q^g - 1)/(q - 1)
    (for prime g the root g is justified by Lemma G' and, when g = 1 mod 4, p = g is excluded by Lemma P')

Needs only Python 3. Primality: deterministic Miller-Rabin with the first 13 prime bases, which is a proof
below 3,317,044,064,679,887,385,961,981 (Sorenson and Webster 2015). Larger numbers are proved with PARI
(cypari2) or FLINT (python-flint) when installed, and flagged otherwise.
"""
import json
import sys

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
MR_LIMIT = 3317044064679887385961981


def _mr(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


_PARI = None


def _pari():
    """One PARI instance whose stack may grow to 2 GB (APRCL on large primes needs more than the 8 MB default)."""
    global _PARI
    if _PARI is None:
        import cypari2
        _PARI = cypari2.Pari()
        _PARI.allocatemem(64 * 10**6, 2 * 10**9, silent=True)
    return _PARI


def prove_prime(n):
    """(is_prime, method). method ends in '-unproven' when no proof was available."""
    if n < MR_LIMIT:
        return _mr(n), "MR13"
    try:
        return bool(_pari().isprime(n)), "PARI"
    except ImportError:
        pass
    try:
        import flint
        return bool(flint.fmpz(n).is_prime()), "FLINT"
    except ImportError:
        pass
    return _mr(n), "MR13-unproven"


def factorize_small(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def l_divides_phi_prime(l, q, s):
    """For primes s, l with l != s: does l divide Phi_s(q)?  (ord_l(q) = s)"""
    x = q % l
    if x == 0 or x == 1:          # q = 1 (mod l) gives Phi_s(q) = s (mod l), nonzero as l != s
        return False
    return pow(x, s, l) == 1


def l_divides_sigma(l, q, g):
    """Does the prime l divide (q^g - 1)/(q - 1)?"""
    x = q % l
    if x == 0:
        return False
    if x == 1:
        return g % l == 0
    return pow(x, g, l) == 1


def dominator_tree(n, succ, root=0):
    """Cooper-Harvey-Kennedy iterative dominators. Returns (idom, reverse postorder)."""
    order, seen, stack = [], [False] * n, [(root, 0)]
    seen[root] = True
    while stack:
        v, i = stack.pop()
        if i < len(succ[v]):
            stack.append((v, i + 1))
            w = succ[v][i]
            if not seen[w]:
                seen[w] = True
                stack.append((w, 0))
        else:
            order.append(v)
    rpo = order[::-1]
    num = {v: k for k, v in enumerate(rpo)}
    pred = [[] for _ in range(n)]
    for v in rpo:
        for w in succ[v]:
            pred[w].append(v)
    idom = [-1] * n
    idom[root] = root

    def meet(a, b):
        while a != b:
            while num[a] > num[b]:
                a = idom[a]
            while num[b] > num[a]:
                b = idom[b]
        return a

    changed = True
    while changed:
        changed = False
        for v in rpo[1:]:
            ps = [u for u in pred[v] if idom[u] != -1]
            new = ps[0]
            for u in ps[1:]:
                new = meet(u, new)
            if idom[v] != new:
                idom[v] = new
                changed = True
    return idom, rpo


def branch_counts(roots, adj, count_primes, brute=False):
    """For each possible special prime x (a vertex = 1 mod 4, or None), and each counting prime s,
    the number of vertices = 1 (mod s) reachable from the roots without passing through x (x excluded).
    Returns (vertices, {x: {s: count}})."""
    verts = set(roots) | set(adj) | {l for ls in adj.values() for l in ls}
    order = list(roots) + sorted(verts - set(roots))
    idx = {v: i + 1 for i, v in enumerate(order)}
    n = len(order) + 1
    succ = [[] for _ in range(n)]
    succ[0] = [idx[r] for r in roots]
    for q, ls in adj.items():
        succ[idx[q]] = [idx[l] for l in ls]
    xs = [None] + [v for v in order if v % 4 == 1]
    result = {}
    if brute:
        for x in xs:
            seen = {0}
            stack = [0]
            while stack:
                v = stack.pop()
                for w in succ[v]:
                    if w not in seen and order[w - 1] != x:
                        seen.add(w)
                        stack.append(w)
            got = [order[v - 1] for v in seen if v != 0]
            result[x] = {s: sum(1 for y in got if y % s == 1) for s in count_primes}
        return order, result
    idom, rpo = dominator_tree(n, succ, 0)
    if any(idom[v] == -1 for v in range(n)):
        raise ValueError("some vertex is not reachable from the roots")
    subs = {}
    for s in count_primes:
        t = [0] + [1 if v % s == 1 else 0 for v in order]
        sub = t[:]
        for v in reversed(rpo):
            if v != 0 and idom[v] != v:
                sub[idom[v]] += sub[v]
        subs[s] = (sum(t), sub)
    for x in xs:
        result[x] = {s: subs[s][0] - (0 if x is None else subs[s][1][idx[x]]) for s in count_primes}
    return order, result


def check_primes(nums, label):
    bad, methods = [], {}
    for v in nums:
        ok, how = prove_prime(v)
        methods[how] = methods.get(how, 0) + 1
        if not ok:
            bad.append(v)
    if bad:
        raise ValueError(f"{label}: not prime: {bad[:5]}")
    return methods


def verify_beta38(c):
    roots = set(c["roots"])
    assert roots <= {7, 11}, "roots must be 7 and/or 11 (proved to lie in S)"
    known = set(roots)
    for l, q in c["edges_child_parent"]:
        assert q in known, f"parent {q} of {l} not yet established"
        assert l % 4 == 3, f"{l} is not 3 mod 4"
        assert ((q ** 77 - 1) // (q - 1)) % l == 0, f"{l} does not divide sigma({q}^76)"
        known.add(l)
    methods = check_primes([l for l, _ in c["edges_child_parent"]], "beta38")
    w = c["witnesses_1_mod_7"]
    assert len(set(w)) == len(w) and all(x in known and x % 7 == 1 and x != 7 for x in w)
    assert len(w) >= 77
    return (f"beta=38 certificate OK: {len(c['edges_child_parent'])} forced primes (= 3 mod 4), "
            f"{len(w)} distinct primes = 1 (mod 7) forced into S > 76 allowed. Primality: {methods}")


def verify_family(c, brute=False):
    s = c["s"]
    adj = {int(q): [int(l) for l in ls] for q, ls in c["adjacency"]}
    verts = {s} | set(adj) | {l for ls in adj.values() for l in ls}
    methods = check_primes(sorted(verts), f"family {s}")
    for q, ls in adj.items():
        for l in ls:
            assert l != s and l_divides_phi_prime(l, q, s), f"edge {q}->{l} fails l | Phi_{s}(q)"
    order, res = branch_counts([s], adj, [s], brute=brute)
    branches = [x for x in res if x != s]      # Theorem F assumes s != p, so x = s is not a branch
    K = min(res[x][s] for x in branches)
    worst = min(branches, key=lambda x: res[x][s])
    assert K == c["claimed_K"], f"claimed K {c['claimed_K']} but computed {K}"
    return (f"family s={s} OK: {len(verts)} proven primes, {sum(len(v) for v in adj.values())} edges, "
            f"K_{s} = {K} (worst special prime {worst}). Primality: {methods}")


def lemma_p_prime(r):
    """Lemma P' for a prime r = 2b + 1 = 1 (mod 4): p = r is impossible if some odd prime t | r + 1 has
    t^(2b - v_t(r + 1)) > 2b^2 + 8b + 3 (then a + 1 >= that power, while a = |T| <= |S| <= 2b^2 + 8b + 2 by Yamada)."""
    b = (r - 1) // 2
    for t, e in factorize_small(r + 1).items():
        if t % 2 == 1 and 2 * b - e > 0 and t ** (2 * b - e) > 2 * b * b + 8 * b + 3:
            return True
    return False


def verify_pergamma(c, brute=False):
    g = c["g"]
    f = factorize_small(g)
    roots = sorted(f)
    assert sorted(c["roots"]) == roots
    needs = {s: (g - 1) // f[s] + 1 for s in roots}
    forbid = [roots[0]] if (len(f) == 1 and f[roots[0]] % 2 == 0) else []   # Lemma P
    if len(f) == 1 and f[roots[0]] == 1 and g % 4 == 1:
        # prime g: Lemma G' puts g in S or equal to p; Lemma P' (Yamada's bound) excludes p = g
        assert lemma_p_prime(g), f"Lemma P' does not exclude p = {g}"
        forbid = [g]
    adj = {int(q): [int(l) for l in ls] for q, ls in c["adjacency"]}
    patches = {int(x): v for x, v in c.get("branch_patches", {}).items()}
    padj_all = {x: {int(q): [int(l) for l in ls] for q, ls in v["adjacency"]} for x, v in patches.items()}
    verts = set(roots) | set(adj) | {l for ls in adj.values() for l in ls}
    for x, pa in padj_all.items():
        verts |= set(pa) | {l for ls in pa.values() for l in ls} | set(int(r) for r in patches[x]["extra_roots"])
    methods = check_primes(sorted(verts), f"g={g}")
    for a in [adj] + list(padj_all.values()):
        for q, ls in a.items():
            for l in ls:
                assert l not in roots and l_divides_sigma(l, q, g), f"edge {q}->{l} fails l | sigma(q^{g-1})"
    order, res = branch_counts(roots, adj, roots, brute=brute)
    worst = None
    for x, cnt in res.items():
        if x in forbid or x in patches:
            continue
        margins = [cnt[s] - needs[s] for s in roots if s != x]
        best = max(margins) if margins else -1
        assert best >= 0, f"branch p = {x} not closed"
        worst = best if worst is None else min(worst, best)
    # Branches closed separately (p = x fixed). Lemma E: every odd prime dividing x + 1 lies in S.
    for x, v in patches.items():
        assert x % 4 == 1, f"patched branch {x} is not 1 mod 4"
        extra = [int(r) for r in v["extra_roots"]]
        assert all(r % 2 == 1 and (x + 1) % r == 0 for r in extra), f"extra roots for p = {x} must be odd primes dividing p + 1"
        start = [s for s in roots if s != x] + extra
        merged = {}
        for a in (adj, padj_all[x]):
            for q, ls in a.items():
                merged.setdefault(q, set()).update(ls)
        seen = set(start); stack = list(start)
        while stack:
            q = stack.pop()
            for l in merged.get(q, ()):
                if l != x and l not in seen:
                    seen.add(l); stack.append(l)
        margins = [sum(1 for y in seen if y % s == 1) - needs[s] for s in roots if s != x]
        assert max(margins) >= 0, f"patched branch p = {x} not closed"
        worst = max(margins) if worst is None else min(worst, max(margins))
    extra_txt = f"; {len(patches)} branch(es) closed with Lemma E" if patches else ""
    return f"g={g} OK: {len(verts)} proven primes; every placement of p closed (smallest margin {worst}){extra_txt}. Primality: {methods}"


def main(argv):
    brute = "--brute" in argv
    files = [a for a in argv if not a.startswith("--")]
    if not files:
        print(__doc__)
        return 2
    for fn in files:
        with open(fn) as fh:
            c = json.load(fh)
        if "edges_child_parent" in c:
            print(verify_beta38(c))
        elif "claimed_K" in c:
            print(verify_family(c, brute))
        elif "g" in c:
            print(verify_pergamma(c, brute))
        else:
            print(f"{fn}: unknown certificate kind")
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
