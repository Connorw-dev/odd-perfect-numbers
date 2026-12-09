#!/usr/bin/env python3
r"""
verify_exponents.py  --  forced exponent profile for the family "7 | e_q + 1 for every q in S".

Input : family_7.json (the lead's forced-prime certificate: edges q -> l with l prime, l != 7, l | Phi_7(q)).
Output: for every placement of the special prime p (p = x for a vertex x = 1 mod 4, or p not a vertex) the set
        R_x of vertices reachable from 7 without passing through x (plain BFS, no dominator tree), and then
          C_l(x) = sum over y in R_x \ {x}, y != l, of v_l(Phi_7(y))        (exact, big-integer arithmetic)
        for every prime l = 1 mod 7 below LIM.  E_l = min over placements of C_l(x).
Logic (see report.md, Theorem A): in scenario p = x every y in R_x \ {x} lies in S, Phi_7(y) | sigma(y^{e_y}) | 2N,
        so v_l(N) = v_l(sigma(N)) >= C_l(x) for every odd prime l.
Only the Python standard library is used.  Deterministic Miller-Rabin (bases 2..41) is a proof below 3.3e24.
"""
import json, sys, math, time
from collections import deque, defaultdict

LIM = 10000          # primes l = 1 mod 7 below LIM get an exact supplier count
path = sys.argv[1] if len(sys.argv) > 1 else 'repo_v3/certificates/families/family_7.json'
out  = sys.argv[2] if len(sys.argv) > 2 else 'd7/verify_exponents_out.json'

def is_prime(n):
    if n < 2: return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in small:
        if n % p == 0: return n == p
    assert n < 3317044064679887385961981, "outside the proven range of the MR base set"
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

t0 = time.time()
d = json.load(open(path))
assert d['s'] == 7 and d['root'] == 7
adj = {int(q): [int(x) for x in ch] for q, ch in d['adjacency']}
V = set(adj)
for ch in adj.values(): V.update(ch)
V = sorted(V)
# 1. certificate checks
for q, ch in adj.items():
    phi = (q ** 7 - 1) // (q - 1)
    for l in ch:
        assert l != 7 and phi % l == 0, (q, l)
for v in V:
    assert is_prime(v), v
    assert v == 7 or v % 7 == 1
print('vertices', len(V), 'edges', sum(len(c) for c in adj.values()), 'all prime, all edges valid', round(time.time() - t0, 1), 's')

# 2. suppliers of every prime l = 1 mod 7, l < LIM (l need not be a vertex)
Ls = [l for l in range(8, LIM, 7) if is_prime(l)]
weight = defaultdict(list)            # y -> [(l, v_l(Phi_7(y)))]
total = {l: 0 for l in Ls}
for l in Ls:
    for y in V:
        if y == l: continue
        r = y % l
        if r != 1 and pow(r, 7, l) == 1:
            phi = (y ** 7 - 1) // (y - 1)
            m = 0
            while phi % l == 0: phi //= l; m += 1
            weight[y].append((l, m)); total[l] += m
print('supplier weights done', round(time.time() - t0, 1), 's')

# 3. all placements by plain BFS
def reach_without(x):
    seen = {7}; dq = deque([7])
    while dq:
        q = dq.popleft()
        for c in adj.get(q, ()):
            if c != x and c not in seen:
                seen.add(c); dq.append(c)
    return seen

log10 = {v: math.log10(v) for v in V}
def r14(c):                 # least e >= max(c, 6) with e = 6 mod 14
    c = max(c, 6)
    return c + ((6 - c) % 14)
def r4(c):                  # least a >= max(c, 1) with a = 1 mod 4
    c = max(c, 1)
    return c + ((1 - c) % 4)

Vset = set(V)
full = reach_without(None)
assert full == Vset
placements = [None] + [x for x in V if x % 4 == 1 and x != 7]
best = {}        # per class (4 or 12): dict of minima
for cls in (4, 12):
    best[cls] = {'K': (10**9, None), 'E': {l: (10**9, None) for l in Ls}, 'Omega': (10**18, None), 'log10N': (1e300, None)}
nplace = {4: 0, 12: 0}
for x in placements:
    R = full if x is None else reach_without(x)
    lost = Vset - R                       # includes x itself when x is a vertex
    C = dict(total)
    for y in lost:
        for l, m in weight.get(y, ()): C[l] -= m
    K = len(R) - 1                        # primes = 1 mod 7 in S (R excludes x; minus the vertex 7)
    e7 = r14(K)
    Om = e7; lg = e7 * log10[7]
    for l in R:
        if l == 7: continue
        e = r14(C[l]) if l in C else 6
        Om += e; lg += e * log10[l]
    if x is not None:
        a = r4(C[x]) if x in C else 1
        Om += a; lg += a * log10[x]
    else:
        Om += 1                           # p^a with a >= 1; its size is not counted in log10 N
    classes = (4, 12) if (x is None or x % 12 == 1) else (4,)
    for cls in classes:
        nplace[cls] += 1
        b = best[cls]
        if K < b['K'][0]: b['K'] = (K, x)
        if Om < b['Omega'][0]: b['Omega'] = (Om, x)
        if lg < b['log10N'][0]: b['log10N'] = (lg, x)
        for l in Ls:
            if C[l] < b['E'][l][0]: b['E'][l] = (C[l], x)
print('placements', nplace, round(time.time() - t0, 1), 's')
res = {}
for cls in (4, 12):
    b = best[cls]
    res[str(cls)] = {'placements': nplace[cls], 'K': b['K'], 'Omega_min': b['Omega'], 'log10N_min': b['log10N'],
                     'E': {str(l): b['E'][l] for l in Ls}, 'total_no_p_in_V': {str(l): total[l] for l in Ls}}
    print('class p = 1 mod', cls, ': K =', b['K'], ' Omega(N) >=', b['Omega'], ' log10 N >=', b['log10N'])
    print('   l : C_l(p outside V), E_l = min over placements (worst x)')
    for l in Ls[:30]:
        print('  ', l, total[l], b['E'][l])
    for thr in (1, 6, 20, 48, 342, 2400):
        first_fail = next((l for l in Ls if b['E'][l][0] < thr), None)
        print('   every prime l = 1 mod 7 below', first_fail, 'has E_l >=', thr, '; number of l <', LIM, 'with E_l >=', thr, ':', sum(1 for l in Ls if b['E'][l][0] >= thr))
json.dump(res, open(out, 'w'))
print('written', out, round(time.time() - t0, 1), 's')
