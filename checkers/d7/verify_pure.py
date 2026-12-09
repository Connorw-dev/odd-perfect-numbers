#!/usr/bin/env python3
r"""
verify_pure.py -- checker for the pure-case certificate (every e_q + 1 a power of 7).

Inputs : family_7.json (base forced-prime graph, edges q -> l, l | Phi_7(q)),
         pure_7.json   {"J": {l: J_l}, "tower_edges": [[y, j, r], ...], "level1_edges": [[y, r], ...]}
Claims checked (report.md, Theorem P):
  (1) for every l with J_l >= 2:  E_l >= 7^(J_l - 1), where E_l is the minimum, over all placements x of the
      special prime (x a base vertex = 1 mod 4, or none), of the number of base vertices y reachable from 7
      without x that satisfy l | Phi_7(y) (with multiplicity).  For l = 7, E_7 is the number of base vertices
      = 1 mod 7 reachable without x.  In the pure case e_l = 7^(k_l) - 1 >= E_l, hence k_l >= J_l.
  (2) every tower edge (y, j, r): 2 <= j <= J_y, r prime, ord_r(y) = 7^j  (so r | Phi_{7^j}(y) | sigma(y^(e_y)) ).
  (3) every level-1 edge (y, r): r prime, r != 7, r | Phi_7(y).
  (4) U = min over placements x (any vertex of the extended graph = 1 mod 4, or none) of
          sum of J_y over the vertices y != 7 reachable from 7 in the extended graph without x
      and the conclusion  e_7 >= U  in the pure case;  U >= 16807 forces 7^(k_7) - 1 >= 16807, i.e. k_7 >= 6.
Primality: deterministic Miller-Rabin below 3.3e24; above that PARI isprime (a proof) through cypari2.
"""
import json, sys, time
from collections import deque, defaultdict

base_path = sys.argv[1] if len(sys.argv) > 1 else 'repo_v3/certificates/families/family_7.json'
pure_path = sys.argv[2] if len(sys.argv) > 2 else 'd7/pure_7.json'

MR_LIMIT = 3317044064679887385961981
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
_pari = None
n_pari = 0
def is_prime(n):
    global _pari, n_pari
    if n < 2: return False
    for p in SMALL:
        if n % p == 0: return n == p
    if n >= MR_LIMIT:
        if _pari is None:
            import cypari2
            _pari = cypari2.Pari(); _pari.allocatemem(1000 * 10 ** 6, silent=True)
        n_pari += 1
        return bool(_pari.isprime(n))
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in SMALL:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

t0 = time.time()
d = json.load(open(base_path))
adj0 = {int(q): [int(x) for x in ch] for q, ch in d['adjacency']}
V0 = set(adj0)
for ch in adj0.values(): V0.update(ch)
for q, ch in adj0.items():
    phi = (q ** 7 - 1) // (q - 1)
    for l in ch: assert l != 7 and phi % l == 0
for v in V0: assert is_prime(v) and (v == 7 or v % 7 == 1)
print('base graph ok:', len(V0), 'vertices', round(time.time() - t0, 1), 's')

c = json.load(open(pure_path))
J = {int(k): int(v) for k, v in c['J'].items()}
tower = [tuple(int(z) for z in e) for e in c['tower_edges']]
lvl1 = [tuple(int(z) for z in e) for e in c['level1_edges']]
assert all(l in V0 and j >= 2 for l, j in J.items())

def reach(adj, x):
    seen = {7}; dq = deque([7])
    while dq:
        q = dq.popleft()
        for ch in adj.get(q, ()):
            if ch != x and ch not in seen:
                seen.add(ch); dq.append(ch)
    return seen

# (1) base in-degrees of the primes carrying towers
Ls = sorted(l for l in J if l != 7)
weight = defaultdict(list); total = {l: 0 for l in Ls}
Vs = sorted(V0)
for l in Ls:
    for y in Vs:
        if y == l: continue
        r = y % l
        if r != 1 and pow(r, 7, l) == 1:
            phi = (y ** 7 - 1) // (y - 1); m = 0
            while phi % l == 0: phi //= l; m += 1
            weight[y].append((l, m)); total[l] += m
E = dict(total); K7 = len(V0) - 1
for x in [v for v in Vs if v % 4 == 1 and v != 7]:
    R = reach(adj0, x)
    K7 = min(K7, len(R) - 1)
    C = dict(total)
    for y in V0 - R:
        for l, m in weight.get(y, ()): C[l] -= m
    for l in Ls:
        if C[l] < E[l]: E[l] = C[l]
assert K7 >= 7 ** (J[7] - 1), (K7, J[7])
for l in Ls: assert E[l] >= 7 ** (J[l] - 1), (l, E[l], J[l])
print('(1) ok: E_7 =', K7, '; all', len(Ls), 'tower primes have E_l >= 7^(J_l-1)', round(time.time() - t0, 1), 's')

# (2), (3) edges
adj = {q: list(ch) for q, ch in adj0.items()}
V = set(V0)
for y, j, r in tower:
    assert y in J and 2 <= j <= J[y], (y, j)
    assert is_prime(r) and r != 7
    assert pow(y, 7 ** j, r) == 1 and pow(y, 7 ** (j - 1), r) != 1, (y, j, r)
    adj.setdefault(y, []).append(r); V.add(r)
print('(2) ok:', len(tower), 'tower edges', round(time.time() - t0, 1), 's')
for y, r in lvl1:
    assert is_prime(r) and r != 7 and ((y ** 7 - 1) // (y - 1)) % r == 0, (y, r)
    adj.setdefault(y, []).append(r); V.add(r)
for y, r in lvl1: assert y in V
print('(3) ok:', len(lvl1), 'level-1 edges; extended graph has', len(V), 'vertices;', n_pari, 'primality proofs by PARI', round(time.time() - t0, 1), 's')
full = reach(adj, None)
print('reachable from 7:', len(full))

# (4) robust sum of J over all placements
def U_of(R): return sum(J.get(y, 1) for y in R if y != 7)
Umin = (U_of(full), None); Umin12 = Umin
cands = sorted(x for x in full if x % 4 == 1 and x != 7)
for i, x in enumerate(cands):
    u = U_of(reach(adj, x))
    if u < Umin[0]: Umin = (u, x)
    if x % 12 == 1 and u < Umin12[0]: Umin12 = (u, x)
print('(4) placements:', len(cands) + 1, ' U (p outside graph) =', U_of(full), ' min U =', Umin, ' min U with p = 1 mod 12:', Umin12, round(time.time() - t0, 1), 's')
print('RESULT: pure case  e_7 >= %d ;  k_7 >= 6 is %s' % (Umin[0], 'PROVED' if Umin[0] >= 16807 else 'not reached'))
