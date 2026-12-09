#!/usr/bin/env python3
"""Check an abundance case-tree certificate for restricted odd perfect numbers.

Setting: N odd perfect, N = pi^alpha * prod q^e (Euler: pi = alpha = 1 mod 4, other
exponents even), and for every non-special prime q some p in P divides e+1
("R-OPN with exponent set P", Fletcher-Nielsen-Ochem 2012).  Facts used:
  * non-special q with p | e+1:  Phi_p(q) | sigma(q^e), and e = p-1 (mod 2p), e >= p-1;
  * the special prime pi:        (pi+1)/2 | N, alpha = 1 (mod 4);
  * the chosen factors F of distinct primes multiply into a divisor of N, so
    v_r(N) >= sum of v_r(F) over the branches taken (the 'count' of r);
  * h(M) = sigma(M)/M is multiplicative and increases along divisors, and h(N) = 2.
A leaf is closed when the exact lower bound prod_r h(r^{e_min(r)}) over the known
primes r exceeds 2 (or, in smallest-prime mode, when a factor has a prime < q0).

Certificate (JSON):
 {"P": [3,5,7], "q0": 3, "smallest": false, "tree": NODE}
 NODE = {"leaf": 1}
      | {"q": q, "opts": [{"o": 3|5|7|"s", "fac": [[r, k], ...], "child": NODE}
                          | {"o": ..., "small": w}, ...]}
Root state: q0 | N (count 1).  At each branch the checker requires that q is a known
prime not yet branched, that the options are exactly P plus "s" (when q = 1 mod 4, no
special prime has been chosen and, in smallest mode, q != q0), that each listed r is a
probable prime with r^k | F, and it rebuilds the state itself.

Usage: verify_abundance_tree.py CERT.json
"""
import json, sys
from fractions import Fraction

sys.setrecursionlimit(100000)
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)


def mr(n, a):
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    x = pow(a, d, n)
    if x in (1, n - 1):
        return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1:
            return True
    return False


PRP = {}


def is_prp(n):
    if n in PRP:
        return PRP[n]
    ok = n >= 2
    if ok:
        for p in SMALL:
            if n % p == 0:
                ok = (n == p)
                PRP[n] = ok
                return ok
        ok = all(mr(n, a) for a in SMALL)
        if ok:
            try:
                import gmpy2
                ok = bool(gmpy2.is_bpsw_prp(n))
            except ImportError:
                pass
    PRP[n] = ok
    return ok


def phi(q, p):
    return (q ** p - 1) // (q - 1)


def emin(q, c, b, special, P):
    """least exponent of q in N consistent with count c and branch b"""
    def ns(p):  # e = p-1 (mod 2p), e >= max(c, p-1)
        e = p - 1
        while e < c:
            e += 2 * p
        return e

    def sp():  # e = 1 (mod 4), e >= c
        e = 1
        while e < c:
            e += 4
        return e
    if b == 's':
        return sp()
    if b is not None:
        return ns(b)
    e = min(ns(p) for p in P)
    if q % 4 == 1 and special is None:
        e = min(e, sp())
    return e


def h(q, e):
    return Fraction(q ** (e + 1) - 1, q ** e * (q - 1))


class Checker:
    def __init__(self, cert):
        self.P = [int(p) for p in cert['P']]
        self.q0 = int(cert['q0'])
        self.smallest = bool(cert.get('smallest', False))
        self.nodes = 0; self.leaves = 0; self.errs = []

    def abundant(self, cnt, br, special):
        H = Fraction(1)
        for q, c in cnt.items():
            H *= h(q, emin(q, c, br.get(q), special, self.P))
        return H > 2

    def check(self, node, cnt, br, special, path):
        self.nodes += 1
        if 'leaf' in node:
            self.leaves += 1
            if not self.abundant(cnt, br, special):
                self.errs.append('leaf not abundant at %s' % path[-6:])
            return
        q = int(node['q'])
        if q not in cnt or q in br or not is_prp(q):
            self.errs.append('bad branch prime %d at %s' % (q, path[-6:]))
            return
        need = set(self.P)
        if q % 4 == 1 and special is None and not (self.smallest and q == self.q0):
            need.add('s')
        got = set()
        for opt in node['opts']:
            o = opt['o'] if opt['o'] == 's' else int(opt['o'])
            got.add(o)
            F = (q + 1) // 2 if o == 's' else phi(q, o)
            if 'small' in opt:
                w = int(opt['small'])
                if not (self.smallest and 3 <= w < self.q0 and is_prp(w) and F % w == 0):
                    self.errs.append('bad small kill %d at %d/%s' % (w, q, o))
                continue
            cnt2 = dict(cnt)
            for r, k in opt['fac']:
                r, k = int(r), int(k)
                if not (is_prp(r) and k >= 1 and F % (r ** k) == 0):
                    self.errs.append('bad factor %d^%d of option %s of %d' % (r, k, o, q))
                    return
                if self.smallest and r < self.q0:
                    self.errs.append('factor %d below q0 not marked small' % r)
                cnt2[r] = cnt2.get(r, 0) + k
            br2 = dict(br); br2[q] = o
            self.check(opt['child'], cnt2, br2, q if o == 's' else special, path + [(q, o)])
        if got != need:
            self.errs.append('options %s of %d, need %s' % (got, q, need))


def main():
    cert = json.load(open(sys.argv[1]))
    ch = Checker(cert)
    ch.check(cert['tree'], {ch.q0: 1}, {}, None, [])
    print('P =', ch.P, 'q0 =', ch.q0, 'smallest-prime mode' if ch.smallest else '',
          '| nodes', ch.nodes, 'leaves', ch.leaves, '| errors', len(ch.errs))
    for e in ch.errs[:10]:
        print('  ', e)
    sys.exit(1 if ch.errs else 0)


if __name__ == '__main__':
    main()
