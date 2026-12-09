#!/usr/bin/env python3
"""verify_smallest_prime_P.py CERT.json [--range A B]: check 'smallest prime' refutation certificates for odd
perfect numbers whose non-special exponents e all have some p in P dividing e+1 (Fletcher-Nielsen-Ochem 2012).
For every root q0 and every node l: l prime and >= q0; witnesses cover every p in P plus 's' when l = 1 mod 4 and
l != q0; 'small' w: w prime, 3 <= w < q0, w | s; 'child' c: c prime, c >= q0, c | s, c a node; the child relation is
acyclic; q0 is a node.  s = Phi_p(l) = (l^p - 1)/(l - 1) for prime p, or (l + 1)/2 for 's'.  Shares no code with
the search."""
import json, sys
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
def mr(n, a):
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    x = pow(a, d, n)
    if x in (1, n - 1): return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1: return True
    return False
def is_prp(n):
    if n < 2: return False
    for p in SMALL:
        if n % p == 0: return n == p
    if not all(mr(n, a) for a in SMALL): return False
    try:
        import gmpy2
        return bool(gmpy2.is_bpsw_prp(n))
    except ImportError:
        return True
def check_root(q0, nodes, P):
    errs = []
    nodes = {int(k): v for k, v in nodes.items()}
    if q0 not in nodes: errs.append('root missing')
    for l, wits in nodes.items():
        if l < q0 or not is_prp(l): errs.append('node %d not a prime >= q0' % l); continue
        need = set(P) | ({'s'} if (l % 4 == 1 and l != q0) else set()); got = set()
        for w in wits:
            o = w[0] if w[0] == 's' else int(w[0]); got.add(o)
            s = (l + 1) // 2 if o == 's' else (l ** o - 1) // (l - 1)
            x = int(w[2])
            if w[1] == 'small':
                if not (3 <= x < q0 and is_prp(x) and s % x == 0): errs.append('bad small %d at %d' % (x, l))
            elif w[1] == 'child':
                if not (x >= q0 and x in nodes and is_prp(x) and s % x == 0): errs.append('bad child %d at %d' % (x, l))
            else: errs.append('bad witness at %d' % l)
        if got != need: errs.append('options at %d: %s vs %s' % (l, got, need))
    col = {}
    for st in nodes:
        if st in col: continue
        stack = [(st, 0)]; col[st] = 1
        while stack:
            v, i = stack.pop()
            kids = [int(w[2]) for w in nodes[v] if w[1] == 'child']
            if i < len(kids):
                stack.append((v, i + 1)); c = kids[i]
                if col.get(c) == 1: errs.append('cycle %d -> %d' % (v, c))
                elif c not in col: col[c] = 1; stack.append((c, 0))
            else: col[v] = 2
    return errs
def main():
    cert = json.load(open(sys.argv[1])); P = [int(p) for p in cert['P']]
    roots = sorted(int(k) for k in cert['roots']); bad = 0
    for q0 in roots:
        e = check_root(q0, cert['roots'][str(q0)], P)
        if e: bad += 1; print('FAIL', q0, e[:3])
    print('P =', P, '| roots checked:', len(roots), '| failures:', bad)
    if '--range' in sys.argv:
        i = sys.argv.index('--range'); a, b = int(sys.argv[i + 1]), int(sys.argv[i + 2])
        s = bytearray([1]) * (b + 1); s[0:2] = b'\x00\x00'
        for p in range(2, int(b ** 0.5) + 1):
            if s[p]: s[p*p::p] = bytearray(len(s[p*p::p]))
        rs = set(roots); miss = [p for p in range(max(a, 3), b + 1) if s[p] and p not in rs]
        print('primes in [%d, %d] without a certificate: %d %s' % (a, b, len(miss), miss))
    sys.exit(1 if bad else 0)
if __name__ == '__main__':
    main()
