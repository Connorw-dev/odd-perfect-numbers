#!/usr/bin/env python3
"""smallest357.py LO HI: certificates that q0 is not the smallest prime factor of an odd perfect number whose
non-special exponents e all have 3, 5 or 7 dividing e+1 (FNO 2012, P = {3,5,7}). Results go to a JSON-lines file,
one record per q0, so an interrupted run loses nothing."""
import sys, json, time, os, gmpy2, flint
from math import gcd
from cypari2 import Pari
pari = Pari()
try:
    pari.allocatemem(1 << 30, silent=True)
except Exception:
    pass

def sieve(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

def pari_factor_timed(n, secs):
    try:
        f = pari('alarm(%d, factor(%d))' % (secs, n))
        return {int(p) for p in f[0]}
    except KeyboardInterrupt:
        return None

CACHE = {}
def pfactors(n, bits, pari_dig, secs):
    ent = CACHE.get(n)
    if ent is not None and ent[1] >= bits: return ent[0]
    if gmpy2.is_prime(n, 30):
        CACHE[n] = ([n], 10**9); return [n]
    ps = set(); full = False
    if len(str(n)) <= pari_dig:
        r = pari_factor_timed(n, secs)
        if r is not None: ps = r; full = True
    if not full and len(str(n)) <= 2500:
        for p, e in flint.fmpz(n).factor_smooth(bits):
            p = int(p)
            if gmpy2.is_prime(p, 30): ps.add(p)
            elif len(str(p)) <= pari_dig:
                r = pari_factor_timed(p, secs)
                if r is not None: ps |= r
    ps = sorted(ps)
    CACHE[n] = (ps, 10**9 if full else bits)
    return ps

def sig(l, o):
    return (l + 1) // 2 if o == 's' else (l ** o - 1) // (l - 1)

def refute(q0, small, prim, bits, budget, pari_dig, secs, deadline, maxdepth=40, maxdig=3000):
    memo = {}; stack = set(); count = [0]; wit = {}
    def imp(l, depth):
        if l in memo: return memo[l]
        if l in stack or depth > maxdepth: return False
        count[0] += 1
        if count[0] > budget or time.time() > deadline: raise RuntimeError('budget')
        stack.add(l); ok = True; w = []
        for o in [3, 5, 7] + (['s'] if (l % 4 == 1 and l != q0) else []):
            s = sig(l, o)
            g = gcd(s, prim)
            if g != 1:
                w.append([o, 'small', next(p for p in small if g % p == 0)]); continue
            if len(str(s)) > maxdig: ok = False; break
            hit = None
            for c in pfactors(s, bits, pari_dig, secs):
                if imp(c, depth + 1): hit = c; break
            if hit is None: ok = False; break
            w.append([o, 'child', hit])
        stack.discard(l); memo[l] = ok
        if ok: wit[l] = w
        return ok
    try:
        res = imp(q0, 0)
    except RuntimeError:
        res = None
    return res, count[0], wit

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2]); outp = sys.argv[3]
    done = set()
    if os.path.exists(outp):
        done = {json.loads(x)['q0'] for x in open(outp) if x.strip()}
    out = open(outp, 'a'); t0 = time.time()
    PR = sieve(max(hi, 1000))
    for q0 in [p for p in PR if lo <= p <= hi and p not in done]:
        small = [p for p in PR if 3 <= p < q0]
        prim = 1
        for p in small: prim *= p
        res = None
        for bits, budget, pd, secs, tmax in [(30, 20000, 60, 20, 120), (45, 60000, 70, 60, 300)]:
            res, n, wit = refute(q0, small, prim, bits, budget, pd, secs, time.time() + tmax)
            if res: break
        rec = {'q0': q0, 'ok': bool(res), 'nodes': n,
               'cert': {str(l): ws for l, ws in wit.items()} if res else None}
        out.write(json.dumps(rec) + '\n'); out.flush()
    print('pass done in %.0f s' % (time.time() - t0), flush=True)
