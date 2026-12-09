
import math, time, gmpy2, flint
from cypari2 import Pari
pari = Pari()
try:
    pari.allocatemem(1 << 30, silent=True)
except Exception:
    pass

FC = {}
def pari_factor_timed(n, secs=20):
    try:
        f = pari('alarm(%d, factor(%d))' % (secs, n))
        return {int(p): int(e) for p, e in zip(f[0], f[1])}
    except KeyboardInterrupt:
        return None

def factor_partial(n, bits=40, pari_dig=60, secs=20):
    """dict prime->exponent of the prime factors found; may be incomplete"""
    if n in FC: return FC[n]
    if n == 1: return {}
    if gmpy2.is_prime(n, 30):
        FC[n] = {n: 1}; return FC[n]
    out = {}
    if len(str(n)) <= pari_dig:
        r = pari_factor_timed(n, secs)
        if r is not None:
            FC[n] = r; return r
    for p, e in flint.fmpz(n).factor_smooth(bits):
        p = int(p); e = int(e)
        if gmpy2.is_prime(p, 30):
            out[p] = out.get(p, 0) + e
        elif len(str(p)) <= pari_dig:
            r = pari_factor_timed(p, secs)
            if r is not None:
                for q, k in r.items(): out[q] = out.get(q, 0) + k * e
    FC[n] = out
    return out

def Phi(q, p):
    return (q**p - 1) // (q - 1)

def logh(q, e):
    # log of sigma(q^e)/q^e
    return math.log1p(-float(q) ** (-(e + 1))) - math.log1p(-1.0 / q) if q < 10**300 else 0.0

def emin_ns(c, P):
    best = None
    for p in P:
        e = p - 1
        if e < c:
            e = p - 1 + 2 * p * (-(-(c - (p - 1)) // (2 * p)))
        best = e if best is None else min(best, e)
    return best

def emin_sp(c):
    e = 1
    if e < c:
        e = 1 + 4 * (-(-(c - 1) // 4))
    return e

def emin(q, cnt, br, special, P):
    c = cnt.get(q, 1)
    b = br.get(q)
    if b == 's':
        return emin_sp(c)
    if b is not None:
        return emin_ns(c, [b])
    e = emin_ns(c, P)
    if q % 4 == 1 and special is None:
        e = min(e, emin_sp(c))
    return e

LOG2 = math.log(2.0)

def logH(cnt, br, special, P):
    return sum(logh(q, emin(q, cnt, br, special, P)) for q in cnt)

class Search:
    def __init__(self, P, q0=3, budget=10**6, maxdepth=200, bits=40, forbid_below=None):
        self.P = tuple(P); self.q0 = q0; self.budget = budget; self.maxdepth = maxdepth
        self.bits = bits; self.nodes = 0; self.maxd = 0; self.leaves = 0
        self.forbid = forbid_below  # primes < forbid are excluded (smallest prime q0)
    def options(self, q, special):
        opts = [p for p in self.P]
        if q % 4 == 1 and special is None and q != self.q0:
            opts.append('s')
        return opts
    def run(self):
        cnt = {self.q0: 1}
        self.t0 = time.time()
        try:
            return self.rec(cnt, {}, None, 0)
        except RuntimeError:
            return None
    def rec(self, cnt, br, special, depth):
        self.nodes += 1
        if self.nodes > self.budget: raise RuntimeError('budget')
        self.maxd = max(self.maxd, depth)
        if logH(cnt, br, special, self.P) > LOG2 + 1e-12:
            self.leaves += 1
            return True
        if depth >= self.maxdepth:
            return False
        un = sorted(q for q in cnt if q not in br)
        if not un:
            return False
        q = un[0]
        for o in self.options(q, special):
            F = (q + 1) // 2 if o == 's' else Phi(q, o)
            fac = factor_partial(F, self.bits)
            bad = False
            if self.forbid is not None:
                for r in fac:
                    if r < self.forbid: bad = True
            if bad:
                continue  # this option is impossible (smaller prime)
            cnt2 = dict(cnt)
            for r, k in fac.items():
                cnt2[r] = cnt2.get(r, 0) + k
            br2 = dict(br); br2[q] = o
            sp2 = q if o == 's' else special
            if not self.rec(cnt2, br2, sp2, depth + 1):
                return False
        return True
