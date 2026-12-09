
"""Deep-kill lemma for prime r = 2*beta + 1 (equal exponents 2*beta, special prime p).

If p = x, every prime w of N with w != r and w not = 1 (mod r) has w^(2beta) || sigma(x^a) (no Phi_r value
has such a factor). By LTE, v_w(a+1) = 2beta - e_w with e_w = v_w(x^(w-1) - 1) (e_w := 0 if w | x - 1).
tau(a+1) >= 2 * prod_w (v_w(a+1) + 1) and tau(a+1) - 1 <= |S| <= 2beta^2 + 8beta + 2 (Bang-Zsigmondy, Yamada),
so at most one such w has e_w <= beta - 1. If no prime w < B0 (w != r, w != 1 mod r, w != x) has
x^(w-1) = 1 (mod w^beta), the abundancy of those primes is at most 3/2 * tail(B0, Yamada), and
3/2 * tail * x/(x-1) * r/(r-1) * B_T(r) < 2 contradicts sigma(N) = 2N. Hence p != x.
"""
from fractions import Fraction
import cypari2
pari = cypari2.Pari()

def yamada(beta): return 2 * beta * beta + 8 * beta + 2

def primes_in(lo, hi): return [int(q) for q in pari.primes([lo, hi])]

def first_primes_1mod(m, count):
    out = []; k = 1
    while len(out) < count:
        q = m * k + 1
        if pari.isprime(q): out.append(q)
        k += 1
    return out

def BT(r):
    """prod over the 2*beta smallest primes = 1 mod r of t/(t-1) (an upper bound for the T-primes)."""
    beta = (r - 1) // 2
    num = den = 1
    for t in first_primes_1mod(2 * r, 2 * beta): num *= t; den *= t - 1
    return Fraction(num, den)

def tail(B0, count):
    """prod over the `count` smallest primes >= B0 of q/(q-1)."""
    num = den = 1; got = 0; lo = B0
    while got < count:
        for q in primes_in(lo, lo + 10**6):
            num *= q; den *= q - 1; got += 1
            if got == count: break
        lo += 10**6 + 1
    return Fraction(num, den)

def pmin(r):
    """smallest prime = 1 mod 4r (p = 1 mod 4 and p = 1 mod r)."""
    return first_primes_1mod(4 * r, 1)[0]

def bound(r, B0, xmin=None):
    beta = (r - 1) // 2
    xmin = xmin or pmin(r)
    lhs = Fraction(3, 2) * tail(B0, yamada(beta)) * Fraction(xmin, xmin - 1) * Fraction(r, r - 1) * BT(r)
    return lhs < 2, float(lhs)

_W = {}
def wlist(r, B0):
    if (r, B0) not in _W:
        _W[(r, B0)] = [w for w in primes_in(3, B0 - 1) if w != r and w % r != 1]
    return _W[(r, B0)]

def deep_witness(x, r, B0):
    """None if x passes (no deep prime below B0); else the first w with x^(w-1) = 1 mod w^beta."""
    beta = (r - 1) // 2
    for w in wlist(r, B0):
        if w != x and pow(x, w - 1, w ** beta) == 1: return w
    return None
