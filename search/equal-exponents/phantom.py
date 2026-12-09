
"""Phantom counting for forced-prime certificates (prime r = 2*beta + 1).

Every forced vertex q (q in S, q != p) has Phi_r(q) | 2N. Remove from Phi_r(q) the prime r and every known vertex
prime; if the cofactor C_q is > 1 it has a prime factor that is = 1 (mod r) (every prime factor of Phi_r(q) other
than r is), lies in T or is p, and is not a known vertex. If the cofactors of different vertices are pairwise
coprime, these "phantom" primes are distinct. At most one of them is p. So
    |T| >= #(known vertices = 1 mod r) + #(pairwise-coprime cofactors > 1) - 1.
"""
from math import gcd

def phi_r(r, q):
    return (q ** r - 1) // (q - 1)

def phantoms(r, reach, verbose=False):
    known = sorted(reach)
    P = 1; acc = []
    for q in known:
        F = phi_r(r, q)
        while F % r == 0: F //= r
        for v in known:
            if v != q:
                while F % v == 0: F //= v
        if F > 1 and gcd(P % F, F) == 1:
            acc.append(q); P *= F
    return acc

def count(r, reach):
    kT = sum(1 for v in reach if v % r == 1)
    ph = phantoms(r, reach)
    return kT, len(ph), kT + len(ph) - 1
