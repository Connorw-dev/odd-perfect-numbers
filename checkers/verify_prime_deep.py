#!/usr/bin/env python3
"""Independent checker for prime-r "deep-kill" certificates (plain Python, no PARI, no flint).

Claim checked: no odd perfect number N = p^a * prod_{q in S} q^(2beta) with r = 2beta + 1 prime.

A certificate gives r, an adjacency list q -> [l, ...] meaning "l is a prime dividing Phi_r(q)", a bound B0, and
either mode "root" (roots = [r], r in S by Lemma G') or mode "split" (a case split on u0, the least prime of N that
is not r and not = 1 mod r; each branch has roots [r, u0]).

The argument this file checks:
 (1) Every child l of q satisfies q^r = 1 (mod l), q != 1 (mod l), l != r, l = 1 (mod r), so l | Phi_r(q);
     l and q are prime (Miller-Rabin with fixed bases below 3.3e24; above that, a Lucas-Pratt certificate
     carried in the certificate file). Phi_r(q) = sigma(q^(2beta)) divides sigma(N) = 2N, so each vertex
     reachable from roots in S is p or in S.
 (2) Deep kill (Corollary D'): for every reachable vertex x = 1 (mod 4) other than a root, no prime w < B0 with
     w != r, w != 1 (mod r), w != x has x^(w-1) = 1 (mod w^beta); and
     3/2 * Pi(B0, Y) * pmin/(pmin - 1) * r/(r - 1) * B_T(r) < 2, with Y = 2beta^2 + 8beta + 2 (Yamada),
     pmin the least prime = 1 (mod 4r), B_T(r) the product of t/(t-1) over the 2beta least primes = 1 (mod r),
     Pi(B0, Y) the product of q/(q-1) over the Y least primes >= B0. Then p is no reachable vertex, so all of
     them lie in S. (Roots are not p: p = 1 mod r while r and every u0 are not.)
 (3) The reachable vertices = 1 (mod r) number at least 2beta + 1. They lie in T = {q in S : q = 1 mod r},
     but |T| <= 2beta (each contributes one factor r to sigma(N), and v_r(N) = 2beta). Contradiction.
 (3') Optional ("phantoms": true): for each reachable vertex q, remove from Phi_r(q) the prime r and every
     reachable vertex; a cofactor > 1 has a prime factor = 1 (mod r) that lies in T or is p and is not a
     reachable vertex. Cofactors accepted greedily only when coprime to all accepted before give distinct such
     primes, at most one of them p. So |T| >= (reachable vertices = 1 mod r) + (accepted cofactors) - 1.
 (4) Split mode only: the branches cover every odd prime u0 != r, u0 != 1 (mod r) with
     Pi(u0, Y) > R = 2 / (pmin/(pmin - 1) * r/(r - 1) * B_T(r)); for larger u0 the primes of N outside
     {r} and 1 mod r (at most Y of them, all >= u0) cannot supply the abundancy sigma(N)/N = 2 needs.
     Pi(u, Y) decreases in u, so the scan stops at the first u with Pi(u, Y) <= R.
 (5) Goodset mode: see the comment in check(); replaces the split by a classification of all primes below X.
 (6) Optional hub budget (goodset mode): see the comment in check().
 (7) Z-closure mode ("zset"): see the comment in check(); for primes r whose own graph dies out. The excluded
     primes come from a backward closure of a certified hub and from whole residue classes mod its members.

Usage: python3 verify_prime_deep.py CERT.json [CERT2.json ...]
Exit status 0 only if every certificate passes. Validation does not use `assert`, so `python3 -O` checks the same.

Changes in v3 (2026-12-07, after the Z-closure referee report): Pratt factors must have q >= 2 and e >= 1;
`assert` replaced by explicit checks; the mod w^2 prefilter of the deep kill is used only for beta >= 2; the printed
"(<2)" now reflects the actual comparison.
"""
import json
import sys
from bisect import bisect_left
from fractions import Fraction
from math import gcd

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
MR_LIMIT = 3317044064679887385961981  # bases above are deterministic below this (Sorenson-Webster)


class CertError(Exception):
    """A certificate fails a check; raised instead of AssertionError so that `python3 -O` cannot skip it."""


def require(cond, msg):
    if not cond:
        raise CertError(msg)


PRATT = {}  # n -> (witness a, [(q, e), ...] with prod q^e = n - 1), filled from a certificate's "pratt" field


def pratt_ok(n, depth=0):
    """Lucas-Pratt primality proof for n from PRATT: a^(n-1) = 1 and a^((n-1)/q) != 1 (mod n) for every prime
    q | n - 1, with the factorization of n - 1 complete and each q proved prime in turn."""
    if n not in PRATT or depth > 40:
        return False
    a, fac = PRATT[n]
    if not fac or any(q < 2 or e < 1 for q, e in fac):
        return False  # a negative or zero exponent would let a non-factorization multiply out to n - 1
    m = 1
    for q, e in fac:
        m *= q ** e
    if m != n - 1 or pow(a, n - 1, n) != 1:
        return False
    for q, e in fac:
        if pow(a, (n - 1) // q, n) == 1:
            return False
        if q >= MR_LIMIT:
            if not pratt_ok(q, depth + 1):
                return False
        elif is_prime(q) is not True:
            return False
    return True


def is_prime(n):
    """Deterministic Miller-Rabin below MR_LIMIT; above it, a Lucas-Pratt certificate from the certificate
    file if there is one; otherwise None (unknown)."""
    if n < 2:
        return False
    for b in MR_BASES:
        if n % b == 0:
            return n == b
    if n >= MR_LIMIT:
        return True if pratt_ok(n) else None
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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


def sieve(n):
    bs = bytearray([1]) * (n + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if bs[i]:
            bs[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if bs[i]]


def first_primes_1mod(m, count):
    out, k = [], 1
    while len(out) < count:
        q = m * k + 1
        if is_prime(q):
            out.append(q)
        k += 1
    return out


def tail_product(primes, start, count):
    """prod of q/(q-1) over the `count` least primes >= start (primes: a sorted list long enough)."""
    i = bisect_left(primes, start)
    seg = primes[i:i + count]
    require(len(seg) == count, "extend the sieve")
    num = den = 1
    for q in seg:
        num *= q
        den *= q - 1
    return Fraction(num, den)


def check(path):
    c = json.load(open(path))
    r, beta, B0 = c["r"], c["beta"], c["B0"]
    mode = c.get("mode", "root")
    use_phantoms = bool(c.get("phantoms", False))
    PRATT.clear()
    for k, v in c.get("pratt", {}).items():
        PRATT[int(k)] = (int(v["a"]), [(int(q), int(e)) for q, e in v["f"]])
    require(r == 2 * beta + 1 and is_prime(r), "r must be the prime 2*beta + 1")
    adj = {int(k): [int(x) for x in v] for k, v in c["adj"].items()}
    Y = 2 * beta * beta + 8 * beta + 2

    # (1) edges
    unproved = set()
    for q, ls in adj.items():
        pq = is_prime(q)
        require(pq is not False, f"vertex {q} is not prime")
        if pq is None:
            unproved.add(q)
        for l in ls:
            require(l != r and l % r == 1, f"child {l} of {q} is not 1 mod r")
            require(pow(q, r, l) == 1 and q % l != 1, f"{l} does not divide Phi_r({q})")
            pl = is_prime(l)
            require(pl is not False, f"child {l} of {q} is not prime")
            if pl is None:
                unproved.add(l)

    # p != r: automatic for r = 3 (mod 4); for r = 1 (mod 4), Lemma P' needs an odd prime t | r + 1 with
    # t^(2beta - v_t(r + 1)) > 2beta^2 + 8beta + 3 (Hughes' Theorem 1 also gives p != r).
    if r % 4 == 1:
        m, ts = r + 1, []
        while m % 2 == 0:
            m //= 2
        d = 3
        while d * d <= m:
            if m % d == 0:
                e = 0
                while m % d == 0:
                    m //= d
                    e += 1
                ts.append((d, e))
            d += 2
        if m > 2:
            ts.append((m, 1))
        require(any(t ** (2 * beta - e) > Y + 1 for t, e in ts if t % 2 == 1), "Lemma P' does not give p != r")
    # constants for the deep kill and the abundancy cut-off
    primes = sieve(5_000_000)
    pmin = first_primes_1mod(4 * r, 1)[0]
    num = den = 1
    for t in first_primes_1mod(2 * r, 2 * beta):
        num *= t
        den *= t - 1
    BT = Fraction(num, den)
    lhs = Fraction(3, 2) * tail_product(primes, B0, Y) * Fraction(pmin, pmin - 1) * Fraction(r, r - 1) * BT
    ws = [w for w in primes if 3 <= w < B0 and w != r and w % r != 1]
    deep = {}

    pre = 2 if beta >= 2 else 1  # for beta >= 2, x^(w-1) = 1 (mod w^beta) implies it mod w^2: a cheap filter

    def deep_witness(x):
        if x not in deep:
            deep[x] = next((w for w in ws if w != x and pow(x, w - 1, w ** pre) == 1
                            and pow(x, w - 1, w ** beta) == 1), None)
        return deep[x]

    lt2 = "(<2)" if lhs < 2 else "(NOT <2)"

    def branch(roots):
        """(1)-(3) for one root set; primes this file cannot prove (above MR_LIMIT) are left out, with all
        that is reachable only through them, so no outside primality test is trusted."""
        require(all(is_prime(x) for x in roots), "a root is not prime")
        seen, stack = set(roots), list(roots)
        while stack:
            q = stack.pop()
            for l in adj.get(q, []):
                if l not in seen and l not in unproved:
                    seen.add(l)
                    stack.append(l)
        count = sum(1 for v in seen if v % r == 1)
        if use_phantoms:
            known = sorted(seen)
            P, acc = 1, 0
            for q in known:
                F = (q ** r - 1) // (q - 1)
                while F % r == 0:
                    F //= r
                for v in known:
                    if v != q:
                        while F % v == 0:
                            F //= v
                if F > 1 and gcd(P % F, F) == 1:
                    acc += 1
                    P *= F
            count = count + max(acc - 1, 0)
        places = [v for v in seen if v % 4 == 1 and v not in roots]
        require(all(x >= pmin for x in places), "a placement below pmin")
        flagged = {x: deep_witness(x) for x in places if deep_witness(x) is not None}
        return count >= 2 * beta + 1 and not flagged, count, len(seen), len(places), flagged

    if mode == "goodset":
        # (5) Good/dead mode. A hub h (a T-prime) whose own reach forces |T| >= 2beta + 1; GOOD primes u are those
        # whose forced graph from [r, u] reaches h with every placement killed. If a good u were in S, the hub's
        # reach would be forced: contradiction. So the primes of N outside {r} and 1 mod r avoid every good prime,
        # and below X they are among the rest; the abundancy they can supply is at most
        # prod_{u < X not good} u/(u-1) * Pi(X, Y), which must be <= R.
        hub, X = int(c["hub"]), int(c["X"])
        good = sorted(set(int(u) for u in c["good"]))
        require(hub % r == 1 and is_prime(hub) is True, "the hub must be a proved prime = 1 mod r")
        hub_ok, hub_count, hub_nv, _, hub_flag = branch([hub])
        ok = lhs < 2 and hub_ok
        R = Fraction(2) / (Fraction(pmin, pmin - 1) * Fraction(r, r - 1) * BT)
        bad_good = []
        for u in good:
            if not (u % 2 == 1 and u != r and u % r != 1 and is_prime(u) is True):
                bad_good.append((u, "not an odd prime outside {r} and 1 mod r"))
                continue
            seen, stack = {r, u}, [r, u]
            while stack:
                q = stack.pop()
                for l in adj.get(q, []):
                    if l not in seen and l not in unproved:
                        seen.add(l)
                        stack.append(l)
            if hub not in seen:
                bad_good.append((u, "does not reach the hub"))
                continue
            places = [v for v in seen if v % 4 == 1 and v not in (r, u)]
            if any(x < pmin for x in places) or any(deep_witness(x) is not None for x in places):
                bad_good.append((u, "a placement survives the deep kill"))
        goodset = set(good) - {u for u, _ in bad_good}
        D = Fraction(1)
        ndead = 0
        for u in primes:
            if u >= X:
                break
            if u >= 3 and u != r and u % r != 1 and u not in goodset:
                D *= Fraction(u, u - 1)
                ndead += 1
        tail = tail_product(primes, X, Y)
        bound = D * tail
        hubs = [int(c["budget_hub"])] if "budget_hub" in c else [int(h) for h in c.get("budget_hubs", [])]
        if hubs:
            # (6) Hub budget: for a prime h = 1 (mod r) with h != p, at most 2beta primes q of S have h | Phi_r(q)
            # (if h is in S, each adds at least 1 to v_h(sigma(N)) = 2beta; if h does not divide N, none can).
            # With hubs h_1..h_m and H_i = {u : h_i | Phi_r(u)}: every w in W in some H_i is counted in at least one
            # W cap H_i, which has at most 2beta elements, so prod over W cap (union H_i) <= prod_i B_i, B_i = the
            # 2beta least candidates in H_i; the rest of W is at most Y candidates in no H_i.
            for h in hubs:
                require(is_prime(h) is True and h % r == 1, "budget hub must be a proved prime = 1 mod r")
                require(h % 4 == 3 or (h >= pmin and deep_witness(h) is None), "budget hub could be p")
            cand = [u for u in primes if u >= 3 and u != r and u % r != 1 and (u >= X or u not in goodset)]
            ins = {h: [] for h in hubs}
            out = []
            for u in cand:
                hit = [h for h in hubs if u % h not in (0, 1) and pow(u, r, h) == 1]
                for h in hit:
                    ins[h].append(u)
                if not hit:
                    out.append(u)
            require(all(len(v) >= 2 * beta for v in ins.values()) and len(out) >= Y, "extend the sieve")
            B_in = B_out = Fraction(1)
            for h in hubs:
                for u in ins[h][:2 * beta]:
                    B_in *= Fraction(u, u - 1)
            for u in out[:Y]:
                B_out *= Fraction(u, u - 1)
            print(f"   hub budget, {len(hubs)} hubs {hubs[:6]}{'...' if len(hubs) > 6 else ''}: in-class part "
                  f"{float(B_in):.5f}, best {Y} others {float(B_out):.5f}, bound {float(B_in * B_out):.5f} "
                  f"(plain bound {float(bound):.5f})")
            bound = min(bound, B_in * B_out)
        ok = ok and not bad_good and bound <= R
        print(f"{path}: mode=goodset{' +phantoms' if use_phantoms else ''} r={r} beta={beta} hub={hub} "
              f"(reach {hub_nv} primes, T-count {hub_count}, need {2 * beta + 1}, flagged {hub_flag}) "
              f"good={len(goodset)} rejected={bad_good[:5]} not-good below {X}: {ndead}, product {float(D):.5f} "
              f"x tail {float(tail):.5f}; abundancy bound {float(bound):.5f} vs R = {float(R):.5f}; "
              f"deep-kill bound {float(lhs):.5f} {lt2} "
              f"-> {'OK' if ok else 'FAIL'}")
        if r % 4 == 1:
            print("   note: r = 1 mod 4; p != r by Lemma P' (condition checked above) or Hughes' Theorem 1")
        return ok

    if mode == "zset":
        # (7) Z-closure mode. The hub h is a proved prime = 1 (mod r) with h != p whose forced reach gives
        # |T| >= 2beta + 1, so h is not in S. Z = h plus every proved prime z with an edge z -> z' (z' | Phi_r(z))
        # into Z and z != p. Induction from h: no element of Z is in S or equals p (z in S would put its factor z'
        # in S or make it p). Hence for every prime q of S no prime factor of Phi_r(q) lies in Z, and W (the
        # primes of S outside {r} and 1 mod r, at most Y of them) avoids every odd prime u with z | Phi_r(u),
        # z in Z: u in Z itself (an edge of adj), or u = rho (mod z) for a nontrivial r-th root of unity rho mod
        # z (tested here for every z in Z below zmax). W can supply at most the product of u/(u-1) over the Y
        # least candidates left; the primes above the sieve are larger than all of these.
        hub, zmax = int(c["hub"]), int(c["zmax"])
        require(hub % r == 1 and is_prime(hub) is True, "the hub must be a proved prime = 1 mod r")
        hub_ok, hub_count, hub_nv, _, hub_flag = branch([hub])

        def not_p(x):
            if x % r != 1 or x % 4 == 3:
                return True  # p = 1 (mod r) and p = 1 (mod 4)
            return x >= pmin and deep_witness(x) is None  # Corollary D' (lhs < 2 is part of ok)

        require(not_p(hub), "the hub could be p")
        rev = {}
        for q, ls in adj.items():
            if q in unproved:
                continue
            for l in ls:
                rev.setdefault(l, []).append(q)
        Z, stack = {hub}, [hub]
        while stack:
            v = stack.pop()
            for q in rev.get(v, []):
                if q not in Z and not_p(q):
                    Z.add(q)
                    stack.append(q)
        U = primes[-1]
        cand = [u for u in primes if u >= 3 and u != r and u % r != 1]
        candset = set(cand)
        out = candset & Z
        nclass = 0
        for z in sorted(Z):
            if z % r != 1 or z >= zmax:
                continue
            nclass += 1
            e = (z - 1) // r
            a = 2
            while pow(a, e, z) == 1:
                a += 1
            b = pow(a, e, z)  # b has order r: b^r = a^(z-1) = 1 and b != 1, r prime
            rho = b
            for _ in range(r - 1):  # rho runs over the r - 1 roots of unity other than 1
                for u in range(rho, U + 1, z):  # u = rho (mod z): u^r = 1, u != 1 (mod z), so z | Phi_r(u)
                    if u in candset:
                        out.add(u)
                rho = rho * b % z
        keep = [u for u in cand if u not in out]
        require(len(keep) >= Y, "extend the sieve")
        num = den = 1
        for u in keep[:Y]:
            num *= u
            den *= u - 1
        bound = Fraction(num, den)
        R = Fraction(2) / (Fraction(pmin, pmin - 1) * Fraction(r, r - 1) * BT)
        ok = lhs < 2 and hub_ok and bound <= R
        small = [u for u in cand if u < 1000 and u not in out]
        print(f"{path}: mode=zset{' +phantoms' if use_phantoms else ''} r={r} beta={beta} hub={hub} "
              f"(reach {hub_nv} primes, T-count {hub_count}, need {2 * beta + 1}, flagged {hub_flag}) "
              f"|Z| = {len(Z)}, class primes below {zmax}: {nclass}; candidates excluded below {U}: {len(out)} of "
              f"{len(cand)}; left below 1000: {small[:15]}{'...' if len(small) > 15 else ''}; "
              f"W bound {float(bound):.5f} vs R = {float(R):.5f}; deep-kill bound {float(lhs):.5f} {lt2} "
              f"-> {'OK' if ok else 'FAIL'}")
        if r % 4 == 1:
            print("   note: r = 1 mod 4; p != r by Lemma P' (condition checked above) or Hughes' Theorem 1")
        return ok

    if mode == "root":
        require([int(x) for x in c["roots"]] == [r], "root mode needs roots == [r] (r is in S by Lemma G' and p != r)")
        roots_list = [[r]]
    else:
        R = Fraction(2) / (Fraction(pmin, pmin - 1) * Fraction(r, r - 1) * BT)
        need = []
        for u in primes:
            if u < 3 or u == r or u % r == 1:
                continue
            if tail_product(primes, u, Y) > R:
                need.append(u)
            else:
                stop = u
                break
        roots_list = [[r, u0] for u0 in need]
        print(f"   split: R = {float(R):.6f}; branches needed: odd primes u0 < {stop} outside 1 mod r "
              f"({len(need)} of them)")

    ok = lhs < 2
    worst = None
    for roots in roots_list:
        good, count, nv, npl, flagged = branch(roots)
        ok = ok and good
        if worst is None or count < worst[1]:
            worst = (roots, count, nv, npl)
        if not good:
            print(f"   branch {roots}: FAIL (T-primes {count}, need {2 * beta + 1}; flagged {flagged})")
    print(f"{path}: mode={mode}{' +phantoms' if use_phantoms else ''} r={r} beta={beta} branches={len(roots_list)} "
          f"smallest T-count={worst[1]} at roots {worst[0]} (need {2 * beta + 1}) "
          f"bound={float(lhs):.5f} {lt2} Pratt entries={len(PRATT)} unproved left out={len(unproved)} -> "
          f"{'OK' if ok else 'FAIL'}")
    if r % 4 == 1:
        print("   note: r = 1 mod 4; p != r by Lemma P' (condition checked above) or Hughes' Theorem 1")
    return ok


def run(path):
    try:
        return check(path)
    except CertError as e:
        print(f"{path}: FAIL ({e})")
        return False


if __name__ == "__main__":
    results = [run(p) for p in sys.argv[1:]]
    sys.exit(0 if results and all(results) else 1)
