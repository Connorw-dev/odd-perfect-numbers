#!/usr/bin/env python3
"""Checker: no odd perfect number whose non-special exponents are all 2 or 4 has its smallest prime factor q0
in a given range, from refutation certificates.

Claim checked for each q0 in the certificate file: q0 is not the smallest prime factor of such an N.
Reasoning (checked here mechanically):
  * q0 is not the special prime p (else (p+1)/2 > 1 has prime factors < p dividing N);
  * every prime l of N is either non-special with exponent 2 or 4, in which case sigma(l^2) = l^2+l+1 or
    sigma(l^4) = l^4+l^3+l^2+l+1 divides 2N, or the special prime (l = 1 mod 4), in which case (l+1)/2 divides N;
  * all those divisors consist of primes of N, hence of primes >= q0 (q0 is the smallest);
  * a node l is impossible when every admissible option either has a prime factor w < q0 (witness 'small') or has
    a prime factor c (witness 'child', with the full list of prime factors) that is itself impossible.
The certificate for q0 lists impossible nodes; the root q0 must be one of them and the 'child' links must be acyclic.
Usage: verify_smallest_prime_24.py CERTS.json
"""
import sys, json
import cypari2

pari = cypari2.Pari()
MR13 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
BOUND = 3317044064679887385961981


def is_prime(n):
    if n < 2:
        return False
    for b in MR13:
        if n % b == 0:
            return n == b
    if n >= BOUND:
        return bool(pari.isprime(n))        # PARI isprime: proven (APR-CL) primality
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR13:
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


def sig(l, o):
    if o == '2':
        return l * l + l + 1
    if o == '4':
        return l ** 4 + l ** 3 + l ** 2 + l + 1
    return (l + 1) // 2


def check_q0(q0, cert):
    nodes = {int(k): v for k, v in cert.items()}
    if q0 not in nodes:
        return 'root missing'
    deps = {}
    for l, entry in nodes.items():
        need = ['2', '4'] + (['s'] if (l % 4 == 1 and l != q0) else [])
        if sorted(entry) != sorted(need):
            return 'options of %d: %s' % (l, sorted(entry))
        deps[l] = []
        for o, w in entry.items():
            s = sig(l, o)
            if w[0] == 'small':
                r = int(w[1])
                if not (r < q0 and is_prime(r) and s % r == 0):
                    return 'bad small witness at %d/%s' % (l, o)
            elif w[0] == 'child':
                c, ch = int(w[1]), [int(t) for t in w[2]]
                rest = s
                for t in ch:
                    if not is_prime(t) or t < q0:
                        return 'bad child prime %d at %d/%s' % (t, l, o)
                    if rest % t:
                        return 'child %d does not divide at %d/%s' % (t, l, o)
                    while rest % t == 0:
                        rest //= t
                if rest != 1:
                    return 'incomplete factorisation at %d/%s' % (l, o)
                if c not in ch or c not in nodes:
                    return 'killer child %d not certified' % c
                deps[l].append(c)
            else:
                return 'unknown witness'
    # acyclicity of the child links
    state = {}
    for start in nodes:
        stack = [(start, iter(deps[start]))]
        state[start] = 1 if state.get(start) is None else state[start]
        if state[start] == 2:
            continue
        while stack:
            v, it = stack[-1]
            for w in it:
                st = state.get(w)
                if st == 1:
                    return 'cycle through %d' % w
                if st is None:
                    state[w] = 1
                    stack.append((w, iter(deps[w])))
                    break
            else:
                state[v] = 2
                stack.pop()
    return 'OK'


def main():
    certs = json.load(open(sys.argv[1]))
    qs = sorted(int(q) for q in certs)
    bad = []
    for q0 in qs:
        r = check_q0(q0, certs[str(q0)])
        if r != 'OK':
            bad.append((q0, r))
    # coverage: every prime in [min, max] has a certificate
    lo, hi = qs[0], qs[-1]
    missing = [int(q) for q in pari.primes([lo, hi]) if int(q) not in set(qs)]
    print('certificates %d for primes %d..%d; failures %d; primes in range without certificate %d'
          % (len(qs), lo, hi, len(bad), len(missing)))
    for b in bad[:10]:
        print('  FAIL', b)
    print('missing (first 10):', missing[:10])
    sys.exit(0 if not bad and not missing else 1)


if __name__ == '__main__':
    main()
