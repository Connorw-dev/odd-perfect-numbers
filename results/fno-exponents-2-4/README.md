# Rediscovery: exponents 2 and 4, smallest prime factor

**Status:** Computed (17,959 certificates, standalone checker, 0 failures). Claim C48. 8 December 2026.
**Already known:** Fletcher, Nielsen and Ochem (Math. Comp. 81, 2012) proved much more. Kept as a check that the
method reproduces published work.

## Statement

If every non-special exponent of an odd perfect number N is 2 or 4, then no prime q with 101 ≤ q < 200,000 is the
smallest prime factor of N.

Fletcher, Nielsen and Ochem proved, for every non-special exponent e with 3 | e + 1 or 5 | e + 1 (a larger class),
that the smallest prime factor exceeds 10⁸, by the same factor-chain method (their Section 5).

## How it works

If q0 is the smallest prime factor, every prime factor of σ(q²) = Φ₃(q) or σ(q⁴) = Φ₅(q), for every prime q of N,
is at least q0; for the special prime, so is every factor of (p + 1)/2. A certificate shows that each option for
q0 leads, through at most seven nodes, to a prime below q0 or to a prime already shown impossible.

## How to check

    python3 checkers/verify_smallest_prime_24.py certificates/fno-exponents-2-4/certs_101_200000.json

Expected: 17,959 certificates for the primes 101 … 199,999, 0 failures, 0 missing.
