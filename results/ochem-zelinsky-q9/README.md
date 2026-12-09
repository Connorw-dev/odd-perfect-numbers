# Ochem–Zelinsky Question 9: a prime x with x² + x + 1 square-full

**Status:** Lean (`lean/OZQuestion9.lean`, theorem `OZ9.answer`, kernel-checked arithmetic, no
`native_decide`); primality also proved by PARI/GP with an ECPP certificate. Claim C19. Found and checked 7 December 2026.

## Statement

Ochem and Zelinsky, *On odd perfect numbers with exactly one even exponent greater than 2*
([arXiv:2607.19746](https://arxiv.org/abs/2607.19746)), Question 9: is there a prime x such that x² + x + 1 is
square-full (every prime factor divides it at least twice)?

**Yes.**

    x = 47116128896261596331524418282573          (32 digits, prime, x ≡ 2 mod 3)
    x² + x + 1 = 7³ · 43² · 3416683² · 12353161² · 1401752363863729²

## How it was found

For x ≡ 2 (mod 3) every prime factor of x² + x + 1 is ≡ 1 (mod 3). Writing x² + x + 1 = a²b³ and
X = 2x + 1, Y = 2a turns the question into the Pell-type equation X² − b³Y² = −3. For b = 7 the solution
(37, 2) is Nagell and Ljunggren's 18² + 18 + 1 = 7³ (18 is not prime). Multiplying by powers of the fundamental
unit gives infinitely many solutions; testing x = (X − 1)/2 for primality along the orbit found the example
within a few steps. Full write-up: [notes/q9_squarefull.md](../../notes/q9_squarefull.md).

## How to check

Any computer algebra system will do it in a second:

    x = 47116128896261596331524418282573
    isprime(x)                                        # PARI/GP, Sage, sympy, Mathematica
    x^2 + x + 1 == 7^3 * 43^2 * 3416683^2 * 12353161^2 * 1401752363863729^2

The Lean proof builds Pratt certificates for x and the larger factors:

    lake env lean lean/OZQuestion9.lean

The Pratt data is also in [certificates/ochem-zelinsky-q9/q9_pratt.json](../../certificates/ochem-zelinsky-q9/).

## What it does not settle

The authors want this for the "regular" primes s in their Section 2.2, where σ(s²) = p^a n^b has exactly two
prime factors. The example has five. The refined question, a prime x with x² + x + 1 = P^a Q^b (P ≠ Q prime,
a, b ≥ 2), is still open:

- **C21 (Draft):** no integer x ≤ 10⁹, prime or not, gives x² + x + 1 = P^a Q^b with a, b ≥ 2. The sieve is
  complete (the smaller prime is at most √x) and matches brute force up to 10⁵.
- Pell orbits for B = P below 9,733 and B = PQ with P, Q < 120 give six two-prime candidates, none with x prime.

## Question 10 (C20, Draft)

Question 10 asks for primes x, y, p, r and a > b > 0 with x² + x + 1 = p^a·r and y² + y + 1 = p^b·r.
An exact search in the Eisenstein integers over all p ≡ 1 (mod 3) below 200,003 with p^a ≤ 10⁶⁰ finds only three
integral solutions with x, y, r > 1, and none with x, y, r all prime.
Write-up: [notes/q10_eisenstein.md](../../notes/q10_eisenstein.md).
