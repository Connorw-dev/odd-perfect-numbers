# Answer to Question 9 of Ochem–Zelinsky (2026): yes

Question (Ochem and Zelinsky, "On odd perfect numbers with exactly one even exponent greater than 2",
arXiv:2607.19746, Question 9): does there exist a prime x such that x^2 + x + 1 is square-full
(rad(n)^2 | n)?

Answer: yes.

    x = 47116128896261596331524418282573          (32 digits, prime, x ≡ 2 mod 3)
    x^2 + x + 1 = 7^3 · 43^2 · 3416683^2 · 12353161^2 · 1401752363863729^2

Every prime appears at least twice, so x^2 + x + 1 is square-full.

## How it was found

A square-full number is a^2 b^3 with b squarefree. For x ≡ 2 (mod 3) every prime factor of x^2 + x + 1 is
≡ 1 (mod 3) (for x ≡ 1 (mod 3), 3 divides x^2 + x + 1 exactly once, so those x never work). Writing
X = 2x + 1, Y = 2a, the condition x^2 + x + 1 = a^2 b^3 becomes the Pell-type equation

    X^2 − b^3 Y^2 = −3.

For b = 7 this has the solution (X, Y) = (37, 2), i.e. 18^2 + 18 + 1 = 7^3 (the Nagell–Ljunggren example,
with x = 18 not prime). Multiplying by powers of the fundamental unit of Z[√343] gives infinitely many
solutions; x = (X − 1)/2 is tested for primality along the orbit. The example above turned up a few steps
into that orbit; the whole search took under a second. Heuristically the orbits for other b give infinitely
many further examples, though the units grow quickly with b.

## Verification

- Primality: PARI/GP isprime (proof) and an ECPP certificate from primecert, checked by
  primecertisvalid (on the linked computer); sympy isprime (BPSW) in the cloud workspace.
- The factorization was recomputed independently (sympy) and multiplied back to x^2 + x + 1.

## What it means, and what it does not

The example answers Question 9 as posed. It does not touch the use the authors have in mind: the pairs (a, b)
in their Section 2.2 come from "regular" ordinary primes s with σ(s^2) = p^a n^b exactly, two primes only
(p special, n notable). Our x^2 + x + 1 has five distinct prime factors. The refined question, whether some
prime x has x^2 + x + 1 = P^a Q^b with P ≠ Q prime and a, b ≥ 2, is still open. (a and b cannot both be even,
since x^2 + x + 1 lies strictly between consecutive squares.)

## Evidence on the refined (two-prime) question

- Exhaustive: no integer x ≤ 10^9 at all (prime or not) has x^2 + x + 1 = P^a Q^b with P ≠ Q prime and
  a, b ≥ 2. Method: the smaller prime satisfies P ≤ n^(1/4) ≈ √x, so sieving x over P^2 | x^2 + x + 1 for
  P ≤ 31,623 and testing whether the P-free cofactor is a prime power is complete (66.4 million positions,
  41 s). The sieve reproduces brute-force factorization for x ≤ 10^5 on the classes it covers.
- Pell orbits: writing the square-full value as A^2 B^3 with B ∈ {P, PQ}, all base solutions of
  X^2 − B^3 Y^2 = −3 for B = P below 9,733 (and orbits for P < 60), and B = PQ with P, Q < 120, give six
  two-prime candidates, none with x prime.
- In Z[ω] the question reads x − ω = ±ν μ^2 with N(ν) ∈ {P, Q, PQ}: a binary quadratic form of discriminant
  4N(ν) must take the value ±1 at the coordinates of μ, and N(μ) must be a {P, Q}-unit. That is an S-unit
  condition along Pell orbits, so a complete negative answer is a hard Diophantine problem.
