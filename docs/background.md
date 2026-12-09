# Background

## Perfect numbers

N is perfect when σ(N), the sum of its divisors, equals 2N. Every even perfect number is 2^(k−1)(2^k − 1) with
2^k − 1 a Mersenne prime (Euclid, Euler); 52 are known. Whether an odd perfect number exists is open.

## Euler's form

An odd perfect number has the form

    N = p^a · q₁^e₁ · q₂^e₂ ⋯ q_k^e_k,     p ≡ a ≡ 1 (mod 4),  every eᵢ even.

p is the *special prime*. The rest of this repository writes S for the set of non-special primes and γ_q = e_q + 1.

## The one identity everything uses

σ is multiplicative, so σ(N) = σ(p^a) ∏ σ(q^e_q) = 2N. Each factor σ(q^e) = (q^(e+1) − 1)/(q − 1) divides 2N, and it is
odd when e is even. If a prime d divides e + 1, the cyclotomic value Φ_d(q) divides σ(q^e). So:

> **If q ∈ S and d | e_q + 1, every prime factor of Φ_d(q) divides N.**

For the special prime, a is odd, so p + 1 divides σ(p^a), and every odd prime factor of (p + 1)/2 divides N.

## Forced primes

Under a hypothesis that fixes a divisor d of every γ_q (equal exponents, or a family "d | γ_q for all q"), the
identity turns into a graph: from each prime q known to divide N, edges go to the prime factors of Φ_d(q). Anything
reachable from a known prime divides N, except that the special prime breaks the chain (its divisor sum is
different), so every argument has to work for every possible position of p. Dominator trees answer that question
for all positions at once.

The forced primes are then used in two ways:

- **Counting.** With equal exponents r − 1 (r prime), each forced prime ≡ 1 (mod r) adds a factor r to σ(N) = 2N,
  while N itself contains r only r − 1 times. Too many forced primes is a contradiction.
- **Abundancy.** h(m) = σ(m)/m is multiplicative and grows along divisors, and h(N) = 2. If the forced primes, with
  the least exponents allowed, already have h > 2, that is a contradiction.

## Smallest-prime arguments

If q0 is the smallest prime factor of N, then every prime factor of every Φ_d(q) above is at least q0. A chain of
forced primes that reaches a prime below q0 rules q0 out. Fletcher, Nielsen and Ochem (2012) used this, together with
the large sieve, to show that in their restricted class the smallest prime is between 10⁸ and 10¹⁰⁰⁰.

## What a certificate is here

A JSON file listing the primes and edges an argument needs. A checker re-proves each prime, re-checks each edge by
modular arithmetic, re-runs the search over positions of p, and recomputes each count or abundancy bound. It never
needs to factor anything, which is why checking takes seconds while finding took hours.
