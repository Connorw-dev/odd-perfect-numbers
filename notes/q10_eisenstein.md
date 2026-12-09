# Question 10 of Ochem–Zelinsky (2026): an exact search finds no solution with p < 200,000

Question: do there exist primes x, y, p, r and integers a > b > 0 with
x^2 + x + 1 = p^a r and y^2 + y + 1 = p^b r?

## Reduction to Eisenstein integers

x^2 + x + 1 = N(x − ω) in Z[ω] (a UFD), ω^2 = −1 − ω. p ≡ 1 (mod 3) is forced (p = 3 divides
x^2 + x + 1 at most once), so p = π π̄. x − ω is primitive, hence

    x − ω = ε1 π1^a ρ,    y − ω = ε2 π2^b ρ',    π1, π2 ∈ {π, π̄},  ρ' ∈ {ρ, ρ̄},  N(ρ) = r,

with ε1, ε2 units (ρ' ∈ {ρ, ρ̄} uses that r is prime). For each choice (6 · 6 units, 2 · 2 choices of
π1, π2, 2 of ρ'), "the ω-coefficient of x − ω and y − ω is −1" is a 2 × 2 linear system for ρ = u + vω,
with non-zero determinant whenever a > b. So each (p, a, b) has at most 288 candidates, all found by
solving the system and keeping integral solutions.

## Search

All primes p ≡ 1 (mod 3) below 200,003 and all a > b ≥ 1 with p^a ≤ 10^60 (1.8 × 10^8 systems, 68 s).
Integral solutions with x, y, r > 1 (r not required prime):

| p | a | b | x | y | r |
|---|---|---|---|---|---|
| 7 | 2 | 1 | 30 (composite) | 11 | 19 |
| 7 | 2 | 1 | 67 | 25 (composite) | 93 = 3 · 31 |
| 409 | 2 | 1 | 9353 = 47 · 199 | 462 | 523 |

None has x, y, r all prime. The first and third are the "almost examples" in the paper.

## Why the near misses look like this

Eliminating r gives (x − y)(x + y + 1) = r p^b (p^c − 1), c = a − b. In the case where x and y lie over
different roots of t^2 + t + 1 modulo p and r | x − y, solving the quadratic gives

    4 p^(a+b) = k^2 + 3 s^2,   s | p^c − 1,   r = (p^b (p^c + 1) ± k) / s^2.

For p = 7, a + b = 3: 4 · 7^3 = 37^2 + 3 · 1^2 (Ljunggren's 18^2 + 18 + 1 = 7^3), s = 1, r = 56 ± 37 = 19 or 93,
which are the two p = 7 rows. For p = 409: 4 · 409^3 = 16543^2 + 3 · 17^2 with 17 | 408. So solutions need a
power of π lying unusually close to a lattice axis, with the small coordinate dividing p^c − 1. For a + b = 3
this is the family of curves 4(1 + s t)^3 − 3 s^2 = k^2, one for each s, so a full "no" needs more than a
finite computation.

Status: computational evidence for a negative answer; not a proof.
