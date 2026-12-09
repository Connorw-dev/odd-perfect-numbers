# Gallardo–Rahavandrainy Conjecture 1.4 holds below 10⁶

**Status:** Draft. One computation with BPSW primality tests and the longest chain re-checked by hand; no
standalone checker yet. Claim C39. 7 December 2026.

## Statement

Gallardo and Rahavandrainy ([arXiv:2304.04109](https://arxiv.org/abs/2304.04109); Aportaciones Mat. Investigación
20, 2011) call a prime p > 7 *good* if iterating "take the prime factors other than 3 of x² + x + 1", starting
from p, reaches a prime ≡ 2 or 4 (mod 7). They checked 7 < p < 160 and conjectured that every prime p > 7 is good
(Conjecture 1.4). With their Theorem 1.2(a), every good prime is excluded as a factor qᵢ of odd perfect numbers of
the form 5^α · 3^(2b) · q₁^(6k₁+2) ⋯ q_t^(6k_t+2).

**Result.** All 78,494 primes 7 < p < 10⁶ are good. So no odd perfect number of their form has a qᵢ between 7 and
10⁶ (their Theorem 1.2(b) had 157).

- 26,133 are good at once (p ≡ 2 or 4 mod 7).
- The longest shortest chain has 11 steps: 867271 → 250719951571 → … → 181 → 79.
- 9 primes needed full factorizations of numbers up to 43 digits (PARI).

A run to 10⁷ finished every prime except 19, listed in `results_gr_hard_1e7.json`, where the chain needs a
factorization the run did not get.

## Files

    certificates/gallardo-rahavandrainy/results_gr_good_primes_1e6.json   summary and chain statistics to 10⁶
    certificates/gallardo-rahavandrainy/results_gr_hard_1e6.json          the primes that needed factoring
    certificates/gallardo-rahavandrainy/results_gr_good_primes_1e7.json   to 10⁷
    certificates/gallardo-rahavandrainy/results_gr_hard_1e7.json          the 19 primes left open below 10⁷

## To make this a checked result

Store one chain per prime (a few MB) and write a checker that re-verifies each step by division and primality.
