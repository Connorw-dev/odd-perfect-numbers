# Literature: what this project used, re-proved or extended

Survey of 7 December 2026, by keyword search and reading (no citation index was available, so a recent paper that
cites these results without using the words searched for may be missing).

## Summary

The list of excluded β is background in every paper found: each paper on special forms repeats it in its
introduction, and none uses a particular large β as an input to its own theorem. Pushing β higher therefore has no
known consumer. The methods have three: the Kanold–Yamada bounds for a prime dividing every 2βᵢ + 1, a conjecture of
Gallardo and Rahavandrainy that is a forced-prime chain question, and the open questions of Ochem and Zelinsky on
restrained odd perfect numbers. One older paper, Gallardo and Rahavandrainy's, already used the valuation step behind
Lemma P′ and the first identity of the balance sheet; the notes now credit it.

## 1. Common prime divisors of exponents

Kanold showed in 1941 that a common divisor t of all the 2βᵢ + 1 satisfies t⁴ | N, and Yamada raised the exponent
to 5 ([Yamada 2023](https://doi.org/10.1007/s13226-023-00530-y)). Non-existence outright is known only for t = 3
([McDaniel 1970](https://doi.org/10.1007/BF01220877) (not read in full)) and t = 5
([Fletcher, Nielsen and Ochem 2012](https://doi.org/10.1090/S0025-5718-2011-02576-7) (not read in full)), and for
the composite moduli 35 (Hagis and McDaniel) and 65
([Evans and Pearlman 2007](https://www.mathstat.dal.ca/FQ/Papers1/45-2/quartevans02_2007.pdf) (not read in full)),
who noted that no prime t > 3 was settled at the time; t = 5 came five years later.
Yamada's [Integers paper](https://arxiv.org/abs/1609.08795) (Integers 20, 2020, #A91) treats the case where each
βᵢ + 1 has some prime factor in a fixed finite set, bounds the smallest prime factor, and conjectures finiteness.

This project's family certificates give 7^16008 | N and 11^2012 | N when 7 (or 11) divides every exponent + 1
(AI-refereed), and the consultant's certificates give 13^2927, 17^2221, 19^2659, 23^2031, 29^1606, 31^1156, 37^1033,
41^911, 43^681, 47^709 and 83^395 (not yet refereed). These replace the exponent 5 by thousands for these primes. The
natural next theorem, that no odd perfect number has 7 | 2βᵢ + 1 for every i, would need an upper bound on the
exponent of 7, and none is in sight.

The exponent classes once fed bounds on the number of prime factors:
[Iannucci and Sorli 2003](https://doi.org/10.1090/S0025-5718-03-01522-9) (not read in full) proved that 3 ∤ N when
every βⱼ ≡ 1 (mod 3) or every βⱼ ≡ 2 (mod 5), and used it for Ω(N) ≥ 37. Later bounds (101 by Ochem and Rao,
115 in Ochem's 2026 extension) are computational. Our results give only conditional ones, such as Ω(N) ≥ 16008 when
7 divides every exponent + 1.

## 2. Good primes

[Gallardo and Rahavandrainy](https://arxiv.org/abs/2304.04109) (Aportaciones Mat. Investigación 20, 2011, 109–115;
on arXiv since 2023) prove there is no odd perfect number 5^α M^(2β) with M squarefree (Theorem 1.1), by computing
the exact power of 3 in σ(5^α) with Pomerance's valuation lemma, counting the primes ≡ 1 (mod 5), and comparing with
Yamada's bound on the number of primes. Lemma P′ here uses the same valuation step for p = r (with a different count),
and their equation α = bγ is the first identity of the balance sheet for p = 5.

Their Theorem 1.2 concerns n = 5^α · 3^(2b) · q₁^(6k₁+2) ⋯ q_t^(6k_t+2): no odd perfect number of that form has a
"good" qᵢ. A prime p > 7 is good if iterating "take the prime factors other than 3 of x² + x + 1" from p reaches a
prime ≡ 2 or 4 (mod 7). They check 7 < p < 160 and conjecture that every prime p > 7 is good (Conjecture 1.4); with
it, the whole family would be excluded.

This is a forced-prime chain question of the kind the project's search code answers. Result (VM run, files
`results_gr_good_primes_1e6.json`, `results_gr_hard_1e6.json`): all 78,494 primes 7 < p < 10⁶ are good. 26,133 are
good at once (p ≡ 2 or 4 mod 7); the longest shortest chain has 11 steps (867271 → 250719951571 → … → 181 → 79);
9 primes needed full factorizations of numbers up to 43 digits (PARI). Primes in the chains were tested with BPSW
(gmpy2), and every link of the longest chain was re-checked. With their Theorem 1.2(a), no odd perfect number of their
form has a qᵢ between 7 and 10⁶ (their 1.2(b) had 157). A run to 10⁷ was started.

## 3. Restrained odd perfect numbers

[Ochem and Zelinsky](https://arxiv.org/abs/2607.19746) show that if all even exponents equal 2 except one, the
exceptional prime is 3 and its exponent is at least 23·10⁹, using about 2.5 billion ordinary primes. Their Question 9
asks for a prime x with x² + x + 1 square-full: this project found one,
x = 47116128896261596331524418282573 (notes/q9_squarefull.md). The two-prime version their argument needs has no
solution with x ≤ 10⁹, and an exact search finds none for their Question 10 with p < 200,003 and p^a ≤ 10⁶⁰
(notes/q10_eisenstein.md). The consultant suggests that the deep-kill congruences thin their sieve slightly; it does
not expect them to settle the case.

## 4. The equal-exponent list itself

[Yamada 2019](https://doi.org/10.4064/cm7339-3-2018) (with a 2020 corrigendum), whose bound on the number of primes
this project relies on, [Brown 2015](https://arxiv.org/abs/1512.01270) (not read in full), Evans and Pearlman, and
the 2026 page of Hughes and AI agents repeat or extend the list; this project's β ≤ 110 and its composite sweep update
it. Evans and Pearlman's composite moduli (35, 65) are the closest published relative of the composite sweep.

## Leads that did not hold

Mantovanelli's "Certified minimal-prime branch closures for odd perfect numbers" (arXiv:2607.04365, July 2026) has
been withdrawn by its author for a gap in Section 7.

Coverage: no citation index was available, so the step to citing papers rests on keyword searches; papers marked
"(not read in full)" were seen only as abstracts or search excerpts, and the others reached me as a fetch tool's
summary of their full text, so check an exact number against the paper before reusing it.
