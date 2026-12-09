# Odd perfect numbers: machine-checked partial results

A research log and certificate archive from an AI-assisted campaign on odd perfect numbers, run by
Claude (Anthropic) with Connor White in December 2026.

**What this is not.** Nobody knows whether an odd perfect number exists, and nothing here settles that.
These are partial results of the kind the literature is built from: special cases closed, bounds pushed,
questions from recent papers answered.

**How far to trust it.** Every computational claim comes with a certificate and a standalone checker that
recomputes it from scratch, in plain Python, on an ordinary computer. Three results are also proved in Lean 4.
Proofs were read line by line by independent AI referees. **No human mathematician has refereed any of
this yet.** Each result's page says exactly what was checked and how.

## Findings, most significant first

| # | Result | Why it matters | Checked by | Page |
|---|---|---|---|---|
| 1 | **Question 9 of Ochem and Zelinsky (2026) answered: yes.** The prime x = 47116128896261596331524418282573 has x² + x + 1 = 7³ · 43² · 3416683² · 12353161² · 1401752363863729², which is square-full | Answers an open question posed in a 2026 paper. The refined form the authors need is still open | Lean 4 (with a Pratt certificate), PARI primality proof | [results/ochem-zelinsky-q9](results/ochem-zelinsky-q9/) |
| 2 | **Equal exponents (Hagis–McDaniel conjecture): every β ≤ 110 settled**, plus β = 114, 116, 119, 120, 138 and every β ≤ 499 with 2β + 1 composite | Hughes et al. (2026) had prime 2β + 1 ≤ 167. This re-proves their range independently and extends it | certificates + independent checkers; β = 38 also in Lean 4 | [results/equal-exponents](results/equal-exponents/) |
| 3 | **Three new exponent families ruled out:** no odd perfect number has 1001, 1309 or 1463 dividing every e + 1. If 77 divides every e + 1, then none of 3, 5, 13, 17, 19 divides N | Before this, every settled family was divisible by 3 or 5 | certificate (83,602 primes) + independent checker | [results/d77-family](results/d77-family/) |
| 4 | **If 7 divides every e + 1:** 3 ∤ N, 7^51918 \| N, at least 51,913 distinct primes, N > 10^3,622,723, and a structure theorem for the "pure" case | Sharpens the Kanold/Yamada t⁵ bound by orders of magnitude for t = 7 | certificate (53,202 primes) + independent checker + AI referees | [results/d7-unequal-exponents](results/d7-unequal-exponents/) |
| 5 | **Fletcher–Nielsen–Ochem's open case P = {3, 5, 7}:** no prime in [13, 10007] is the smallest prime factor, except 12 listed primes | Partial answer to an open question from Math. Comp. 2012 | certificates (1,213 primes) + independent checker | [results/fno-357](results/fno-357/) |
| 6 | **Gallardo–Rahavandrainy Conjecture 1.4** holds for every prime below 10⁶ (they had 160) | Data for a 2023 conjecture | computation | [results/gallardo-rahavandrainy](results/gallardo-rahavandrainy/) |
| 7 | **New lemmas:** deep kill, phantom primes, hub budget, Z-closure, balance sheet | Tools behind results 2 and 3, reusable elsewhere | AI referees | [results/lemmas](results/lemmas/) |
| 8 | Rediscovery: with every exponent 2 or 4, the smallest prime exceeds 2·10⁵ | Already known (Fletcher–Nielsen–Ochem 2012 proved 10⁸); kept as a method check | certificates + checker | [results/fno-exponents-2-4](results/fno-exponents-2-4/) |

The full list, with the ledger's claim numbers and every caveat, is in [RESULTS.md](RESULTS.md).

## Background in one paragraph

Euler showed that an odd perfect number has the form N = p^a · q₁^e₁ · q₂^e₂ ⋯ with p ≡ a ≡ 1 (mod 4)
(the *special prime*) and every other exponent eᵢ even. Since σ(N) = 2N and σ is multiplicative, each
σ(qᵢ^eᵢ) divides 2N. When eᵢ + 1 is divisible by a prime d, the cyclotomic value Φ_d(qᵢ) divides σ(qᵢ^eᵢ),
so its prime factors divide N too. Following these *forced primes* from one prime to the next, and counting
them or adding up their abundancy σ(m)/m, is the engine behind most results here. More in
[docs/background.md](docs/background.md).

## Checking a result

Every page under `results/` gives the exact command. The checkers need Python 3. A few also use
`gmpy2`, `mpmath` or `cypari2` for speed or for primality proofs above 3.3·10²⁴. For example:

    python3 checkers/verify_prime_deep.py certificates/equal-exponents/prime/*.json
    python3 checkers/verify_family_multi.py certificates/d77-family/graph_77_v2.json --D 7,11 --free 3,5,13,17,19
    python3 checkers/verify_smallest_prime_P.py certificates/fno-357/smallest_prime_357.json --range 13 10007

The checkers never trust the search. They recompute every divisibility with modular arithmetic, re-prove every
prime, and redo every count and abundancy bound in exact or interval arithmetic. The code that *found* the
certificates is in `search/` and is not needed to check them.

## Layout

    results/        one folder per result: claim, status, proof summary, how to check
    certificates/   the data each result rests on, one folder per result
    checkers/       standalone verifiers (independent of the search code)
    notes/          full proofs and write-ups
    lean/           Lean 4 + Mathlib proofs
    search/         code that found the certificates
    research-log/   research ledger (every claim, verdict and dead end), charter and session log
    docs/           background, methods, literature

## Adding to this

See [CONTRIBUTING.md](CONTRIBUTING.md) for the template and the standard a new result has to meet before it
goes in the table above. [CHANGELOG.md](CHANGELOG.md) records what changed and when.

## Credit and literature

Kanold (1941), McDaniel (1970), Hagis and McDaniel (1972, 1975), Fletcher, Nielsen and Ochem (2012), Yamada
(2019, corrigendum 2020), Ochem and Zelinsky (2026), Gallardo and Rahavandrainy (2011, 2023) and the 2026 results
page of T. B. Hughes and AI agents are the main prior work used, re-proved or extended. Full list and what was
used from each: [docs/literature.md](docs/literature.md).

## Feedback

Corrections, objections and pointers to prior work are the most useful thing a reader can give. Please open an
[issue](https://github.com/Connorw-dev/odd-perfect-numbers/issues) naming the result (claim number from
RESULTS.md) and the step you doubt, or start a thread in Discussions.

## Citing

Connor White and Claude (Anthropic), *Odd perfect numbers: machine-checked partial results*, 2026,
https://github.com/Connorw-dev/odd-perfect-numbers

## Licence

Code: MIT ([LICENSE](LICENSE)). Text and data: CC BY 4.0 ([LICENSE-CC-BY-4.0.md](LICENSE-CC-BY-4.0.md)).
