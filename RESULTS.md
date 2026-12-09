# All results

Claim numbers (C1, C2, …) are the ones in the research ledger, [research-log/lab/ledger.jsonl](research-log/lab/ledger.jsonl). A readable
export, with every verdict, is in [research-log/ledger_export.md](research-log/ledger_export.md).

**Status words used here**

- **Lean**: proved in Lean 4 with Mathlib; the Lean statement was audited against the claim.
- **Checked**: a certificate passes a standalone checker that shares no code with the search, *and* the argument
  was read line by line by at least one fresh AI referee.
- **Computed**: the certificate passes a standalone checker; the surrounding argument has not had a fresh referee.
- **Draft**: worked out by the lead only. Treat it as a claim, not a result.

No human mathematician has refereed anything here.

## Questions from recent papers

| Claim | Statement | Status | Where |
|---|---|---|---|
| C19 | Ochem–Zelinsky (2026) Question 9 has answer yes: x = 47116128896261596331524418282573 is prime and x² + x + 1 = 7³ · 43² · 3416683² · 12353161² · 1401752363863729² is square-full | Lean; PARI primality proof | [results/ochem-zelinsky-q9](results/ochem-zelinsky-q9/) |
| C21 | The refined form of Q9 (x² + x + 1 = P^a Q^b, two primes, a, b ≥ 2) has no solution with x ≤ 10⁹, prime or not | Draft (complete sieve, validated against brute force to 10⁵) | same |
| C20 | Ochem–Zelinsky Question 10: an exact Eisenstein-integer search over p ≡ 1 (mod 3) below 200,003 and p^a ≤ 10⁶⁰ finds no solution with x, y, r prime | Draft | same |
| C39 | Gallardo–Rahavandrainy Conjecture 1.4 holds for all 78,494 primes 7 < p < 10⁶ (they had p < 160); to 10⁷ all but 19 primes done | Draft (one computation; no independent checker yet) | [results/gallardo-rahavandrainy](results/gallardo-rahavandrainy/) |
| C49 | Fletcher–Nielsen–Ochem (2012) open case P = {3, 5, 7}: smallest prime factor not in [13, 10007] except 12 primes (1117, 1297, 1327, 1831, 3307, 4637, 7307, 7547, 8293, 8741, 9103, 9371); the prime 3 not done | Computed | [results/fno-357](results/fno-357/) |

## Equal exponents (Hagis–McDaniel conjecture)

N = p^a ∏ q^(2β): every non-special exponent equal. Write g = 2β + 1.

| Claim | Statement | Status | Where |
|---|---|---|---|
| C4 | β = 38 (g = 77) | Lean + Checked | [results/equal-exponents](results/equal-exponents/) |
| C35 | Every prime g from 7 to 167 (an independent re-proof of Hughes et al. 2026) | Computed | same |
| C23, C25, C26, C28 | g = 181, 191, 193, 197, 199 and 179 | Checked (C23, C28) / Computed | same |
| C30, C32 | g = 211, 229, 233, 239, 241 | Computed | same |
| C47 | g = 277 (β = 138) | Computed | same |
| C18 | g = 173 (β = 86) | Computed | same |
| C12–C15 | Every composite g ≤ 1000 | Computed (38 per-g certificates; g = 361 and 961 need Lemma E) | same |
| — | **Together: every β ≤ 110**, and every β ≤ 499 with g composite. Least open: β = 111 (g = 223) and β = 113 (g = 227) | as above | same |

## Exponent families (every e + 1 divisible by d)

| Claim | Statement | Status | Where |
|---|---|---|---|
| C46 | If 77 \| e + 1 for every non-special e, none of 3, 5, 13, 17, 19 divides N. Hence (Kanold) no odd perfect number has 1001, 1309 or 1463 dividing every e + 1 | Computed (two certificate versions, both pass) | [results/d77-family](results/d77-family/) |
| C40 | If 7 \| e + 1 for all e: 3 ∤ N, 5 and 11 not both, p ≡ 1 (mod 12), ω(N) ≥ 16,000 | Checked | [results/d7-unequal-exponents](results/d7-unequal-exponents/) |
| C41–C43 | Same hypothesis: 7^51918 \| N, explicit high powers of 29, 43, 71, …, all 814 primes ≡ 1 (mod 7) below 47,419 divide N, ω ≥ 51,913, Ω ≥ 432,605, N > 10^3,622,723; 5 and 13 not both | Checked | same |
| C44, C45 | Same hypothesis, pure case (every e + 1 a power of 7) and the general structure theorem | Checked (with fixes applied) | same |
| C31, C36 | Kanold-type bounds: s \| e + 1 for all e gives 7^16008, 11^2012, and s^K for s ≤ 83 | Checked (C31) / Draft (C36) | same |

## Lemmas

| Claim | Statement | Status | Where |
|---|---|---|---|
| C16 | Lemma G′: for prime r = 2β + 1, r divides N (special case of Kanold 1941) | Lean | [results/lemmas](results/lemmas/) |
| C22, C34 | Deep kill: almost every "outside" prime w has p^(w−1) ≡ 1 (mod w^β) | Checked | same |
| C24 | Phantom primes | Checked (gap found and fixed) | same |
| C27 | Hub budget | Checked | same |
| C29 | Z-closure | Checked | same |
| C33 | Balance sheet; corollary N > 10^263,000 when g = 223 | Draft | same |
| C37 | Two-factor theorem | Draft | same |
| C38 | W-cap | Draft | same |

## Rediscoveries

| Claim | Statement | Status | Where |
|---|---|---|---|
| C48 | With every non-special exponent 2 or 4, no prime in [101, 2·10⁵) is the smallest prime factor. Already known: Fletcher–Nielsen–Ochem (2012) proved > 10⁸ | Computed | [results/fno-exponents-2-4](results/fno-exponents-2-4/) |

## Tried and abandoned

The ledger keeps every dead end with the reason (D1–D8), so nobody repeats them. Among them:

- **A 53rd Mersenne prime.** A 50 % chance needs about 2.3 million tests of 150-million-bit numbers. The last
  discovery reportedly took about USD 2 million of cloud GPU time.
- **Infinitely many Mersenne primes.** No credible approach.
- **The forced-prime method for general odd perfect numbers.** It needs a prime of known exponent and a cyclotomic
  factor dividing every σ(q^e). Free exponents give neither.
- **Several d = 7 ideas** (balance identities, the largest prime, sieves, congruences): each recorded with why it
  fails.
