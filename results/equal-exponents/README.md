# Equal exponents (Hagis–McDaniel): every β ≤ 110, and more

**Status:** β = 38 in Lean and refereed (C4). Everything else: certificates pass standalone checkers (Computed),
with the main lemmas refereed (see [lemmas](../lemmas/)). Checked 7–8 December 2026.

## Statement

Write an odd perfect number in Euler's form N = p^a · q₁^(2β₁) ⋯ q_k^(2β_k) with p ≡ a ≡ 1 (mod 4). Hagis and
McDaniel conjectured (1975) that the βᵢ cannot all be equal. Write g = 2β + 1, so every non-special prime appears
to the power g − 1.

**Settled here, together with the older results below:** every β ≤ 110; β = 114, 116, 119, 120 and 138; every
β ≤ 499 with g composite. The least open cases are β = 111 (g = 223) and β = 113 (g = 227).

| g = 2β + 1 | Status | Source |
|---|---|---|
| divisible by 3 | settled | McDaniel 1970 |
| divisible by 5 | settled | Fletcher, Nielsen and Ochem 2012 |
| composite, ≤ 1000, coprime to 15 | settled | `families/`, `composite/` (β = 38 also in Lean) |
| prime 7 to 167 | settled | Hughes et al. 2026; independently re-proved here (`prime/`) |
| prime 173 to 241, except 223 and 227 | settled | `prime/` |
| prime 277 (β = 138) | settled | `prime/prime_277_root_deep.json` |
| prime 223, 227 | open | Φ_r(r) has no findable factors; partial data in `data/` |
| other primes ≥ 251 | open | 251–293 partly searched, then stopped |

## How the prime cases work

1. **Root.** r = 2β + 1 divides N (Lemma G′, proved in Lean) and r ≠ p, so at most 2β primes of N are
   ≡ 1 (mod r): each adds one factor r to σ(N) = 2N.
2. **Forced primes.** If q divides N, every prime factor of Φ_r(q) = σ(q^(2β)) divides N. Following these from r
   (sieving primes below 10⁸, ECM beyond) gives a graph of forced primes, all ≡ 1 (mod r).
3. **The special prime.** Lemma D ("deep kill") shows p cannot sit at any explicit vertex, so all of them divide N.
4. **Counting.** Found primes plus phantom primes exceed 2β: contradiction.
5. **Dead roots.** When Φ_r(r) resists factoring, a certified hub elsewhere, its backward closure and the
   abundancy σ(N)/N = 2 finish the job (g = 179). For 223 and 227 this has not worked yet.

Composite g use the same idea with two or more cyclotomic factors, a robust count over every placement of p
(dominator trees), and Lemma E for the few placements that survive. Proofs: [notes/prime_case.md](../../notes/prime_case.md),
[notes/proofs.md](../../notes/proofs.md), [notes/family_proof.md](../../notes/family_proof.md),
[notes/composite_results.md](../../notes/composite_results.md), [notes/T1_proof.md](../../notes/T1_proof.md)
and [notes/beta38_proof.md](../../notes/beta38_proof.md).

## How to check

Prime cases (Python 3 only, about 30 seconds for all files):

    python3 checkers/verify_prime_deep.py certificates/equal-exponents/prime/*.json

Composite cases, β = 38 and the families (PARI via `pip install cypari2`, or python-flint, for a few primes above
3.3·10²⁴; a few minutes):

    python3 checkers/verify_opn_certificates.py certificates/equal-exponents/beta38/*.json \
        certificates/equal-exponents/families/*.json certificates/equal-exponents/composite/*.json

Lean (Lean 4 + Mathlib): `lake env lean lean/OPN76.lean` (β = 38) and `lean/OPNPrimeDiv.lean` (Lemma G′).

Transcripts of the runs are in `certificates/equal-exponents/transcripts/`.

## Caveats

- Prime g from 7 to 167 were first posted by Hughes et al. (2026, AI-assisted, with Lean). The re-proof here is
  independent, but it is a re-proof.
- Pushing β higher has no known consumer: every paper we found repeats the list of excluded β as background
  ([docs/literature.md](../../docs/literature.md)). The lemmas are the more reusable part.
- β = 111 and 113 need a new idea for the dead root, or much better factoring of Φ_223(223) and Φ_227(227).
