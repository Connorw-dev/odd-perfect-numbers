# Exponent families coprime to 15: d = 77, and 1001, 1309, 1463

**Status:** Computed. Two certificate versions both pass a standalone checker; the argument extends the refereed
Theorem A of the d = 7 work (C41). Claim C46. 8 December 2026. No fresh referee has read this note yet.

## Statement

Write an odd perfect number as N = p^a ∏ q^(e_q) (Euler form) and γ_q = e_q + 1. Call d *settled* if no odd perfect
number has d | γ_q for every non-special q.

**Theorem.** If 77 | γ_q for every non-special q, then none of 3, 5, 13, 17, 19 divides N.

**Corollary.** 1001 = 7·11·13, 1309 = 7·11·17 and 1463 = 7·11·19 are settled. In particular the Hagis–McDaniel
conjecture holds for every β ≡ 500 (mod 1001), β ≡ 654 (mod 1309) and β ≡ 731 (mod 1463).

The corollary follows from Kanold's theorem (if d | γ_q for every q then d⁴ | N): 13, 17 or 19 would divide N.

## Why it matters

Settled before: 3 (McDaniel 1970), 5 (Fletcher–Nielsen–Ochem 2012), 35 (Hagis–McDaniel 1975) and 65
(Evans–Pearlman 2007), so every settled d was divisible by 3 or 5. As far as we could find (Evans–Pearlman's list,
Brown 2015, FNO 2012), no d coprime to 15 had been settled. The entries for 3 and 5 also give a proof of
Evans–Pearlman's (1.5) and (1.7) for this family, which they stated without printed proof.

## How it was proved

Kanold puts 7 and 11 in N, and both are ≡ 3 (mod 4), so neither is the special prime. For every non-special q,
both Φ₇(q) and Φ₁₁(q) divide σ(q^e_q), so their prime factors divide N. Following these from 7 and 11 gives a graph
of forced primes. For every possible position of the special prime p (a dominator-tree computation), the forced
primes alone have abundancy at least A_min, with every exponent ≥ 76. One more small prime pushes σ(N)/N past 2.

| version | primes | edges | A(p not in graph) | A_min (worst placement) |
|---|---|---|---|---|
| v1 | 58,709 | 233,964 | 1.90555 | 1.90328 (p = 29) |
| v2 | 83,602 | 301,880 | 1.91969 | 1.91741 (p = 29) |

Lower bounds on σ(N)/N if the small prime s divides N (v2; any value above 2 is a contradiction):

| s | s non-special | s = p |
|---|---|---|
| 3 | 2.876 | — |
| 5 | 2.397 | 2.304 |
| 13 | 2.077 | 2.067 |
| 17 | 2.037 | 2.033 |
| 19 | 2.024 | — |
| 31 | 1.981 (not excluded) | — |

Full proof: [notes/d77_family.md](../../notes/d77_family.md).

## How to check

    python3 checkers/verify_family_multi.py certificates/d77-family/graph_77_v2.json --D 7,11 \
        --free 3,5,13,17,19,31,37,41,47,53,59,61,73,79,83,97

About 15 seconds. It re-proves every vertex prime (deterministic Miller–Rabin below 3.3·10²⁴; every vertex here is
below 10²⁴), checks every edge by evaluating Φ₇(q) and Φ₁₁(q) mod ℓ, checks reachability, takes the minimum over all
placements of p with a dominator tree, and computes every product at 40 significant digits. Expected output:
`certificates/d77-family/verify_v2_dom.txt`. With `--bfs` it also recomputes all 41,743 placements by plain search
(several hours): 0 mismatches, transcript `verify_v2_bfs.txt`.

## Caveats and next steps

- The next free prime, 31, needs A_min above 1.9355; v2 gives 1.9174. A deeper sieve would exclude 31 and settle
  77·31 = 2387.
- Other products of two primes ≡ 3 (mod 4) might fall the same way. Not attempted; the 19-family is weak (see
  dead end D2 in the ledger).
