# Exponent families coprime to 15: d = 77, and d = 1001, 1309, 1463 (8 December 2026)

Write N = p^a ∏_{q∈S} q^{e_q} for an odd perfect number (p ≡ a ≡ 1 mod 4, every e_q even) and γ_q = e_q + 1.
Say d is *settled* if no odd perfect number has d | γ_q for every q ∈ S.

**Before this note:**
- 3 is settled (McDaniel 1970).
- 35 is settled (Hagis and McDaniel 1975).
- 65 is settled (Evans and Pearlman 2007).
- 5 is settled (Fletcher, Nielsen and Ochem 2012; Brown 2015), so every multiple of 3 or 5 is settled.

Evans and Pearlman wrote in 2007 that no prime d > 3 was settled, and that among products of two primes > 3 only 35 and 65 were. As far as we have checked (their list, Brown 2015, FNO 2012), no d coprime to 15 has been settled since. They also stated, without printed proof, (1.7): if 5 | N then 77 cannot divide every γ_q.

## Theorem

**Theorem.** If 77 | γ_q for every q ∈ S, then none of 3, 5, 13, 17, 19 divides N.

**Corollary.** 1001 = 7·11·13, 1309 = 7·11·17 and 1463 = 7·11·19 are settled. Equal exponents are the special case where all γ_q = 2β + 1 are equal, so the Hagis–McDaniel conjecture holds for every β ≡ 500 (mod 1001), β ≡ 654 (mod 1309) and β ≡ 731 (mod 1463).

*Proof of the corollary.* Kanold's theorem (Evans and Pearlman's (1.10)) says that if d | γ_q for every q, then d^4 | N. With d = 13, 17 or 19, that prime divides N, which the theorem forbids. ∎

## Proof of the theorem

1. **Roots.** Kanold gives 7^4 | N and 11^4 | N. Both 7 and 11 are ≡ 3 (mod 4), so neither is p, and so 7, 11 ∈ S.
2. **Edges.** For q ∈ S, 7 | γ_q and 11 | γ_q. So Φ_7(q) and Φ_11(q) both divide σ(q^{e_q}), which divides 2N.
3. **Certificate.** The certificate is a graph V of 58,709 primes, all < 10^24, with roots 7 and 11. Each edge q → ℓ has ℓ prime, ℓ ∉ {7, 11}, and ℓ | Φ_7(q) or ℓ | Φ_11(q).
   - Its 7-edges are certificate C1 of the d = 7 work (C42). C1 is closed under Φ_7-factors below 10^8.
   - Its 11-edges are every prime ℓ ≡ 1 (mod 22) below 10^6 with ℓ | Φ_11(q), for every vertex q. The 5,506 primes this adds were closed in the same way, under Φ_7 and Φ_11 factors below 10^6.
4. **Placements of p.** A placement x is either ∅ (p ∉ V) or a vertex x ≡ 1 (mod 4). Let R_x be the set of vertices reachable from {7, 11} along paths avoiding x. Then R_x ⊂ S, by the induction in Theorem A (C41): an edge target from a vertex of S divides 2N, is odd, and is not p.
5. **Abundancy bound.** Every exponent e_q is ≥ 76, so σ(q^{e_q})/q^{e_q} ≥ h(q) := σ(q^{76})/q^{76}. Hence σ(N)/N ≥ A(x) := ∏_{v∈R_x} h(v) · (x+1)/x, where the factor for p is omitted when x = ∅.
6. **Computed values.** A(∅) = 1.90555082, and min_x A(x) = A_min = 1.90328482 at x = 29.
7. **Small primes.** Each s ∈ {3, 5, 13, 17, 19} is ≢ 0, 1 (mod 7) and (mod 11), so it is not a vertex.
   - If s ∈ S, then σ(N)/N ≥ A_min · h(s).
   - If s = p (possible only for s ≡ 1 mod 4), the placement is ∅, and σ(N)/N ≥ A(∅)(s + 1)/s.

| s | s ∈ S | s = p |
|---|---|---|
| 3 | 2.85493 | — |
| 5 | 2.37911 | 2.28666 |
| 13 | 2.06189 | 2.05213 |
| 17 | 2.02224 | 2.01764 |
| 19 | 2.00902 | — |

Every entry is > 2, which contradicts σ(N) = 2N. ∎

The entries for 3 and 5 reprove Evans and Pearlman's (1.5) and (1.7) for this family.

## Checks

- **Certificate:** `d77/graph_77_v1.json` on the linked computer.
- **Checker:** `checkers/verify_family_multi.py` (sha256 f2fbafaec8f8254f7e2b7f92da65e1c78fb6c47e3207ef9a3b4c6f37bbe25775). It is new code that shares nothing with the search. It checks:
  - every vertex prime, by deterministic Miller–Rabin;
  - every edge, by evaluating Φ_7(q) and Φ_11(q) mod ℓ;
  - reachability from the roots;
  - the minimum over all 30,000 placements, through a dominator tree;
  - every product, at 40 significant digits.
- **Output:**
  - vertices 58,709, all prime;
  - edges 233,964, none bad;
  - all vertices reachable;
  - A(none) = 1.90555082402, A_min = 1.90328482004 at x = 29;
  - 3, 5, 13, 17, 19 excluded;
  - 31, 37, 41, 47, 53 not excluded.
- **Still to do:**
  - the plain-search cross-check over every placement (`--bfs`);
  - a fresh referee for this note.

## What it does not do

The full d = 77 case stays open. The forced part gives 1.9033, so the remaining 5.1 % must come from primes outside the certificate. The scenarios are the same three that block d = 7:
- primes ≡ 1 (mod 7 or 11) beyond the forced set;
- free primes fed by σ(p^a);
- free primes fed by the parts of the exponents coprime to 77.

To exceed 2 with forced primes alone, the primes ≡ 1 (mod 7) and (mod 11) would have to be essentially complete up to about 5·10^6. With every such prime below X:

| X | primes ≡ 1 (mod 7), with 7/6 | primes ≡ 1 (mod 11), with 11/10 | product |
|---|---|---|---|
| 10^5 | 1.4558 | 1.2759 | 1.857 |
| 10^6 | 1.5006 | 1.2995 | 1.950 |
| 10^7 | 1.5396 | 1.3196 | 2.032 |
| 10^8 | 1.5743 | 1.3374 | 2.105 |

No two-prime d coprime to 15 can be reached this way except 77. For 7·13 the product stays below 1.967 even with every prime below 10^8.
