# Lemma D (the deep kill): the special prime is a high-order Wieferich prime

Setting: N = p^a · ∏_{q∈S} q^(2β) is an odd perfect number, r = 2β + 1 is prime, p ≡ a ≡ 1 (mod 4), p ∉ S.
Write m² = ∏_{q∈S} q^(2β), so σ(N) = σ(p^a)·σ(m²) and σ(m²) = ∏_{q∈S} Φ_r(q).

Known facts used: (F1) every prime factor of Φ_r(q) is r or ≡ 1 (mod r); (LTE) for an odd prime w with
w | x − 1, v_w(x^n − 1) = v_w(x − 1) + v_w(n); (Z) Bang–Zsigmondy: for p odd, p ≥ 5, and each d ≥ 2, Φ_d(p) has a
prime ℓ_d with ord_{ℓ_d}(p) = d (the case d = 2 needs p + 1 not a power of 2, true as p + 1 ≡ 2 mod 4); (Y) Yamada
(Colloq. Math. 156 (2019), arXiv:1706.09341, Thm 1.1): |S| ≤ 2β² + 8β + 2. Also p ≡ 1 (mod r): v_p(σ(m²)) = a ≥ 1,
so p divides some Φ_r(q), and p ≠ r (Hughes, Theorem 1).

Let T = {q ∈ S : q ≡ 1 (mod r)} and W = S \ ({r} ∪ T). By Lemma G′ (r | N, Lean-checked) and p ≠ r, r ∈ S, so
v_r(2N) = 2β; each t ∈ T puts exactly one factor r into σ(m²), so |T| ≤ 2β.

## Lemma D

For w ∈ W let e_w = v_w(p^(w−1) − 1) if w ∤ p − 1, and e_w = 0 if w | p − 1.
Then e_w ≥ β for every w ∈ W except at most one.

Proof.
1. w^(2β) ‖ σ(p^a). By (F1) w divides no Φ_r(q), so v_w(σ(p^a)) = v_w(2N) = 2β.
2. v_w(a + 1) = 2β − e_w. If w | p − 1, (LTE) gives v_w(σ(p^a)) = v_w(a + 1). Otherwise d = ord_w(p) ≥ 2 and
   d | w − 1; w | σ(p^a) forces d | a + 1, and v_w(σ(p^a)) = v_w(p^d − 1) + v_w((a + 1)/d) = e_w + v_w(a + 1),
   using v_w(p^(w−1) − 1) = v_w(p^d − 1) (LTE, w ∤ (w − 1)/d) and w ∤ d.
3. By (Z), each divisor d ≥ 2 of a + 1 gives a prime ℓ_d with ord_{ℓ_d}(p) = d, so the ℓ_d are distinct (the order
   determines d), odd (ord_2(p) = 1) and ≠ p; ℓ_d | Φ_d(p) | σ(p^a) | 2N, so ℓ_d ∈ S and
   τ(a + 1) − 1 ≤ |S| ≤ 2β² + 8β + 2 by (Y). As a + 1 ≡ 2 (mod 4),
   τ(a + 1) ≥ 2 ∏_{w∈W} (v_w(a + 1) + 1) = 2 ∏_{w∈W} (2β + 1 − e_w).
4. Two elements of W with e_w ≤ β − 1 would give τ(a + 1) ≥ 2(β + 2)² = 2β² + 8β + 8. Contradiction. ∎

The same count shows more: at most about log₂(β² + 4β) elements of W divide a + 1, so all but a handful of W
satisfy w^(2β) | p^(w−1) − 1 exactly.

## Corollary D′ (testing a candidate special prime)

Let x be a prime, x ≡ 1 (mod 4r). Put Y = 2β² + 8β + 2, let Π(B0, Y) be the product of q/(q − 1) over the Y
smallest primes q ≥ B0, and B_T(r) the product of t/(t − 1) over the 2β smallest primes t ≡ 1 (mod r). If

  (a) no prime w < B0 with w ≠ r, w ≢ 1 (mod r) has x^(w−1) ≡ 1 (mod w^β), and
  (b) (3/2) · Π(B0, Y) · x/(x − 1) · r/(r − 1) · B_T(r) < 2,

then p ≠ x.

Proof. Suppose p = x. By (a) every w ∈ W below B0 has e_w < β (if w | x − 1 then e_w = 0), so by Lemma D at most
one element of W lies below B0, and it contributes at most 3/2 to ∏_{w∈W} w/(w − 1); the rest are at most Y primes
≥ B0. With |T| ≤ 2β, σ(N)/N < x/(x − 1) · r/(r − 1) · B_T(r) · (3/2) Π(B0, Y) < 2 by (b). Contradiction. ∎

With B0 = 50,000 the left side of (b) is at most 1.735 (r = 173), 1.742 (179), 1.741 (181), 1.755 (191),
1.757 (193), 1.757 (197): its values at the least admissible x, the least prime ≡ 1 (mod 4r). Condition (a) is a
few thousand modular powers per candidate; a "random" prime x violates it with probability about Σ_w w^(1−β), i.e.
never in practice. As written, (a) also tests primes w dividing x − 1, which Lemma D already counts as exceptions;
that only makes the test stricter than needed. (The checkers start at w = 3 and skip w = x.)

## What it changes

In a forced-prime certificate for prime r the special prime can sit at any vertex ≡ 1 (mod 4), and earlier
certificates needed a dominator-tree analysis (and Lemma E patches) to survive every placement. Corollary D′ removes
every vertex on which (a) has been verified, which in practice is every vertex. What remains is the case "p is not in the graph", in which every reachable
vertex is in S. So a certificate only needs 2β + 1 reachable primes ≡ 1 (mod r): no robustness, no patches.

## β = 90 (r = 181) closed

certs/prime_181_deep.json: the forced-prime graph from 181 built earlier (200 expansions, 292 primes). The plain
Python checker certs/verify_prime_deep.py (no PARI, deterministic Miller–Rabin below 3.3·10^24, primes it cannot
prove left out together with everything reachable only through them) finds 284 reachable primes ≡ 1 (mod 181)
against the 181 needed, 131 candidate placements of p, all 131 satisfying condition (a), and the bound (b) = 1.741.
181 ∈ S by Lemma G′ and p ≠ 181 (Hughes' Theorem 1, or Lemma P′ with t = 7 | 182). So |T| ≥ 284 > 180. Contradiction.

Status: Lemma D and Corollary D′ accepted by a fresh referee (Claude Fable 5.2, max effort): no critical issues, no
gaps, six minor wording points, all fixed above. The referee recomputed (b) for r = 181 exactly (1.741216672) and
tested the valuation formula of step 2 on 1.4 million triples (p, a, w) and the divisor inequality of step 3 on 7,685
pairs with no failure; it notes that the proof uses Yamada's bound with a margin of 5. Novelty not checked against
the literature: the τ-count with Zsigmondy is classical (Yamada's bound uses that kind of argument); the use as a
per-candidate test for p looks new to us.
