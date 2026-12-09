# Prime g = r: two lemmas that reduce it to a forced-prime certificate

Setting: N = p^a · prod_{q in S} q^(r-1) is an odd perfect number, r = 2β + 1 prime, p prime, p ≡ a ≡ 1 (mod 4),
p not in S. Then σ(q^(r-1)) = Φ_r(q) for every q in S, and σ(N) = σ(p^a) · prod_{q in S} Φ_r(q) = 2N.

Standard facts used.
(F1) If ℓ is a prime dividing Φ_r(q) and ℓ ≠ r, then ord_ℓ(q) = r, so ℓ ≡ 1 (mod r). And r | Φ_r(q) iff q ≡ 1 (mod r),
     in which case r ‖ Φ_r(q).
(LTE) For an odd prime ℓ with ℓ | x − 1: v_ℓ(x^n − 1) = v_ℓ(x − 1) + v_ℓ(n).
(Z) Bang–Zsigmondy: for an odd prime p and d ≥ 2, p^d − 1 has a prime divisor ℓ_d with ord_{ℓ_d}(p) = d, except
    d = 2 with p + 1 a power of 2 (impossible here: p + 1 ≡ 2 (mod 4) and p + 1 ≥ 6). Different d give different ℓ_d.
    If d | a + 1 then ℓ_d | Φ_d(p) | σ(p^a), and ℓ_d is odd.

## Lemma G′. r divides N.

Suppose not.

1. Every prime factor of Φ_r(q), q in S, is p. A prime ℓ | Φ_r(q) divides 2N and is odd (Φ_r(q) is a sum of r odd
   terms). ℓ ≠ r because r ∤ N, so ℓ ≡ 1 (mod r) by (F1). If ℓ were in S, then Φ_r(ℓ) | 2N and Φ_r(ℓ) ≡ r ≡ 0
   (mod r), so r | N. Hence ℓ = p, and Φ_r(q) = p^(e_q) with e_q ≥ 1.
2. Comparing p-parts in σ(p^a) · p^(Σ e_q) = 2 p^a prod q^(r-1) (p ∤ σ(p^a)): σ(p^a) = 2 · prod_{q in S} q^(r-1).
3. Fix q in S. p^(e_q) − 1 = Φ_r(q) − 1 = q(1 + q + … + q^(r−2)) and the bracket is ≡ 1 (mod q), so
   v_q(p^(e_q) − 1) = 1. With d = ord_q(p) (so d | e_q, d | q − 1), (LTE) gives v_q(p^d − 1) = 1.
4. From step 2, v_q(σ(p^a)) = r − 1 = 2β.
   If d = 1: v_q(σ(p^a)) = v_q(p^(a+1) − 1) − v_q(p − 1) = v_q(a + 1), so v_q(a + 1) = 2β.
   If d > 1: q | σ(p^a) forces d | a + 1, and v_q(σ(p^a)) = v_q(p^d − 1) + v_q((a+1)/d) = 1 + v_q(a + 1), so
   v_q(a + 1) = 2β − 1.
   Either way v_q(a + 1) ≥ 2β − 1 ≥ 1 for every q in S.
5. a + 1 is even and divisible by prod_{q in S} q^(2β−1), so τ(a + 1) ≥ 2 (2β)^|S|.
6. By (Z) and step 2, each divisor d ≥ 2 of a + 1 gives a distinct odd prime ℓ_d | σ(p^a) = 2 prod q^(r−1), so
   ℓ_d is in S and |S| ≥ τ(a + 1) − 1 ≥ 2(2β)^|S| − 1 > |S|. Contradiction. ∎

So r is in S or r = p.

## Lemma P′. If r ≡ 1 (mod 4) and some odd prime t | r + 1 has t^(2β − v_t(r+1)) > 2β² + 8β + 3, then p ≠ r.

Uses Yamada's bound (T. Yamada, "A new upper bound for odd perfect numbers of a special form", arXiv:1706.09341,
Theorem 1.1): if all non-special exponents equal 2β, then |S| ≤ 2β² + 8β + 2.

Prior use of the same step: Gallardo and Rahavandrainy (Aportaciones Mat. Investigación 20 (2011) 109–115;
arXiv:2304.04109, Theorem 1.1) rule out the special prime p = 5 for equal exponents by computing the exact power
of 3 in σ(5^α) (Pomerance's valuation lemma, which gives v_3(α + 1) = 2β − 1) and comparing with Yamada's bound
on the number of primes. Lemma P′ uses the same valuation step for p = r and counts primes differently
(primitive divisors of r^d − 1 instead of primes ≡ 1 mod 5).

Suppose p = r.
1. a = |T| where T = {q in S : q ≡ 1 (mod r)}: v_r(2N) = a, v_r(σ(r^a)) = 0, and v_r(Φ_r(q)) = 1 if q ≡ 1 (mod r),
   else 0 (F1). So a = |T| ≤ |S| ≤ 2β² + 8β + 2.
2. t is in S by Lemma E (a + 1 even, so r + 1 | σ(r^a)). t < r + 1 and t ≤ (r + 1)/2, so t ≢ 1 (mod r) and t ≠ r;
   by (F1) t divides no Φ_r(q). Hence v_t(σ(r^a)) = v_t(2N) = 2β.
3. ord_t(r) = 2 (t | r + 1, t odd, so t ∤ r − 1), and a + 1 is even, so by (LTE)
   v_t(σ(r^a)) = v_t(r^2 − 1) + v_t((a + 1)/2) = v_t(r + 1) + v_t(a + 1). Hence v_t(a + 1) = 2β − v_t(r + 1) and
   a + 1 ≥ t^(2β − v_t(r+1)) > 2β² + 8β + 3, contradicting step 1. ∎

For r = 173 (β = 86): 174 = 2 · 3 · 29, t = 3 gives 3^171 > 15485. So 173 is in S.

## Consequence for prime r = 173

173 is in S, and |T_173| = 172 − v_173(σ(p^a)) ≤ 172 (Lemma C with v_r(r) = 1). Every prime ℓ ≠ 173 dividing
Φ_173(q), q in S, is ≡ 1 (mod 173) and lies in S ∪ {p}. A forced-prime graph rooted at 173 whose reachable set,
for every placement of p (a vertex ≡ 1 (mod 4), or none), still holds 173 primes ≡ 1 (mod 173), rules out β = 86.
Branches can also be closed with Lemma E (p = x fixed: odd primes of x + 1 are roots). Also p ≡ 1 (mod 173),
since a = Σ_q v_p(Φ_173(q)) ≥ 1 and p ≠ 173.

Status: proofs checked by the lead only; not refereed. Lemma P′ rests on Yamada's published bound.
