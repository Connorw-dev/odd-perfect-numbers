# The phantom-prime lemma (counting forced primes that have not been factored out)

Setting: N = p^a · ∏_{q∈S} q^(2β) is an odd perfect number, r = 2β + 1 is prime, p ≡ a ≡ 1 (mod 4), p ∉ S, and
T = {q ∈ S : q ≡ 1 (mod r)}. Known: |T| ≤ 2β (r | N by Lemma G′ and p ≠ r, automatic for r ≡ 3 (mod 4) and by Lemma P′ or
Hughes' Theorem 1 for r ≡ 1 (mod 4), so r ∈ S and v_r(N) = 2β; each t ∈ T contributes exactly one factor r to σ(N)). Every prime factor of Φ_r(q) is r or ≡ 1 (mod r) (F1).

## Lemma (phantom primes)

Let V be a finite set of primes with V ⊆ S (every element is a non-special prime of N). For q ∈ V let C_q be
Φ_r(q) with every factor r and every factor from V removed (C_q = Φ_r(q) / (r^{v_r} · ∏_{v∈V} v^{v_v(Φ_r(q))})).
Let A ⊆ V be any subset such that C_q > 1 for q ∈ A and gcd(C_q, C_q') = 1 for distinct q, q' ∈ A. Then

    |T| ≥ |V ∩ T| + max(|A| − 1, 0).

Proof. For q ∈ A pick a prime ℓ_q | C_q. Then ℓ_q | Φ_r(q) = σ(q^(2β)), which divides σ(N) = 2N; Φ_r(q) is odd
(a sum of r odd terms), so ℓ_q is an odd prime factor of N, hence ℓ_q ∈ S ∪ {p}. Since ℓ_q ≠ r (removed), F1 gives
ℓ_q ≡ 1 (mod r), so ℓ_q ∈ T ∪ {p}. Since all of V was removed, ℓ_q ∉ V. For distinct q, q' ∈ A, ℓ_q ≠ ℓ_q' because
C_q and C_q' are coprime. So {ℓ_q : q ∈ A} is a set of |A| primes in T ∪ {p}, disjoint from V. At most one of them
is p, so T contains at least |A| − 1 of them, plus the |V ∩ T| elements of V that lie in T. ∎

## Use in certificates

V is the reach of the roots in the forced-prime graph, roots included (roots are in S: r by the line above, a
branch prime u0 by hypothesis; all other vertices by forcing, with p excluded from every vertex by
the deep-kill lemma, Corollary D′). A is built greedily: in increasing order of q, accept q if C_q > 1 and C_q is
coprime to the product of the C's accepted so far. The certificate closes when |V ∩ T| + |A| − 1 ≥ 2β + 1.
Checker: certs/verify_prime_deep.py, step (3′), recomputes every C_q from scratch with Python integers.

Since Φ_r(q) has thousands of digits and only its small prime factors are ever found, almost every forced vertex
contributes to A, so the count roughly doubles.

Remark. The proof does not use that ℓ_q is the smallest factor or that C_q is squarefree; a C_q that is a prime
power still contributes one prime. A refinement (not used): a composite C_q that is not a perfect power contributes
two.

## Review

Referee (Claude Fable 5.2, high effort, fresh context): the lemma and the checker's step (3′) are correct; one GAP in
the checker (root mode did not insist that the roots are [r], so V ⊆ S was not enforced) and three minor points.
Fixed: root mode now asserts roots == [r]; the checker also verifies Lemma P′'s condition for r ≡ 1 (mod 4); the count
uses max(|A| − 1, 0); this note says that the roots belong to V and why they lie in S. The referee also tested C_q
against full factorisations on 120 random vertex sets (r = 3, 5, 7) and a toy certificate, with no discrepancy.
