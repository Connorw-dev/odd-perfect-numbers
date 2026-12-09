# The Z-closure lemma (prime r with a dead root)

Setting as in notes/deep_kill.md and notes/hub_budget.md: N = p^a · ∏_{q∈S} q^(2β) odd perfect, r = 2β + 1 prime,
p ≡ a ≡ 1 (mod 4), p ∉ S, T = {q ∈ S : q ≡ 1 mod r}, |T| ≤ 2β, W = S ∖ ({r} ∪ T), |S| ≤ Y = 2β² + 8β + 2
(Yamada), and R = 2 / (pmin/(pmin−1) · r/(r−1) · B_T(r)) with ∏_{w∈W} w/(w−1) > R (inequality (A)).

p ≡ 1 (mod r): p^a divides ∏_{q∈S} Φ_r(q) (since 2N = σ(p^a) ∏ Φ_r(q) and p ∤ σ(p^a)), every prime factor of a
Φ_r(q) is r or ≡ 1 (mod r), and p ≠ r. For r ≡ 3 (mod 4) that is automatic (p ≡ 1 mod 4); for r ≡ 1 (mod 4) the
lemma depends on Lemma P′ (notes/prime_case.md; the checker verifies its condition) or on Hughes' Theorem 1.

## Lemma

Call a prime x **not-p** if x ≢ 1 (mod r), or x ≡ 3 (mod 4), or x ≥ pmin passes the deep-kill test (no prime
w < B0, w ≠ r, w ≢ 1 mod r, w ≠ x, with x^(w−1) ≡ 1 mod w^β; Corollary D′, which also needs the deep-kill bound
3/2 · Π(B0, Y) · pmin/(pmin−1) · r/(r−1) · B_T(r) < 2). Not-p primes are not p.

Let h (the hub) be a not-p prime ≡ 1 (mod r) whose forced reach V(h), with every vertex ≡ 1 (mod 4) other than h
passing the deep-kill test, satisfies |V(h) ∩ (1 mod r)| + max(|A| − 1, 0) ≥ 2β + 1 (phantom lemma, A the accepted
cofactors). Let Z be the least set containing h and every not-p prime z such that Φ_r(z) has a prime factor in Z.

Then no element of Z lies in S ∪ {p}. Consequently no prime q ∈ S has a prime factor of Φ_r(q) in Z, and W contains
no odd prime u with z | Φ_r(u) for some z ∈ Z.

Proof. h ∉ S: otherwise V(h) ⊆ S (each vertex reached is p or in S, and none is p by the deep kill), and the
phantom lemma gives |T| ≥ 2β + 1. h ≠ p since h is not-p. Now let z join Z through z′ ∈ Z with z′ | Φ_r(z), where
z′ ∉ S ∪ {p} already. If z ∈ S, then Φ_r(z) = σ(z^(2β)) divides σ(N) = 2N, so the odd prime z′ divides N and lies
in S or equals p, a contradiction. So z ∉ S, and z ≠ p since z is not-p. Induction along the order in which
elements join Z proves the first claim. For q ∈ S, every prime factor of Φ_r(q) divides 2N and so lies in S ∪ {p};
none is in Z. The last claim is the case q = u ∈ W. ∎

## Residue classes

For z ≡ 1 (mod r) prime and u a prime ≠ z: z | Φ_r(u) iff u has order r mod z, iff u mod z is one of the r − 1
nontrivial r-th roots of unity mod z (the powers b, b², …, b^(r−1) of any b = a^((z−1)/r) ≠ 1). So each z ∈ Z
removes a set of primes of density (r − 1)/(z − 1) from every range, independently (CRT) of the other members of Z.
Small members of Z are worth most: z = 2r + 1 removes half of all primes.

## The bound

W lies inside the candidates (odd primes u ≠ r, u ≢ 1 mod r) not removed, and |W| ≤ Y. So

  ∏_{w∈W} w/(w−1) ≤ ∏ over the Y least candidates left of u/(u−1),

and if the right side is ≤ R, (A) fails: no odd perfect number has this shape. The checker
(certs/verify_prime_deep.py, mode "zset") rebuilds Z from the certificate's adjacency list (every edge re-verified
as before), removes candidates in Z and the residue classes of every z ∈ Z below zmax (marking u ≡ b^k mod z by
arithmetic progressions up to its 5·10⁶ sieve), and multiplies over the Y least candidates left. The primes above
the sieve are larger than all of these, so the Y least candidates of the full set are the ones used.

## Relation to the earlier modes

Good/dead (notes/hub_budget.md) asked that every vertex ≡ 1 (mod 4) of the whole reach of {r, u} pass the deep kill;
the Z-closure only needs the vertices on one path from u to the hub to be not-p, and it does not need r ∈ S. It
also removes primes above the classified range X, through the residue classes of the small members of Z, which the
good/dead bound left as an unrestricted tail. A member z of Z gives the same constraint as a budget hub with budget 0.

## Checks

β = 89 (r = 179): certificate `certificates/prime/prime_179_zset.json` in the data archive (sha256
9915ed02b893918176b863a863a854140f28619416d5fe3a31207c51e3761df7), built from the adjacency of
`prime_179_goodset.json` with hub 1433 alone (no budget hub). Checker v3 (`checkers/verify_prime_deep.py`, sha256
fd5032a9b60cc506c0d71a2990a756c66cc84b1fdf495dedf42e1ba312fe00fa) prints: hub reach 182 primes, T-count 363 ≥ 179,
nothing flagged; |Z| = 652; 218 class primes below 10⁸; 128,097 of the 346,519 candidates below 5·10⁶ removed; the
primes below 1000 left are 7, 59, 61, 67, 73, 103, 127, 151, …; W bound 1.94250 ≤ R = 1.97503; deep-kill bound
1.74208 < 2 → OK. So β = 89 closes a second, independent way. The v3 transcript of all 47 prime certificates
(47 OK, 31 s) is `results/verify_prime_all_output_v3.txt`.

## Status

Refereed by a fresh AI agent on 7 December 2026: accept, no critical errors, no gaps, six minor points. Four were in
the checker and are fixed in v3: a Lucas–Pratt entry with a negative exponent let a composite pass as prime (no
certificate here uses one), validation relied on `assert` (so `python3 -O` skipped it), the mod w² prefilter of the
deep kill is valid only for β ≥ 2, and "(<2)" was printed whatever the comparison gave. Two were in this note and are
fixed above (the archived certificate and its hash; the dependence on Lemma P′ or Hughes for r ≡ 1 mod 4). With v3,
the 46 certificates checked before give the same output lines as before, and a planted false edge fails under
`python3 -O`. The referee's own implementation of the zset mode (sympy primality, no prefilter, fixpoint closure,
brute-force residue classes) agreed with the checker on r = 11 (hub 89, OK), on a fresh r = 179 graph (FAIL, as
expected) and on 36 random certificates, and the checker rejected seven planted errors. In a graph built only from
sieving below 2³¹ and 40-bit ECM, hub 1433 reaches just 6 primes, so the r = 179 result rests on the deeper factors
recorded in the certificate, each of which the checker re-verifies. No human has refereed this.
