# β = 89: the good/dead argument and the hub budget

Setting as in notes/deep_kill.md: N = p^a · ∏_{q∈S} q^(2β) odd perfect, r = 2β + 1 prime (here r = 179, β = 89),
p ≡ a ≡ 1 (mod 4), p ∉ S, p ≡ 1 (mod r), r ∈ S, T = {q ∈ S : q ≡ 1 mod r}, |T| ≤ 2β, and
W = S ∖ ({r} ∪ T). Y = 2β² + 8β + 2 bounds |S| (Yamada).

Two different primes ≡ 1 (mod r) play roles below: the **hub** h₀ (1433 for r = 179), whose forced reach is large,
and **budget hubs** b (359 for r = 179), whose residue classes are rationed.

## Abundancy requirement

σ(N)/N = 2 < p/(p−1) · r/(r−1) · ∏_{t∈T} t/(t−1) · ∏_{w∈W} w/(w−1). With p ≥ pmin (the least prime ≡ 1 mod 4r;
1433 for r = 179) and |T| ≤ 2β, ∏_T ≤ B_T(r) (the 2β least primes ≡ 1 mod r). Hence

  (A)  ∏_{w∈W} w/(w−1) > R := 2 / (pmin/(pmin−1) · r/(r−1) · B_T(r))   (R = 1.975034 for r = 179).

## Good primes

Fix the hub h₀ and the forced-prime graph (edges q → ℓ with ℓ a proved prime dividing Φ_r(q)). Call an odd prime
u ≠ r, u ≢ 1 (mod r) GOOD if
 (i) h₀ is reachable from {r, u}, and every vertex x ≡ 1 (mod 4) reachable from {r, u} (other than r, u) passes the
     deep-kill test (Corollary D′), and
 (ii) the reach V of h₀ alone satisfies |V ∩ T-type| + max(|A| − 1, 0) ≥ 2β + 1 (phantom lemma).
If a good u lay in S, then {r, u} ⊆ S, p is not reachable (deep kill), so everything reachable is in S, in
particular V ⊆ S, and the phantom lemma gives |T| ≥ 2β + 1. Contradiction. So W contains no good prime.

## Hub budget

Lemma. Let b ≠ p be a prime ≡ 1 (mod r). Then at most 2β primes q ∈ S satisfy b | Φ_r(q).
Proof. If b ∤ N, none can (b | Φ_r(q) | 2N, b odd). If b | N then b ∈ S (b ≠ p), v_b(2N) = 2β, and each such q
contributes v_b(Φ_r(q)) ≥ 1 to v_b(σ(N)) = Σ_{q∈S} v_b(Φ_r(q)) + v_b(σ(p^a)). ∎
b ≠ p holds when b ≡ 3 (mod 4), or when b ≥ pmin passes the deep-kill test (Corollary D′, which needs the
deep-kill bound < 2). For b = 2r + 1 (here 359, prime, ≡ 3 mod 4 so b ≠ p), b | Φ_r(q) iff q^r ≡ 1, q ≢ 1 (mod b),
i.e. iff q is a quadratic residue mod 359 other than 1. So at most 178 primes of W are quadratic residues mod 359
(≢ 0, 1).

Several budget hubs. With budget hubs b₁, …, b_m and classes H_i = {u : b_i | Φ_r(u)}: every w ∈ W lying in some
H_i lies in at least one W ∩ H_i, and each W ∩ H_i has at most 2β elements, so (all factors exceeding 1)
∏_{W ∩ ∪H_i} ≤ ∏_i ∏_{W ∩ H_i} ≤ ∏_i B_i, with B_i the product over the 2β least candidates in H_i. The rest of W
has at most Y elements outside every H_i. Overlaps are only counted twice, which weakens the bound but keeps it
valid. (Checker key "budget_hubs".)

## The bound

Call candidates the odd primes u ≠ r, u ≢ 1 (mod r) that are not good (all primes ≥ X count as candidates: they were
not classified). Split candidates into H = {u : b | Φ_r(u)} and the rest. Then
  ∏_W w/(w−1) ≤ [product over the 2β least candidates in H] · [product over the Y least other candidates],
since W ∩ H has at most 2β elements (hub budget) and W ∖ H at most Y. For r = 179, b = 359, X = 2778 (283 good
primes below X, 117 not good): 1.11968 · 1.70480 = 1.90883 ≤ R = 1.97503, contradicting (A). Without the hub
budget the same data give only 2.21259 (product of the 117 non-good primes 1.44896 times the tail 1.52702), which
would have needed X ≈ 15,000.

## Checks

certs/prime_179_goodset.json (adjacency of 1038 expanded primes, 283 good primes, hub 1433, budget hub 359), checked
by certs/verify_prime_deep.py in goodset mode (plain Python): hub reach 182 primes, count 363 ≥ 179 with phantoms, no
surviving placement; all 283 good primes reach the hub with every placement killed; bound 1.90883 ≤ 1.97503;
deep-kill bound 1.742 < 2. -> OK.

The same adjacency also closes β = 89 a second way, in the checker's Z-closure mode (notes/z_closure.md), with no
budget hub: W bound 1.94250 ≤ 1.97503.

## Review

Referee H1 (Fable 5.2, max effort, fresh context): ACCEPT, 0 critical, 0 gap, 3 minor (the h/H naming, the
budget_hubs union argument living only in a code comment, duplicate budget hubs not rejected). The first two are
fixed above; the third is harmless (a repeated hub multiplies its B_i twice, a weaker but valid bound). The referee
recomputed pmin = 1433, R = 1.975034, Π(2778, Y) = 1.52702 and the 400 candidates below 2778, matched the checker
against an independent implementation on two budget-hub sets, and checked that an invalid good prime is rejected.
It did not re-derive the certificate's large factors; the checker does that.
