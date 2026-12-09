# What carries over, and what does not

A read-through of everything proved in this campaign, asking which arguments work beyond the cases they were
built for. Statements marked **holds** have a complete argument below; **conditional** ones name the missing piece;
**heuristic** ones are observations from the data.

Setting: N = p^a · ∏_{q∈S} q^(e_q) odd perfect, p ≡ a ≡ 1 (mod 4), p ∉ S. The equal-exponent case is e_q = 2β for
every q, with g = 2β + 1.

## 1. The deep-kill lemma holds for every g, prime or composite (holds; AI-refereed)

Call a prime w of N *outside* if w ≠ p, w ∤ g and gcd(w − 1, g) = 1. For prime g = r this is the old definition
(w ≠ r, w ≢ 1 mod r).

Claim. In the equal-exponent case, every outside prime w satisfies v_w(a + 1) = 2β − e_w, where e_w = v_w(p^(w−1) − 1)
(e_w = 0 if w | p − 1); and at most one outside prime has e_w ≤ β − 1.

Proof. For q ∈ S, q ≠ w: w | σ(q^(g−1)) = (q^g − 1)/(q − 1) needs ord_w(q) | g with ord_w(q) > 1 (impossible, as
ord_w(q) | w − 1 and gcd(w − 1, g) = 1), or q ≡ 1 (mod w) and w | g (excluded). And σ(w^(g−1)) ≡ 1 (mod w). So the
whole w^(2β) in σ(N) = 2N comes from σ(p^a), and lifting the exponent gives v_w(a + 1) = 2β − e_w. Two outside
primes with e_w ≤ β − 1 would give τ(a + 1) ≥ 2(β + 2)²; each divisor d > 1 of a + 1 brings a primitive prime factor
of Φ_d(p) (Bang–Zsigmondy; the exceptions d = 2 with p + 1 a power of 2, and d = 6 with p = 2, cannot occur), all
distinct and in S, so τ(a + 1) − 1 ≤ |S| ≤ 2β² + 8β + 2 (Yamada, Theorem 1.1 of arXiv:1706.09341, which puts no
primality condition on 2β + 1; its Lemma 4.2 as printed in 2019 was corrected in Colloq. Math. 162 (2020) 311–313,
and the theorem stands). ∎

What does not carry over: the per-candidate test (Corollary D′) also needs the primes that are not outside to carry
little abundancy. For prime g they are r and at most 2β primes ≡ 1 (mod r). For composite g with a small prime factor
s they include up to ⌊(g−1)/v_s(g)⌋ primes ≡ 1 (mod s), and condition (b) of Corollary D′ then fails: for g = 77 the
left side is 2.68, and still 2.56 with the tail factor Π set to 1. (The primes ≡ 1 mod 7 alone stay below 2: the
first 76 give 1.178, the first 15,994 give 1.290.)

## 2. The Z-closure lemma is general (holds; referee pending)

notes/z_closure.md states it for prime r, but the proof only uses two facts: a certified hub cannot lie in S, and
for q ∈ S every prime factor of σ(q^(e_q)) lies in S ∪ {p}. So in any setting where the exponents are known (equal
exponents for composite g included), the backward closure of any certified hub is a set of primes that divide no
σ(q^(e_q)), and each of its members z removes from N every prime u whose divisor sum z divides, which for a known
exponent is a union of residue classes mod z. For the equal-exponent prime case it is the budget-0 form of the hub
budget (notes/hub_budget.md).

## 3. Unequal exponents with a common factor (holds; AI-refereed)

**Lemma G\* (Kanold 1941).** Let s be an odd prime and suppose s | e_q + 1 for every non-special exponent e_q of an
odd perfect number N (the e_q otherwise arbitrary). Then s | N. Kanold proved more: a common divisor t of all the
numbers e_q + 1 has t⁴ | N, and Yamada (arXiv 2312.17059) raised this to t⁵. Our Lemmas G and G′ are special cases of
Kanold's work, as is Hughes's Theorem 1 (r is not the special prime); the proof below is ours and is included only to
keep the argument self-contained.

**Theorem.** If 7 | e_q + 1 for every q ∈ S, then 7 ∈ S and its exponent satisfies e_7 ≥ 16008, so 7^16008 | N. The
same holds with 11 in place of 7 and e_11 ≥ 2012.

This sharpens Kanold's t⁴ (Yamada's t⁵) for t = 7 and t = 11. It extends, by the same method, a corollary of Hagis
and McDaniel (Proc. AMS 1972), who followed the Φ₇ chain 7 → 29, 4733 → … with a case split on p to rule out the
exponent e_7 = 6 in this family. Full non-existence is on record only when the common divisor is 3 (McDaniel 1970),
5 (Fletcher, Nielsen and Ochem 2012), 35 (McDaniel and Hagis 1975) or 65 (Evans and Pearlman); we found nothing for
7 or 11 alone, and no exponent bound near 16008 or 2012.

Proof. Lemma G\* is part (i) below, which works for any odd prime s. For the theorem take s ∈ {7, 11} (both ≡ 3 mod 4,
so s ≠ p).

(i) s | N. Suppose not.
 (a) No q′ ∈ S has q′ ≡ 1 (mod s): otherwise s | Φ_s(q′), and Φ_s(q′) | σ(q′^(e_q′)) because s | e_q′ + 1, so s | 2N.
 (b) If some q ∈ S has e_q + 1 ≠ s, take n | e_q + 1 with s | n and n > s (n = s² or n = s·s′ for a prime s′ ≠ s);
     both Φ_s(q) and Φ_n(q) divide σ(q^(e_q)). Every prime factor of Φ_s(q) divides N, is not s, so is ≡ 1 (mod s)
     and by (a) equals p: ord_p(q) = s. Φ_n(q) has a prime factor ℓ ∤ n: for n = s² any prime factor will do
     (s ∤ N); for n = s·s′, Φ_n(q) > 2^φ(n) > s′ and s′ divides Φ_n(q) at most once. So ℓ ≡ 1 (mod n),
     ℓ ≡ 1 (mod s), ℓ = p by (a): ord_p(q) = n ≠ s. Contradiction. This is the proof of Lemma G in
     notes/family_proof.md, run on one q.
 (c) Otherwise every e_q equals s − 1: the equal-exponent case g = s, where Lemma G′ (OPNPrimeDiv.lean) gives s | N.
(ii) The cap. s ∈ S with exponent e_s, and s ≠ p, so v_s(σ(N)) = e_s. Each q ∈ S with q ≡ 1 (mod s) contributes
     v_s(σ(q^(e_q))) = v_s(e_q + 1) ≥ 1 (lifting the exponent). So at most e_s such q exist.
(iii) The family certificates. Φ_s(q) | σ(q^(e_q)) for every q ∈ S, so the forced-prime graph of family_s.json (edges
     ℓ | Φ_s(q), rooted at s) is valid for these N too, and its dominator count does not depend on the exponents: for
     every placement of p at least K_7 = 15998 (K_11 = 1994) of its primes ≡ 1 (mod s) lie in S.
So e_s ≥ K_s. Since e_s is even and s | e_s + 1, e_s + 1 is an odd multiple of s: e_7 + 1 ≥ 7·2287 = 16009 and
e_11 + 1 ≥ 11·183 = 2013. ∎

For s = 13 and 17 the same holds whenever s ≠ p (those s are ≡ 1 mod 4): K_13 = 830 and K_17 = 243 give e_13 ≥ 844
and e_17 ≥ 254. Growing the Φ₇ graph further (it was stopped at 15,000 expansions, still branching) raises the bound
for 7 with no new idea. What is missing for a full non-existence result is an upper bound on e_s, which nothing here
gives.

Review: referee G1 (Fable 5.2, max effort, fresh context) accepted the theorem with no gaps. It recomputed
K_7 = 15998 (16,341 primes, 35,566 edges, 8,197 placements of p, worst p = 50036813), K_11 = 1994, K_13 = 830 and
K_17 = 243 with its own code; checked that Theorem F's graph and the family checker never use g, and that Lemma C's
cap, Lemma P and Lemma E enter only the per-g certificates; confirmed that the Lean theorem OPNPrime.prime_dvd needs
N odd and perfect, p and r prime, r ≥ 3 and exponent r − 1 on every other prime, but neither p | N nor p ≡ 1 (mod 4);
and found the attributions above.

### 3b. The prime-r graphs, with p allowed anywhere (computed)

The same argument runs on every prime-r certificate of this campaign, once p may sit at any vertex ≡ 1 (mod 4):
Lemma D needs Yamada's bound, which assumes equal exponents, so it is not available. For each graph we placed p at
every vertex and kept the worst count of primes ≡ 1 (mod r) still forced, adding phantoms (cofactors divided by every
prime of the graph, so the hidden primes are new and none of them is p). Results for the 35 graphs with r ≤ 163
(unequal_K_table.json):

| r | primes kept, worst placement of p | worst p | bound on e_r |
| --- | --- | --- | --- |
| 83 | 93 | 2657 | e_83 ≥ 248 |
| 127 | 161 | 22861 | e_127 ≥ 380 |
| 13, 37, 113 (≡ 1 mod 4, if r ≠ p) | 16, 52, 161 | 53, 75037, 229237671029 | e_13 ≥ 38, e_37 ≥ 110, e_113 ≥ 338 |
| every other r ≤ 163 | at most r − 1 (often 0–5) | usually the root's first child | nothing beyond the equal case |

The lesson is the interesting part. In almost every graph one vertex ≡ 1 (mod 4) near the root carries the whole
graph, and p placed there kills it. Equal exponents are used twice in the prime cases: in the cap and, through
Yamada's bound, in Lemma D, which forbids p from every explicit vertex. The second use does the real work; the family
graphs for 7 and 11 survive without it only because they were grown to be robust against every placement of p.

## 4. Why some primes r are hard (heuristic)

Edges in the forced graph are primes ℓ ≡ 1 (mod 2r) with ℓ | Φ_r(q); a given ℓ is hit by a share (r − 1)/(ℓ − 1)
of all q. The expected number of sieve children (ℓ < 10⁸) of a vertex is therefore

  m(r) = Σ_{ℓ ≡ 1 (2r), ℓ < 10⁸ prime} (r − 1)/(ℓ − 1),

dominated by the smallest such ℓ = 2kr + 1. Measured on the full sieve graphs: m(223) = 0.85, m(227) = 0.82,
m(239) = 1.45 (counted over all 24,000–26,000 primes ≡ 1 mod 2r below 10⁸). The first k with 2kr + 1 prime is 6 for
223 and 12 for 227, against 1 for 179 and 239. Below m = 1 the sieve graph alone is subcritical; ECM at 40–52 bits
adds roughly 0.4–0.7 more children per vertex small enough to run it on (Φ_r(q) up to a few thousand digits).

m(r) does not decide whether the root graph dies (179 has m = 1.48 and a dead root, because Φ₁₇₉(179) resisted
factoring; 211 and 229 have m ≈ 0.87–0.93 and closed from the root). It does decide how hard the fallback is: the
hub search and the Z-closure both live on the branching rate. Among the primes still to run, 257 (m = 0.84), 263
(0.93) and 283 (0.95) are the ones to expect trouble from.

Small Sophie Germain-type T-primes also give the strongest exclusions: h = 2r + 1 prime removes half of all primes
from W at once (as 359 does for r = 179). When r ≡ 1 (mod 4) and h = 2r + 1 is prime, quadratic reciprocity gives
(r/h) = (−1/h)(2/h) = (−1)(−1) = 1, so h | Φ_r(r): such an h lies in S (h ≡ 3 mod 4 cannot be p).

## 5. The balance sheet of an equal-exponent odd perfect number with prime r (holds)

Let r = 2β + 1 be prime and N = p^a ∏_{q∈S} q^(2β). Comparing valuations on both sides of σ(N) = 2N, prime by prime:

- **r:** r ∈ S (Lemma G′), p ≠ r, and p ≡ 1 (mod r) (p^a divides ∏ Φ_r(q), whose prime factors are r or ≡ 1 mod r).
  Each q ∈ T adds exactly one factor r (v_r(Φ_r(q)) = 1 when q ≡ 1 mod r), no other q adds any, and σ(p^a) adds
  v_r(a + 1). Hence **|T| = 2β − v_r(a + 1)** exactly, not just |T| ≤ 2β.
- **p:** σ(p^a) is prime to p, so **a = Σ_{q∈S} v_p(Φ_r(q))**; in particular p divides some Φ_r(q). (For p = 5 this
  identity is equation (4) of Gallardo and Rahavandrainy 2011, arXiv:2304.04109, Theorem 1.1's proof.)
- **outside primes w** (w ∈ S, w ≢ 1 mod r, w ≠ r): w^(2β) comes entirely from σ(p^a) and v_w(a + 1) = 2β − e_w with
  e_w = v_w(p^(w−1) − 1). So e_w ≤ 2β always, and **e_w = 2β exactly unless w | a + 1**. Since
  2^(ω(a+1)) ≤ τ(a + 1) ≤ |S| + 1 ≤ 2β² + 8β + 3, at most log₂(2β² + 8β + 3) − 1 outside primes divide a + 1: all the
  others satisfy v_w(p^(w−1) − 1) = 2β exactly. (Lemma D adds that at most one has e_w ≤ β − 1.)
- **T-primes t:** 2β = v_t(σ(p^a)) + Σ_{q∈S} v_t(Φ_r(q)) (this is the hub budget, with equality).

A size bound follows from the first line. The primes of T are distinct and ≡ 1 (mod 2r); if v_r(a + 1) = k then
a + 1 ≥ r^k and p ≥ pmin, the least prime ≡ 1 (mod 4r). So

  N ≥ r^(2β) · (product of the 2β − k least primes ≡ 1 mod 2r)^(2β) · pmin^(r^k − 1),

minimised over k. For the smallest open case r = 223 the minimum is at k = 1 and gives **N > 10^263,000** (k = 0 gives
10^263,884, k = 2 gives 10^431,758; the p-factor grows like r^k after that). The bound grows with r: 10^272,000 for
227, 10^340,000 for 251. For comparison, the best bound for general odd perfect numbers is N > 10^1500 (Ochem and
Rao 2012). This is a corollary, not a deep fact: it only says the T-primes, which an equal-exponent N must carry in
bulk, are large.

## 6. What none of this gives

- A proof for all β. Every step that closes a case is a finite computation; the counts needed (2β + 1 forced primes,
  an abundancy bound below R) grow with β and are met case by case. The data suggest the method keeps working with
  polynomially growing effort, but nothing here proves that.
- Anything about general odd perfect numbers. The arguments need a prime whose exponent in N is known and a
  cyclotomic factor shared by all divisor sums (section 3 keeps the second and loses the first).
