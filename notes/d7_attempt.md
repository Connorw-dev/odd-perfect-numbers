# Can 7 divide every exponent + 1? (attempt of 7 December 2026)

Question: is there an odd perfect number N = p^a ∏_{q∈S} q^(e_q) (p ≡ a ≡ 1 mod 4) with 7 | e_q + 1 for every q ∈ S?
Known impossible for 3 (McDaniel 1970) and 5 (Fletcher, Nielsen and Ochem 2012; also Brown 2015), and for the moduli
35 and 65. Open for 7.

## Partial theorem (AI-refereed 7 Dec 2026: accept with fixes; fixes applied)

If such an N exists, then:

1. 7 ∈ S and e_7 ≥ 16008 (Lemma G* and the family-7 certificate; AI-refereed, claim C31).
2. 3 ∤ N. (Stated as (1.5) by Evans and Pearlman 2007, who did not print a proof. The nearest earlier proved
   result is Pearlman's 2004–05 UCSD honors thesis, Theorem 3: 3 | N and 77 | every 2βᵢ + 1 is impossible.)
3. 5 and 11 do not both divide N.
4. p ≡ 1 (mod 12) and 3 ∤ a + 1; 3 ∤ e_q + 1 for every q ∈ S with q ≡ 1 (mod 3).
5. N has at least 16,000 distinct prime factors, and N > 7^16008 > 10^13528.

**Proof.** For q ∈ S, e_q + 1 ≥ 7, so σ(q^(e_q))/q^(e_q) ≥ h(q) := σ(q^6)/q^6. Let G be the graph of the family-7
certificate (`certificates/families/family_7.json`): an edge q → ℓ means ℓ prime, ℓ ≠ 7, ℓ | Φ_7(q). All 35,566 edges
were re-checked, and all 16,341 vertices reachable from 7 are below 2⁶⁴ and proved prime (PARI isprime). Because Φ_7(q) | σ(q^(e_q)) | 2N,
every vertex reachable from 7 in G − p lies in S. If p is not a vertex, all 16,341 vertices lie in S and
∏_{v≠7} h(v) = 1.255019. If p = x is a vertex (x ≡ 1 mod 4), the vertices not dominated by x lie in S and
σ(p^a)/p^a ≥ (x + 1)/x; the least product over all such x is 1.253527 (x = 29). With h(7) = 1.166665:

- If 3 ∈ S (3 ≠ p as p ≡ 1 mod 4), σ(N)/N ≥ h(3) · h(7) · 1.253527 = 1.499314 · 1.166665 · 1.253527 = 2.1927 > 2.
  So 3 ∤ N. This gives (2).
- If 5, 11 ∈ S: h(5) h(11) = 1.37498 > 2 / (1.166665 · 1.253527) = 1.36757. 11 ≡ 3 (mod 4) is not p, and p = 5 would
  put 3 = (p + 1)/2 into N, against (2). This gives (3).
- p + 1 | σ(p^a) | 2N because a is odd, so (p + 1)/2 | N and 3 ∤ p + 1 and p ≡ 1 (mod 3), hence p ≡ 1 (mod 12). If 3 | a + 1, or
  3 | e_q + 1 for some q ≡ 1 (mod 3), then Φ_3 of that prime divides 2N and is divisible by 3, against (2). This
  gives (4).
- The family-7 certificate's robust count is 15,998 primes ≡ 1 (mod 7) besides 7 for every placement of p, so
  ω(N) ≥ 16,000; and 7^16008 | N gives the size bound. ∎

Computation: VM cell "Prove 3 cannot divide N when 7 divides every exponent+1" (dominator tree of G from 7; floats).
Margins: 2.19267 − 2 for (2) and 2.01084 − 2 for (3). The referee recomputed all 8,197 placements of p by direct BFS
removal and the worst ones in exact rational arithmetic, with the same results.

## Why the full statement resists

The abundancy route that settled 5 cannot work for 7. The primes forced from 7 are all ≡ 1 (mod 7), and they are
too sparse:

| | primes forced from 7 (certificate) | every prime ≡ 1 (mod d) below 10⁸ |
|---|---|---|
| d = 7: (7/6) ∏ q/(q − 1) | 1.464 | 1.574 |
| d = 5: (5/4) ∏ q/(q − 1) | | 2.114 |

For 5 the primes ≡ 1 (mod 5) below 10⁸ already exceed 2, so forcing enough of them by factor chains gives a
contradiction. For 7 even all primes ≡ 1 (mod 7) below 10⁸ give 1.574; the product grows like (log x)^(1/6), and
reaching 2 would need essentially every prime ≡ 1 (mod 7) up to about 10³⁴. The other primes of N (abundancy at least
1.366 in all) are not forced by anything: each one's Φ_7 value only forces more primes ≡ 1 (mod 7). The only lever on
primes outside 1 (mod 7) is the special prime, through (p + 1)/2 | N, and p is unknown.

So a proof needs a new idea: a way to force small primes outside the class 1 (mod 7), or an argument that does not go
through abundancy (for example an upper bound on e_7, which nobody has).

## Second round: where the missing abundancy can come from (AI-refereed: accept with fixes; fixes applied)

Write e_q + 1 = 7^(k_q) m_q with 7 ∤ m_q. Call a prime r of N *free* if r ∉ {7, p} and r ≢ 1 (mod 7).

**Source lemma.** A free prime r divides σ(p^a), or divides m_q for some q ∈ S with q ≡ 1 (mod r), or divides Φ_d(q)
for some q ∈ S and some d > 1 with d | m_q. Proof: r | σ(N) = σ(p^a) ∏ σ(q^(e_q)). If r | σ(q^(e_q)) and
d = ord_r(q) > 1, then d | e_q + 1 and d | r − 1; since 7 ∤ r − 1, 7 ∤ d, so d | m_q. If d = 1, then
v_r(σ(q^(e_q))) = v_r(e_q + 1) > 0 and r ≠ 7, so r | m_q. ∎

So in the *pure* case (every e_q + 1 a power of 7) every free prime divides σ(p^a), and since its exponent in N is
v_r(σ(p^a)) ≡ 6 (mod 7), r^6 | σ(p^a). With d = ord_r(p), lifting the exponent gives v_r(a + 1) ≥ 6 − v_r(p^d − 1)
when d > 1 (and r^6 | a + 1 when d = 1); so unless v_r(p^d − 1) ≥ 6, r | a + 1, and then Φ_r(p) | σ(p^a), whose primitive prime factors (≡ 1 mod r) are free or ≡ 1 (mod 7): an ascent that
must end at some t | a + 1 with every primitive prime factor of Φ_t(p) ≡ 1 (mod 7) or appearing to the 6th power.
When a + 1 = 2·7^j the ascent is empty and every free prime satisfies r^6 | p + 1. None of this is a contradiction.

**Dichotomy.** For the 16,340 forced primes and 7, (7/6)·∏ q/(q − 1) = 1.464189 (an upper bound on their part of
σ(N)/N). Since 2 = σ(N)/N < ∏_{r | N} r/(r − 1), the other primes of N have ∏ r/(r − 1) > 2/1.464189 = 1.36595.
Only 7,732 of the forced primes lie below 10⁸, so 952,291 primes ≡ 1 (mod 7) below 10⁸ are outside the forced set.
If ω(N) ≤ 960,000, at most 944,000 such primes divide N, and their ∏ q/(q − 1) is at most that of the 944,000
smallest of them, at most 1.07518 (computed directly). Hence either ω(N) > 960,000, or the free primes and p together
have ∏ r/(r − 1) > 1.36595/1.07518 = 1.27044, and since p ≡ 1 (mod 12) gives p/(p − 1) ≤ 13/12, the free primes alone
have more than 1.17271.

**Status.** No contradiction. The missing abundancy must come from free primes, and those enter N only through the
special prime or through factors of exponent + 1 other than 7. Neither source is controlled by any known argument; this
is the wall.

## Third round (attacker report 7 Dec 2026; lead re-computation and a fresh AI referee: accept with fixes, fixes applied)

The full report is `experiments/d7/report.md`; claims C41–C45 in the ledger.

**Theorem A (forced exponent profile).** Take a certificate graph from 7 whose vertices are all reachable from 7.
For a placement x of p (∅, or a vertex x ≡ 1 mod 4) let R_x be the vertices reachable from 7 avoiding x, and put
C_ℓ(x) = Σ_{y∈R_x, y≠ℓ} v_ℓ(Φ_7(y)), E_ℓ = min_x C_ℓ(x). Then v_ℓ(N) ≥ E_ℓ for every odd prime ℓ, and if E_ℓ ≥ 1
and ℓ ≠ p, e_ℓ is at least the least integer ≥ max(E_ℓ, 6) that is ≡ 6 (mod 14). (Same induction as K_7.)

**Certificate C1** (`d7/family_7_ext.json`, sha256 03373b32…08a04): 53,202 primes below 10^24, 127,103 edges,
the closure of C0 under Φ_7-factors below 10^8. Lead checks with its own code: all vertices prime (Miller–Rabin
with the first 13 prime bases, deterministic below 3.317·10^24), every edge, all reachable; a dominator tree and,
separately, a plain search over all 26,588 placements agree on every placement. Consequences:
- 7^51918 divides N; so do 29^11485, 43^7611, 71^4476, 113^2884, 127^2543, 197^1596, 211^1554, 239^1281, 281^1161,
  337^877, 421^734, 547^592.
- Every one of the 814 primes ≡ 1 (mod 7) below 47,419 divides N.
- ω(N) ≥ 51,913, Ω(N) ≥ 432,605 and N > 10^3,622,723 (previously ω ≥ 16,000 and N > 10^13,528).
- Forced abundancy: A(∅) = 1.4891060, minimum 1.4873352 (p = 29). Hence 3 ∤ N again (margin 2.22998), and
  **5 and 13 do not both divide N** (13 ∈ S: 2.01407; 13 = p: 2.00454; 5 = p is impossible as p ≡ 1 mod 12).
  If 5 | N, every other free prime is ≥ 17.

**Pure case** (every e_q + 1 a power of 7): p ≡ 1 (mod 84); every free prime r has e_r = v_r(σ(p^a)) = 7^k − 1;
Σ_{q ≡ 1 (7)} k_q + v_7(a + 1) = e_7; (a + 1)/7^(v_7(a+1)) ≡ 2 (mod 7) and a ≡ 1 (mod 12); every odd prime π | a + 1
with π ≢ 0, 1 (mod 7) has p ≡ 1 (mod π), is itself a free prime of N, and π^(7^k − 1) ‖ a + 1 with 7^k − 1 ≥ 6.
From C1: e_7 ≥ 117,648 and e_ℓ ≥ 16,806 for ℓ ∈ {29, 43, 71, 113, 127}; for 20 further primes e_ℓ ≥ 2,400 and for
106 further primes e_ℓ ≥ 342, each when ℓ ≠ p (4 of the 20 and 25 of the 106 are ≡ 1 mod 84 and could be p). So
no odd perfect number has every e_q + 1 in {7, 7², …, 7⁵}.

**General structure.** With N* = p^a ∏ q^(m_q − 1): 2N = σ(N*)·∏ B_q, where every prime factor of every
B_q = (q^(e_q+1) − 1)/(q^(m_q) − 1) is 7 or ≡ 1 (mod 7); free primes take their whole exponent from σ(N*);
∏_{free r} r^(6 m_r) < p^(a·[p≡1 mod 7]) ∏_{q ≡ 0,1 (7)} q^(m_q − 1); if m_q = 1 for every q ≡ 0, 1 (mod 7) then
p ≡ 1 (mod 7). The largest prime P of N satisfies P ≥ 2(e_q + 1) + 1 and P ≥ a + 2.

**Status.** Still no contradiction; the wall is unchanged (free primes fed by p or by the parts m_q, or primes ≡ 1
mod 7 beyond any certificate). The two-family version for 77 = 7·11 goes further: see `d77_family.md`.
