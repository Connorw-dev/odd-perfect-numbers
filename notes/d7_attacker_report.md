# Route d7 report: can 7 divide every e_q + 1?

Saved by the lead on 2026-12-07 from the attacker's hand-back message. The attacker could not write this file itself. The text below is the attacker's, unchanged apart from layout. Lead verification is recorded in `lead_verification.md` and in the ledger (claims C41 to C45).

**Verdict: the target is not proved.** I found no contradiction and have no strategy that closes it. What I can hand back is a set of new partial results, each proved by hand or reproducibly computed, and a precise account of why the full statement resists.

Two process notes:
- The harness refused to let me write `report.md` (subagents may not write report files). This message is the report; please save it yourself if you want it on disk.
- Scripts, transcripts and the papers I read are in `/home/claude/perfect-lab/experiments/d7/`; certificates and run outputs are on the linked computer under `d7/` in the compute work folder.

**Notation.** N = p^a ∏_{q∈S} q^(e_q); n_q = e_q + 1 = 7^(k_q)·m_q with 7 ∤ m_q; T = {q ∈ S : q ≡ 1 mod 7}; F = free primes (q ∈ S, q ≠ 7, q ≢ 1 mod 7); h(v) = σ(v^6)/v^6. I use only 7 ∈ S (Lemma G*), p ≡ 1 (mod 4) and a verified certificate, except where "(I3)" (3 ∤ N, p ≡ 1 mod 12) is named. (I3) is re-derived in section 2 from a different certificate and code.

## 1. Strongest result: Theorem A, the forced exponent profile

Take a certificate graph: vertex set V, root 7, edges q → ℓ with ℓ prime, ℓ ≠ 7, ℓ | Φ_7(q). A *placement* is ∅ (p is not a vertex) or a vertex x ≠ 7 with x ≡ 1 (mod 4). R_x is the set of vertices reachable from 7 avoiding x (R_∅ = V). For an odd prime ℓ, vertex or not, put

C_ℓ(x) = Σ_{y∈R_x, y≠ℓ} v_ℓ(Φ_7(y)), and E_ℓ = min over placements of C_ℓ(x).

**Theorem A.** v_ℓ(N) ≥ E_ℓ for every odd prime ℓ. If ℓ ≠ p, then e_ℓ is at least the least integer ≥ max(E_ℓ, 6) that is ≡ 6 (mod 14).

**Proof.**
1. σ is multiplicative and σ(N) = 2N, so for odd ℓ: v_ℓ(N) = v_ℓ(σ(p^a)) + Σ_{y∈S} v_ℓ(σ(y^(e_y))).
2. Φ_7(y) | σ(y^(e_y)) because 7 | e_y + 1. Hence v_ℓ(N) ≥ Σ_{y∈S} v_ℓ(Φ_7(y)).
3. Since p ≡ 1 (mod 4), either p ∉ V (take x = ∅) or p = x for a placement x.
4. R_x ⊂ S: 7 ∈ S; if q ∈ S and q → ℓ' is an edge with ℓ' ≠ x, then ℓ' | Φ_7(q) | 2N, ℓ' is odd and ℓ' ≠ p, so ℓ' ∈ S. Induct along a path avoiding x.
5. Restricting step 2 to R_x gives v_ℓ(N) ≥ C_ℓ(x) ≥ E_ℓ.
6. If ℓ ≠ p then ℓ ∈ S, so e_ℓ ≥ 6 and e_ℓ ≡ 6 (mod 14). ∎

For ℓ = 7 this is your K_7. The new point is that it works for every ℓ: a prime ℓ ≡ 1 (mod 7) is hit by about 6/(ℓ − 1) of all forced primes, so E_ℓ ≈ 6|V|/(ℓ − 1).

**Certificates.**
- C0 = your `family_7.json` (16,341 primes).
- C1 = `d7/family_7_ext.json` (53,202 primes, all below 10^24; 127,103 edges). It is the closure of C0 under my expansion rule: prime factors of Φ_7(y) below 10^8 by a sieve over the 960,023 primes ≡ 1 (mod 14); PARI factorisation of the cofactor when it is below 10^58; new primes kept only below 10^24. The queue emptied, so every vertex of C1 is expanded.

| ℓ | E_ℓ from C0 | E_ℓ from C1 |
|---|---|---|
| 7 | 15,998 | 51,911 |
| 29 | 3,565 | 11,485 |
| 43 | 2,308 | 7,611 |
| 71 | 1,375 | 4,476 |
| 113 | 926 | 2,884 |
| 127 | 747 | 2,543 |
| 197 | 472 | 1,596 |
| 211 | 492 | 1,554 |
| 239 | 385 | 1,281 |
| 281 | 384 | 1,161 |
| 337 | 270 | 877 |
| 421 | 242 | 734 |
| 547 | 186 | 592 |

With (I3) placements these move by at most 18 (C1: 51,929; 11,487; 7,615).

**Corollary A1 (computed from C1).** If 7 | e_q + 1 for every q ∈ S, then:
- 7^51918 divides N, as do 29^11485, 43^7611, 71^4476, 113^2884, 127^2543, 197^1596, 211^1554, 239^1281, 281^1161.
- Each of the 814 primes ≡ 1 (mod 7) below 47,419 divides N. E_ℓ ≥ 7 for every such prime below 21,757, ≥ 20 below 10,613, ≥ 49 below 4,831, ≥ 343 below 883, ≥ 2,401 below 197.
- ω(N) ≥ 51,913, Ω(N) ≥ 431,677 and N > 10^3,618,185. From C0 alone: Ω(N) ≥ 131,303 and N > 10^985,223. The campaign had ω ≥ 16,000 and N > 10^13,528.
- Sub-case with explicit bound: no such N has e_7 < 51,918, and none has 29 to a power below 11,485. Every equal-exponent case with 7 | 2β + 1 and 2β < 51,911 is closed by your family argument.

**How it was checked.**
- C0: three implementations agree on every E_ℓ and reproduce K_7 = 15,998 (worst placement 50036813):
  - `verify_exponents.py`: standard library only, plain BFS for each of the 8,198 placements, exact valuations; 76 s.
  - `verify_fast.py`: the same in Python plus a 60-line C BFS; 3 s.
  - a dominator-tree computation.
- C1, your own checker (`repo_v3/checkers/verify_opn_certificates.py`) prints: `family s=7 OK: 53202 proven primes, 127103 edges, K_7 = 51911 (worst special prime 661109). Primality: {'MR13': 53202}`.
- C1, `verify_fast.py`: 26,589 placements, 32 s; gives the table above.
- C1 cross-checks: a dominator tree agrees on K_7 and on 15 sampled ℓ; plain Python BFS agrees on 200 sampled placements, including the 40 worst.
- Not done: the pure-Python all-placement BFS on C1 (about 20 minutes).

## 2. Abundancy consequences of C1 (computed; 60-digit decimals for the margins)

Forced abundancy A(x) = h(7)·∏_{v∈R_x, v≠7} h(v)·(x+1)/x. On C1, A(∅) = 1.489106 and min A = 1.487335 at x = 29. On C0 the same code gives your 1.464187 and 1.462446.

- **3 ∤ N, re-derived:** h(3)·A_min = 2.22998 > 2. Hence p ≡ 1 (mod 12) by your argument, so (I3) now rests on two certificates.
- **New: 5 and 13 do not both divide N.**
  - Both in S: h(5)h(13)·A_min = 2.01407.
  - 13 = p: (14/13)·h(5)·A(∅) = 2.00454.
  - 5 = p is impossible, since p ≡ 1 (mod 12).
  - For comparison, 5 and 11: 2.04506.
- Everything outside the certificate (free primes, further primes ≡ 1 mod 7, p) has abundancy below 2/A_min = 1.344687. For example, if 5 | N every other free prime is ≥ 17.
- **Dichotomy with exact numbers.** The 960,023 primes ≡ 1 (mod 7) below 10^8 give ∏ ℓ/(ℓ − 1) = 1.349369, or 1.574264 with the factor 7/6.
  - If N has at most 960,023 primes ≡ 1 (mod 7), then the free primes, together with p if p ≢ 1 (mod 7), have ∏ q/(q − 1) > 1.27043.
  - If N has no free prime and p ≡ 1 (mod 7), then N has more than 1.96·10^8 primes ≡ 1 (mod 7). This uses only that the j-th such prime above 10^8 is ≥ 10^8 − 1 + 14j.

## 3. Pure sub-case (every e_q + 1 a power of 7): Theorem P

- **(P1)** p ≡ 1 (mod 7), so p ≡ 1 (mod 84).
- **(P2)** Every free r has v_r(σ(p^a)) = e_r = 7^(k_r) − 1.
- **(P3)** Σ_{q∈T} k_q + v_7(a + 1) = e_7 = 7^(k_7) − 1.
- **(P4)** (a + 1)/7^(v_7(a+1)) ≡ 2 (mod 7), and a ≡ 1 (mod 12).
- **(P5, new)** Every odd prime π | a + 1 with π ≢ 0, 1 (mod 7) satisfies p ≡ 1 (mod π), π ∈ F and v_π(a + 1) = 7^(k_π) − 1 ≥ 6. So a + 1 = 2·7^v·A·∏ π^(7^k − 1), where A is a product of primes ≡ 1 (mod 7) and every π divides p − 1. In particular a = 1, or 7 | a + 1, or a + 1 has a prime factor ≡ 1 (mod 7), or a + 1 ≥ 2·5^6.
- **(P6)** Every e_ℓ equals 7^(k_ℓ) − 1 ≥ E_ℓ, and the supply of ℓ is exactly 7^(k_ℓ) − 1 (quantisation).
- **(P7, computed)** From C1: e_7 ≥ 117,648; e_ℓ ≥ 16,806 for ℓ ∈ {29, 43, 71, 113, 127}; e_ℓ ≥ 2,400 for 20 further primes; e_ℓ ≥ 342 for 106 further primes. **So no odd perfect number has every e_q + 1 in {7, 7², 7³, 7⁴, 7⁵}.**

**Proofs.**

(P1) p divides some Φ_(7^j)(q), whose prime factors are 7 or ≡ 1 (mod 7^j); p ≠ 7. With p ≡ 1 (mod 12), p ≡ 1 (mod 84).

(P2) If r ∈ F divides σ(q^(e_q)), then ord_r(q) divides 7^(k_q) and r − 1, so it is 1. Then v_r(σ(q^(e_q))) = v_r(7^(k_q)) = 0 by lifting the exponent, a contradiction. So all of r^(e_r) comes from σ(p^a).

(P3) Count v_7(σ(N)) = e_7: each q ∈ T gives k_q; free q give 0; σ(7^(e_7)) ≡ 1 (mod 7); σ(p^a) gives v_7(a + 1).

(P4)
1. For x ≡ 1 (mod 7), (x^n − 1)/(x − 1) = n·u with u ≡ 1 (mod 7) (binomial expansion).
2. Write N = 7^(e_7)·M. Modulo 7: M ≡ ∏_F r^(7^k − 1) ≡ 1, since 6 | 7^k − 1.
3. σ(q^(e_q))/7^(k_q) ≡ 1 for q ∈ T; σ(r^(e_r)) ≡ (r − 1)/(r − 1) = 1 for r ∈ F; σ(p^a)/7^v ≡ (a + 1)/7^v.
4. Dividing σ(N) = 2N by 7^(e_7) gives the congruence.
5. Modulo 3 (3 ∤ N, p ≡ 1): every σ(q^(e_q)) ≡ 1 and σ(p^a) ≡ a + 1 ≡ 2N ≡ 2, so a ≡ 1 (mod 3); with a ≡ 1 (mod 4), a ≡ 1 (mod 12).

(P5) List the odd primes π | a + 1 with π ≢ 0, 1 (mod 7) in decreasing order π_1 > π_2 > …; induct on i.
1. Let r be a prime factor of Φ_(π_i)(p), which divides σ(p^a). Then r ∈ S, and either r = π_i (exactly when p ≡ 1 mod π_i, and then π_i ‖ Φ_(π_i)(p)), or ord_r(p) = π_i and r ≡ 1 (mod π_i), r ≠ 7.
2. Suppose r is free and r ≠ π_i. By (P2) and lifting the exponent, e_r = v_r(Φ_(π_i)(p)) + v_r(a + 1).
3. If r | a + 1, then r is some π_j with j < i (r is free, odd and larger than π_i). By induction p ≡ 1 (mod r), contradicting ord_r(p) = π_i.
4. So v_r(Φ_(π_i)(p)) = 7^(k_r) − 1 is divisible by 6, and r to that power is ≡ 1 (mod 7).
5. Hence Φ_(π_i)(p) ≡ π_i^ε (mod 7), with ε = 1 exactly when p ≡ 1 (mod π_i).
6. But Φ_(π_i)(p) ≡ π_i (mod 7) because p ≡ 1 (mod 7), and π_i ≢ 1 (mod 7). So ε = 1.
7. Then π_i is a free prime of N with e_(π_i) = v_(π_i)(a + 1). ∎

(P6), (P7) Theorem A with e_ℓ = 7^k − 1. None of 29, 43, 71, 113, 127 is p, because p ≡ 1 (mod 84).

**Second route to k_7 ≥ 6, from C0 only.** In the pure case Φ_(7^j)(ℓ) | N for j ≤ ⌈log_7(E_ℓ + 1)⌉. I factored these "tower" values for the 261 primes with E_ℓ ≥ 7 and for 7 itself: 398 new edges. `d7/pure_7.json` (20,009 vertices, 783 PARI primality proofs) passes `verify_pure.py`: plain BFS over 9,999 placements gives Σ k ≥ 19,998 ≥ 16,807.

## 4. General structure (proved by hand)

**Theorem B (decomposition).** Put A_q = σ(q^(m_q − 1)), B_q = (q^(n_q) − 1)/(q^(m_q) − 1) and N* = p^a ∏ q^(m_q − 1). Then 2N = σ(N*)·∏ B_q, and every prime factor of every B_q is 7 or ≡ 1 (mod 7).

*Proof.* B_q = ∏_{j≤k_q} Φ_7(q^(m_q·7^(j−1)))). A prime ℓ ≠ 7 dividing Φ_7(x) has ord_ℓ(x) = 7, so 7^j | ord_ℓ(q). ∎

Consequences:
- **(B1)** Every free r has v_r(σ(N*)) = e_r. If p ≢ 1 (mod 7), then p^a | ∏ A_q.
- **(B2)** ∏_{r∈F} r^(6·m_r) < p^(a·[p ≡ 1 mod 7]) · ∏_{q∈T∪{7}} q^(m_q − 1).
  *Proof.* N* is a proper divisor of N, so σ(N*) < 2N*; 2·N_F·p^(a[p ≢ 1]) divides σ(N*); and e_r ≥ 7m_r − 1. ∎
- **(B3)** If m_q = 1 for all q ∈ T ∪ {7} (free exponents arbitrary), then p ≡ 1 (mod 7).
- **(B4)** If p ≢ 1 (mod 7), some prime ≡ 0 or 1 (mod 7) of N has m_q > 1.

Reading: the free primes are fed only by the smaller number N*, that is by p and by the non-7 parts of the exponents, and (B2) bounds their total size.

**Lemma C (impurity creates free primes).** Let q ∈ T and let π^i | m_q with π ≢ 1 (mod 7). Then Φ_(π^i)(q) ≡ π (mod 7), so it has a prime factor r ≢ 0, 1 (mod 7); r is a free prime of N, or r = p.

**Corollary C1.** If N has no free prime and p ≡ 1 (mod 7), then every prime factor of e_q + 1 (q ∈ T) and every odd prime factor of a + 1 is 7 or ≡ 1 (mod 7).

**Lemma E (largest prime).** Let P be the largest prime of N.
- P ≥ 2(e_q + 1) + 1 for all q ∈ S, and P ≥ a + 2 (Bang–Zsigmondy). So P gets no lifting-the-exponent bonus.
- For any prime ℓ, at most 6 primes y < ℓ have ord_ℓ(y) = 7, each with v_ℓ(Φ_7(y)) ≤ 5.
- In the pure case, if the largest prime P ≠ p has P ≢ 1 (mod 49) and P ∤ σ(p^a), then e_P = 6 and all six units come from primes among the six elements of order 7 modulo P.

**Identity.** Σ_{y∈S∪{p}} (Ω(σ(y^(e_y))) − e_y) = 1. With 3 ∤ N, Ω(σ(7^(e_7))) < 0.578(e_7 + 1), so 7 absorbs at least 0.42·e_7 more prime factors than it returns.

## 5. Dead ends (with the reason each failed)

1. **Unit, Ω and mass balances across any size cut.** They are all F(σ(N)) = F(2N) for an additive F, hence automatic. The deficit at 7 is repaid by large primes; for y beyond about 10^64 the typical Ω(Φ_7(y)) exceeds 6 (heuristic).
2. **Extremal argument at the largest prime.** Up to six smaller primes can supply it, and their cofactors only involve smaller primes. The cascade goes down, not up.
3. **Tree of largest prime factors of Φ_7(q).** In-degree is ≤ 6 from below, but depth is unbounded, so no count follows.
4. **Sieve (Fletcher–Nielsen–Ochem, Yamada).** S avoids six classes modulo every prime ≡ 1 (mod 7) outside S ∪ {p}, with no bound on exponents needed. But the method bounds the smallest prime factor (here already ≤ 7), and its explicit constants only bite far beyond 10^100, where primes ≡ 1 (mod 7) alone carry abundancy above 2.
5. **Q(ζ_7), Eisenstein reciprocity, 7th-power and quadratic characters.** Class number 1; every relation returns an identity.
6. **Congruences modulo 7, 49, 3, 4, 8.** One linear condition each, e.g. (P4). All satisfiable.
7. **Killing the pure case.** a = 1 with p ≡ −1 modulo r^6 for the wanted free primes passes everything, including (P5).
8. **Killing impurity.** Lemma C creates free primes, but they are ≡ 1 modulo a possibly huge prime factor of m_q, so they cost no abundancy.
9. **Forced exponents alone.** They are lower bounds; no upper bound for any exponent exists.
10. **Nagell–Ljunggren and Bennett–Levin.** No equation Φ_7(x) = y^k arises.
11. **Known bounds for 3 ∤ N** (Cohen's Σ 1/q, Norton, Nielsen, Ochem–Rao). Weaker than the certificate, or equivalent to the abundancy count.
12. **Growing the graph with all primes below 10^24 only.** That closure is finite (it is C1). An uncapped run (primes to 58 digits, PARI proofs) keeps growing; I stopped it unfinished.

## 6. The wall, and what a next attack should try

Three scenarios pass every test above:
- **T-only:** all primes ≡ 0, 1 (mod 7); needs more than 1.96·10^8 such primes, heuristically all up to about 10^34.
- **Special-prime-fed:** pure, a = 1, (p + 1)/2 = (product of r^(7^k − 1)) × (primes ≡ 1 mod 7).
- **Impurity-fed:** free primes fed through σ(q^(m_q − 1)).

Their only implausible feature is **closure among giant primes**: every prime factor of every Φ_7(q) must be in N and receive at least 6 units. Heuristically a random-like set S supplies only 6·Σ_{ℓ∈S} 1/ℓ < 6·ln 2 units per prime. Abundancy cannot see this (giant primes weigh nothing), and counting cannot see it without an upper bound on some exponent.

Suggestions, in order:
1. **A rigorous incidence bound for closed sets:** a finite set of primes in which each ℓ ≡ 1 (mod 7) has at least 6 suppliers y (ℓ | Φ_7(y)) must have Σ 1/ℓ above an explicit constant, or contain a huge exponent. Lemma E's level-1 facts are the starting point. This would settle the full statement.
2. **Pure case, exploit quantisation.** Each prime's supply is exactly 7^k − 1; (P3) caps the number of unknown primes ≡ 1 (mod 7) by 7^(k_7) − 1 minus the forced count; and free primes can only supply through σ(p^a) (P2). On C1, 29 has 11,766 units, so its total is exactly 16,806 or at least 117,648. Look for two small primes with incompatible windows.
3. **Control p in the pure case.** (P2) and (P5) say σ(p^a) is, outside 7 and the class 1 (mod 7), a product of r^(7^k − 1).
4. **Grow the certificate if useful.** `build_ext.py` does about 40 expansions per second on 3 cores and `verify_fast.py` checks all placements in seconds. Every E_ℓ scales linearly. K_7 ≥ 117,649 would give k_7 ≥ 7 in the pure case, but it needs primes above 10^24 with PARI proofs (`build_ext2.py`, `verify_fast2.py`).

## 7. Literature read

- Brown, arXiv:1512.01270 (in full): the case 5 via chains of primes ≡ 1 (mod 5) and Cohen's bound on Σ 1/q, with about 960,000 primes. Nothing transfers beyond what you already have.
- Yamada, arXiv:1609.08795 and arXiv:2103.16936 (introductions): they describe the Fletcher–Nielsen–Ochem route to 5 as a sieve bound on the smallest prime factor plus Kanold's theorem. I could not download the Math. Comp. paper itself.
- Yamada, arXiv:2312.17059: t^5 | N.
- Evans–Pearlman: seen only through a fetch summary.

## 8. Files

Cloud workspace, `/home/claude/perfect-lab/experiments/d7/`: `verify_exponents.py`, `verify_fast.py`, `verify_fast2.py` (big-prime variant; checked on C1 before a one-line PARI-stack patch, not re-run since), `verify_pure.py`, `build_ext.py`, `build_ext2.py`, `outputs/` (four transcripts), `lit/`.

Linked computer, `d7/` in the compute work folder: `family_7_ext.json` (C1, sha256 03373b32…08a04), `fast_ext_out.json`, `fast_base_out.json`, `verify_exponents_out*.json`, `pure_7.json`, `verify_pure_stdout.txt`, the same scripts, and `family_7_ext2.partial.json` (cancelled uncapped run; unverified, not used).
