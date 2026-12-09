import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# No odd perfect number has all of its non-special exponents equal to 76

Let `N` be a perfect number and `p` a prime with `p % 4 = 1` (for an odd perfect number,
Euler's special prime). If every prime `q ≠ p` dividing `N` occurs in `N` to exactly the
power 76, we derive `False`. This is the case `β = 38` (`2β + 1 = 77`) of the
Hagis–McDaniel equal-exponent conjecture.

The statement assumes neither that `N` is odd nor that `p ∣ N`, so it is slightly stronger
than the odd-perfect-number case it is aimed at.

Checked with Lean 4.37.0-rc2 and Mathlib `master` of 6 December 2026: from a Mathlib checkout,
`lake env lean OPN76.lean` takes about two minutes and ends by printing the axioms used.

Proof outline.
* Every prime `q ≠ p` dividing `N` contributes `σ(q^76) = ∑_{i<77} q^i`, which divides
  `σ(N) = 2N`; so every odd prime factor of it divides `N`.
* `7 ∣ N` (and `11 ∣ N`): otherwise splitting `∑_{i<77} q^i` as `(∑_{i<7} q^i)(∑_{j<11} q^{7j})`
  and as `(∑_{i<11} q^i)(∑_{j<7} q^{11j})` and computing multiplicative orders gives a contradiction.
* At most 76 primes `≡ 1 (mod 7)` can divide `N`, since each adds a factor 7 to `σ(N)`
  and `7^76 ∥ N`.
* A chain of 92 explicit primes, each `≡ 3 (mod 4)` and dividing `σ(q^76)` for an earlier one,
  forces 77 distinct primes `≡ 1 (mod 7)` into `N`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace OPN76

/-- `q` is a non-special prime factor of `N`. -/
abbrev InS (N p q : ℕ) : Prop := q.Prime ∧ q ∣ N ∧ q ≠ p

/-- Standing hypotheses. -/
structure Setup (N p : ℕ) : Prop where
  pos : N ≠ 0
  perf : σ 1 N = 2 * N
  p4 : p % 4 = 1
  exp76 : ∀ q, InS N p q → N.factorization q = 76

variable {N p : ℕ}

lemma sigma_factorization (H : Setup N p) :
    σ 1 N = ∏ r ∈ N.primeFactors, σ 1 (r ^ N.factorization r) := by
  rw [IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma H.pos]
  rfl

lemma mem_primeFactors_of_InS (H : Setup N p) {q : ℕ} (hq : InS N p q) : q ∈ N.primeFactors :=
  Nat.mem_primeFactors.2 ⟨hq.1, hq.2.1, H.pos⟩

lemma sigma_q (H : Setup N p) {q : ℕ} (hq : InS N p q) :
    σ 1 (q ^ N.factorization q) = ∑ i ∈ range 77, q ^ i := by
  rw [H.exp76 q hq, sigma_one_apply_prime_pow hq.1]

lemma sum_dvd_sigma (H : Setup N p) {q : ℕ} (hq : InS N p q) :
    (∑ i ∈ range 77, q ^ i) ∣ σ 1 N := by
  rw [← sigma_q H hq, sigma_factorization H]
  exact Finset.dvd_prod_of_mem (fun r => σ 1 (r ^ N.factorization r)) (mem_primeFactors_of_InS H hq)

lemma dvd_of_dvd_two_mul {ℓ M : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h : ℓ ∣ 2 * M) : ℓ ∣ M :=
  Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hℓ Nat.prime_two).2 h2) h

lemma dvd_N_of_dvd_sum (H : Setup N p) {q ℓ : ℕ} (hq : InS N p q) (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2)
    (h : ℓ ∣ ∑ i ∈ range 77, q ^ i) : ℓ ∣ N := by
  have h' := h.trans (sum_dvd_sigma H hq)
  rw [H.perf] at h'
  exact dvd_of_dvd_two_mul hℓ h2 h'

/-- The forcing step used along the certificate chain. -/
lemma forced (H : Setup N p) {q ℓ : ℕ} (hq : InS N p q) (hℓ : ℓ.Prime) (hℓ4 : ℓ % 4 = 3)
    (h : ℓ ∣ ∑ i ∈ range 77, q ^ i) : InS N p ℓ := by
  refine ⟨hℓ, dvd_N_of_dvd_sum H hq hℓ (by omega) h, ?_⟩
  have := H.p4
  omega

lemma dvd_sum_of_mod {q ℓ : ℕ} (hq : 2 ≤ q) (h : (q ^ 77 - 1) / (q - 1) % ℓ = 0) :
    ℓ ∣ ∑ i ∈ range 77, q ^ i := by
  rw [Nat.geomSum_eq hq]
  exact Nat.dvd_of_mod_eq_zero h

lemma sum_mod_of_mod_one {q a n : ℕ} (ha : 1 < a) (hq : q % a = 1) :
    (∑ i ∈ range n, q ^ i) % a = n % a := by
  rw [Finset.sum_nat_mod]
  have h1 : ∀ i ∈ range n, q ^ i % a = 1 := fun i _ => by
    rw [Nat.pow_mod, hq, one_pow, Nat.mod_eq_of_lt ha]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- At most 76 primes `≡ 1 (mod 7)` other than `p` divide `N`. -/
lemma count_le (H : Setup N p) (h7 : InS N p 7) (T : Finset ℕ)
    (hT : ∀ q ∈ T, InS N p q ∧ q % 7 = 1) : T.card ≤ 76 := by
  have hsub : T ⊆ N.primeFactors := fun q hq => mem_primeFactors_of_InS H (hT q hq).1
  have hprod : ∏ q ∈ T, σ 1 (q ^ N.factorization q) ∣ σ 1 N := by
    rw [sigma_factorization H]
    exact Finset.prod_dvd_prod_of_subset T N.primeFactors _ hsub
  have hpow : 7 ^ T.card ∣ ∏ q ∈ T, σ 1 (q ^ N.factorization q) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨hqS, hq7⟩ := hT q hq
    rw [sigma_q H hqS]
    have := sum_mod_of_mod_one (n := 77) (by norm_num : 1 < 7) hq7
    omega
  have h2N : 7 ^ T.card ∣ 2 * N := by
    rw [← H.perf]
    exact hpow.trans hprod
  have hN : 7 ^ T.card ∣ N :=
    Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left _ (by decide)) h2N
  have := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) H.pos).1 hN
  rwa [H.exp76 7 h7] at this

/-- `N` is not a power of `p`, so some non-special prime divides it. -/
lemma exists_InS (H : Setup N p) (hp : p.Prime) : ∃ q, InS N p q := by
  by_contra hcon
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = p := by
    intro d hd hdN
    by_contra hne
    exact hcon ⟨d, hd, hdN, hne⟩
  have hN := Nat.eq_prime_pow_of_unique_prime_dvd H.pos huniq
  have hperf := H.perf
  generalize N.primeFactorsList.length = k at hN
  rw [hN, sigma_one_apply_prime_pow hp, Finset.sum_range_succ] at hperf
  have hlt : ∑ i ∈ range k, p ^ i < p ^ k :=
    Nat.geomSum_lt hp.two_le (fun i hi => Finset.mem_range.1 hi)
  omega

lemma geom_sum_odd (x n : ℕ) (hn : n % 2 = 1) : (∑ i ∈ range n, x ^ i) % 2 = 1 := by
  rcases Nat.even_or_odd x with hx | hx
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ', pow_zero, Nat.add_mod, Finset.sum_nat_mod]
    have h0 : ∀ i ∈ range m, x ^ (i + 1) % 2 = 0 := fun i _ => by
      rw [Nat.pow_mod, Nat.even_iff.1 hx, zero_pow (Nat.succ_ne_zero i), Nat.zero_mod]
    rw [Finset.sum_congr rfl h0]
    simp
  · rw [Finset.sum_nat_mod]
    have h1 : ∀ i ∈ range n, x ^ i % 2 = 1 := fun i _ => by
      rw [Nat.pow_mod, Nat.odd_iff.1 hx, one_pow, Nat.mod_eq_of_lt (by norm_num : 1 < 2)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hn]

/-- `∑_{i<ab} q^i = (∑_{i<a} q^i) (∑_{j<b} (q^a)^j)`. -/
lemma geom_split (q a b : ℕ) (hq : 2 ≤ q) :
    ∑ i ∈ range (a * b), q ^ i = (∑ i ∈ range a, q ^ i) * ∑ j ∈ range b, (q ^ a) ^ j := by
  have hq1 : ((q : ℤ) - 1) ≠ 0 := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    linarith
  have key : (∑ i ∈ range (a * b), (q : ℤ) ^ i) =
      (∑ i ∈ range a, (q : ℤ) ^ i) * ∑ j ∈ range b, ((q : ℤ) ^ a) ^ j := by
    apply mul_right_cancel₀ hq1
    rw [geom_sum_mul,
      show (∑ i ∈ range a, (q : ℤ) ^ i) * (∑ j ∈ range b, ((q : ℤ) ^ a) ^ j) * ((q : ℤ) - 1) =
        (∑ j ∈ range b, ((q : ℤ) ^ a) ^ j) * ((∑ i ∈ range a, (q : ℤ) ^ i) * ((q : ℤ) - 1)) by ring,
      geom_sum_mul, geom_sum_mul, ← pow_mul]
  exact_mod_cast key

lemma natCast_sum_eq_zero {ℓ x n : ℕ} (h : ℓ ∣ ∑ i ∈ range n, x ^ i) :
    ∑ i ∈ range n, (x : ZMod ℓ) ^ i = 0 := by
  have h0 : ((∑ i ∈ range n, x ^ i : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at h0
  exact h0

lemma pow_eq_one_of_dvd_geom {ℓ x n : ℕ} (h : ℓ ∣ ∑ i ∈ range n, x ^ i) :
    (x : ZMod ℓ) ^ n = 1 := by
  have h1 := geom_sum_mul (x : ZMod ℓ) n
  rw [natCast_sum_eq_zero h, zero_mul] at h1
  exact (sub_eq_zero.1 h1.symm)

lemma dvd_of_dvd_geom_of_eq_one {ℓ x n : ℕ} (h : ℓ ∣ ∑ i ∈ range n, x ^ i)
    (hx : (x : ZMod ℓ) = 1) : ℓ ∣ n := by
  have h0 := natCast_sum_eq_zero h
  rw [hx] at h0
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
  exact (ZMod.natCast_eq_zero_iff _ _).1 h0

lemma ne_zero_of_dvd_geom {ℓ x n : ℕ} (hℓ : ℓ.Prime) (hn : 1 ≤ n)
    (h : ℓ ∣ ∑ i ∈ range n, x ^ i) : (x : ZMod ℓ) ≠ 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  intro hx
  have h0 := natCast_sum_eq_zero h
  rw [hx] at h0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ'] at h0
  simp at h0

lemma mod_eq_one_of_dvd_sub_one {a ℓ : ℕ} (ha : 1 < a) (hℓ : 1 ≤ ℓ) (h : a ∣ ℓ - 1) : ℓ % a = 1 := by
  have h0 : (ℓ - 1) % a = 0 := Nat.mod_eq_zero_of_dvd h
  have e : ℓ = (ℓ - 1) + 1 := by omega
  rw [e, Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]

/-- The root lemma: for distinct primes `a, b ≡ 3 (mod 4)` with `a * b = 77`, `a ∣ N`. -/
lemma root (H : Setup N p) (hp : p.Prime) {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (ha4 : a % 4 = 3) (hb4 : b % 4 = 3) (hab : a * b = 77) (hle : b ≤ a * (b - 1)) :
    a ∣ N := by
  by_contra haN
  have hp4 := H.p4
  have : Fact a.Prime := ⟨ha⟩
  -- no prime of `S` is `≡ 1 (mod a)`
  have hd1 : ∀ r, InS N p r → r % a ≠ 1 := by
    intro r hr hra
    apply haN
    have h1 : a ∣ ∑ i ∈ range 77, r ^ i := by
      apply Nat.dvd_of_mod_eq_zero
      rw [sum_mod_of_mod_one ha.one_lt hra, ← hab, Nat.mul_mod_right]
    exact dvd_N_of_dvd_sum H hr ha (by omega) h1
  obtain ⟨q, hq⟩ := exists_InS H hp
  have hq2 : 2 ≤ q := hq.1.two_le
  have hsAB : ∑ i ∈ range 77, q ^ i = (∑ i ∈ range a, q ^ i) * ∑ j ∈ range b, (q ^ a) ^ j := by
    rw [← hab]; exact geom_split q a b hq2
  have hsCD : ∑ i ∈ range 77, q ^ i = (∑ i ∈ range b, q ^ i) * ∑ j ∈ range a, (q ^ b) ^ j := by
    rw [← hab, mul_comm a b]; exact geom_split q b a hq2
  -- odd prime factors of the two factors divide `N`
  have hAodd := geom_sum_odd q a (by omega)
  have hBodd := geom_sum_odd (q ^ a) b (by omega)
  have hdivA : ∀ ℓ, ℓ.Prime → ℓ ∣ ∑ i ∈ range a, q ^ i → ℓ ∣ N := by
    intro ℓ hℓ hℓA
    have h2 : ℓ ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hℓA
      omega
    exact dvd_N_of_dvd_sum H hq hℓ h2 (by rw [hsAB]; exact hℓA.mul_right _)
  have hdivB : ∀ ℓ, ℓ.Prime → ℓ ∣ ∑ j ∈ range b, (q ^ a) ^ j → ℓ ∣ N := by
    intro ℓ hℓ hℓB
    have h2 : ℓ ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hℓB
      omega
    exact dvd_N_of_dvd_sum H hq hℓ h2 (by rw [hsAB]; exact hℓB.mul_left _)
  -- step 1: every prime factor of `∑_{i<a} q^i` is `p`; in particular `p` divides it
  have hAge : q ≤ ∑ i ∈ range a, q ^ i := by
    have h1 : (1 : ℕ) ∈ range a := Finset.mem_range.2 (by have := ha.two_le; omega)
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ ∑ i ∈ range a, q ^ i := Finset.single_le_sum (fun i _ => Nat.zero_le _) h1
  obtain ⟨ℓ, hℓ, hℓA⟩ := Nat.exists_prime_and_dvd (show (∑ i ∈ range a, q ^ i) ≠ 1 by omega)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓN : ℓ ∣ N := hdivA ℓ hℓ hℓA
  have hℓa : ℓ ≠ a := by rintro rfl; exact haN hℓN
  have hx1 : (q : ZMod ℓ) ≠ 1 := by
    intro hx
    exact hℓa ((Nat.prime_dvd_prime_iff_eq hℓ ha).1 (dvd_of_dvd_geom_of_eq_one hℓA hx))
  have hx0 : (q : ZMod ℓ) ≠ 0 := ne_zero_of_dvd_geom hℓ (by have := ha.two_le; omega) hℓA
  have hord : orderOf (q : ZMod ℓ) = a := orderOf_eq_prime (pow_eq_one_of_dvd_geom hℓA) hx1
  have hℓmod : ℓ % a = 1 := by
    have h := ZMod.orderOf_dvd_card_sub_one hx0
    rw [hord] at h
    exact mod_eq_one_of_dvd_sub_one ha.one_lt hℓ.one_le h
  have hℓp : ℓ = p := by
    by_contra hne
    exact hd1 ℓ ⟨hℓ, hℓN, hne⟩ hℓmod
  have hpA : p ∣ ∑ i ∈ range a, q ^ i := hℓp ▸ hℓA
  -- step 2: `p` does not divide `∑_{j<b} (q^a)^j`
  have hqa : (q : ZMod p) ^ a = 1 := pow_eq_one_of_dvd_geom hpA
  have hpB : ¬ p ∣ ∑ j ∈ range b, (q ^ a) ^ j := by
    intro hpB
    have hqa' : ((q ^ a : ℕ) : ZMod p) = 1 := by push_cast; exact hqa
    have hpb := (Nat.prime_dvd_prime_iff_eq hp hb).1 (dvd_of_dvd_geom_of_eq_one hpB hqa')
    omega
  -- step 3: every prime factor `r` of `∑_{j<b} (q^a)^j` has `q^b ≡ 1 (mod r)`
  have hd5 : ∀ r, r.Prime → r ∣ ∑ j ∈ range b, (q ^ a) ^ j → (q : ZMod r) ^ b = 1 := by
    intro r hr hrB
    have : Fact r.Prime := ⟨hr⟩
    have hrN := hdivB r hr hrB
    have hrp : r ≠ p := by rintro rfl; exact hpB hrB
    have hrS : InS N p r := ⟨hr, hrN, hrp⟩
    have hz77 : (q : ZMod r) ^ (a * b) = 1 := by
      have h := pow_eq_one_of_dvd_geom hrB
      push_cast at h
      rwa [← pow_mul] at h
    have hz0 : (q : ZMod r) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by rw [hab]; norm_num)] at hz77
      exact zero_ne_one hz77
    have hord_dvd : orderOf (q : ZMod r) ∣ a * b := orderOf_dvd_of_pow_eq_one hz77
    have hnot : ¬ a ∣ orderOf (q : ZMod r) := by
      intro had
      exact hd1 r hrS (mod_eq_one_of_dvd_sub_one ha.one_lt hr.one_le
        (had.trans (ZMod.orderOf_dvd_card_sub_one hz0)))
    have hcop : Nat.Coprime (orderOf (q : ZMod r)) a :=
      ((Nat.Prime.coprime_iff_not_dvd ha).2 hnot).symm
    exact orderOf_dvd_iff_pow_eq_one.1 (hcop.dvd_of_dvd_mul_left hord_dvd)
  -- step 4: the two other factors are coprime
  have hcop : Nat.Coprime (∑ j ∈ range b, (q ^ a) ^ j) (∑ j ∈ range a, (q ^ b) ^ j) := by
    apply Nat.coprime_of_dvd
    intro r hr hrB hrD
    have : Fact r.Prime := ⟨hr⟩
    have hzb : ((q ^ b : ℕ) : ZMod r) = 1 := by push_cast; exact hd5 r hr hrB
    have hra := (Nat.prime_dvd_prime_iff_eq hr ha).1 (dvd_of_dvd_geom_of_eq_one hrD hzb)
    exact haN (hra ▸ hdivB r hr hrB)
  -- step 5: then `∑_{j<b} (q^a)^j` divides `∑_{i<b} q^i`, but it is larger
  have hdiv : (∑ j ∈ range b, (q ^ a) ^ j) ∣ ∑ i ∈ range b, q ^ i := by
    have h := hsAB.symm.trans hsCD
    have hBCD : (∑ j ∈ range b, (q ^ a) ^ j) ∣
        (∑ i ∈ range b, q ^ i) * ∑ j ∈ range a, (q ^ b) ^ j :=
      ⟨∑ i ∈ range a, q ^ i, by rw [← h, mul_comm]⟩
    exact hcop.dvd_of_dvd_mul_right hBCD
  have hClt : ∑ i ∈ range b, q ^ i < q ^ b :=
    Nat.geomSum_lt hq2 (fun i hi => Finset.mem_range.1 hi)
  have hCpos : 0 < ∑ i ∈ range b, q ^ i :=
    Finset.sum_pos (fun i _ => pow_pos (by omega) i) ⟨0, Finset.mem_range.2 (by have := hb.two_le; omega)⟩
  have hBge : q ^ b ≤ ∑ j ∈ range b, (q ^ a) ^ j := by
    have hmem : b - 1 ∈ range b := Finset.mem_range.2 (by have := hb.two_le; omega)
    calc q ^ b ≤ q ^ (a * (b - 1)) := Nat.pow_le_pow_right (by omega) hle
      _ = (q ^ a) ^ (b - 1) := pow_mul q a (b - 1)
      _ ≤ ∑ j ∈ range b, (q ^ a) ^ j := Finset.single_le_sum (fun j _ => Nat.zero_le _) hmem
  have := Nat.le_of_dvd hCpos hdiv
  omega

set_option maxHeartbeats 0 in
/-- **Main theorem.** No perfect number has, apart from one prime `p ≡ 1 (mod 4)`,
all of its prime factors to the exact power 76. In particular no odd perfect number has all
non-special exponents equal to 76 (`β = 38` in Euler's form `p^α ∏ q_i^{2β_i}`). -/
theorem not_perfect (N p : ℕ) (hN : N.Perfect) (hp : p.Prime) (hp4 : p % 4 = 1)
    (h76 : ∀ q, q.Prime → q ∣ N → q ≠ p → N.factorization q = 76) : False := by
  have hpos : N ≠ 0 := hN.2.ne'
  have hperf : σ 1 N = 2 * N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).1 hN
  have H : Setup N p := ⟨hpos, hperf, hp4, fun q hq => h76 q hq.1 hq.2.1 hq.2.2⟩
  have h7 : InS N p 7 := ⟨by norm_num,
    root H hp (a := 7) (b := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), by omega⟩
  have h11 : InS N p 11 := ⟨by norm_num,
    root H hp (a := 11) (b := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), by omega⟩
  have h43 : InS N p 43 := forced H h11 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h1123 : InS N p 1123 := forced H h7 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h265871 : InS N p 265871 := forced H h1123 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h67 : InS N p 67 := forced H h265871 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h293459 : InS N p 293459 := forced H h7 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h463 : InS N p 463 := forced H h293459 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h71 : InS N p 71 := forced H h463 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h3823 : InS N p 3823 := forced H h1123 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h42307 : InS N p 42307 := forced H h3823 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h127 : InS N p 127 := forced H h42307 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h16079911 : InS N p 16079911 := forced H h43 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h199 : InS N p 199 := forced H h16079911 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h6038099 : InS N p 6038099 := forced H h43 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h211 : InS N p 211 := forced H h6038099 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h331 : InS N p 331 := forced H h42307 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h883 : InS N p 883 := forced H h71 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h379 : InS N p 379 := forced H h883 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h491 : InS N p 491 := forced H h293459 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h5479 : InS N p 5479 := forced H h463 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h547 : InS N p 547 := forced H h5479 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h1051 : InS N p 1051 := forced H h491 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h32803 : InS N p 32803 := forced H h1051 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h743 : InS N p 743 := forced H h32803 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h293147 : InS N p 293147 := forced H h1123 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h827 : InS N p 827 := forced H h293147 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h4159 : InS N p 4159 := forced H h42307 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h1471 : InS N p 1471 := forced H h4159 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h45319 : InS N p 45319 := forced H h11 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h4327 : InS N p 4327 := forced H h45319 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h5503 : InS N p 5503 := forced H h4327 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h1667 : InS N p 1667 := forced H h5503 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h2003 : InS N p 2003 := forced H h463 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h2129051 : InS N p 2129051 := forced H h45319 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h2311 : InS N p 2311 := forced H h2129051 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h559483 : InS N p 559483 := forced H h293459 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h67549571 : InS N p 67549571 := forced H h559483 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h314491 : InS N p 314491 := forced H h67549571 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h2339 : InS N p 2339 := forced H h314491 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h4799131 : InS N p 4799131 := forced H h293147 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h4903207 : InS N p 4903207 := forced H h4799131 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h2591 : InS N p 2591 := forced H h4903207 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h2707 : InS N p 2707 := forced H h2003 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h162779 : InS N p 162779 := forced H h3823 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h2927 : InS N p 2927 := forced H h162779 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h260723 : InS N p 260723 := forced H h6038099 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h7547 : InS N p 7547 := forced H h260723 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h3851 : InS N p 3851 := forced H h7547 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h5531 : InS N p 5531 := forced H h16079911 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h5839 : InS N p 5839 := forced H h43 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h5923 : InS N p 5923 := forced H h16079911 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h6007 : InS N p 6007 := forced H h559483 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h29327 : InS N p 29327 := forced H h6038099 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h35990879 : InS N p 35990879 := forced H h29327 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h8191 : InS N p 8191 := forced H h35990879 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h17183 : InS N p 17183 := forced H h5923 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h8779 : InS N p 8779 := forced H h17183 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h10627 : InS N p 10627 := forced H h2003 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h14939 : InS N p 14939 := forced H h2707 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h15107 : InS N p 15107 := forced H h5923 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h20483 : InS N p 20483 := forced H h67 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h22639 : InS N p 22639 := forced H h71 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h41233879 : InS N p 41233879 := forced H h211 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h27259 : InS N p 27259 := forced H h41233879 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h34231 : InS N p 34231 := forced H h2129051 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h34763 : InS N p 34763 := forced H h7547 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h46663 : InS N p 46663 := forced H h199 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h55903 : InS N p 55903 := forced H h29327 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h1423843 : InS N p 1423843 := forced H h67549571 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h58367 : InS N p 58367 := forced H h1423843 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h2123087 : InS N p 2123087 := forced H h4799131 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h85667 : InS N p 85667 := forced H h2123087 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h112771 : InS N p 112771 := forced H h827 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h154211 : InS N p 154211 := forced H h46663 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h157571 : InS N p 157571 := forced H h5923 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h309107 : InS N p 309107 := forced H h5479 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h407639 : InS N p 407639 := forced H h331 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h461147 : InS N p 461147 := forced H h260723 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h728267 : InS N p 728267 := forced H h5503 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h737507 : InS N p 737507 := forced H h4327 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h816047 : InS N p 816047 := forced H h199 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h796951 : InS N p 796951 := forced H h816047 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h1316239 : InS N p 1316239 := forced H h2927 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h2546083 : InS N p 2546083 := forced H h314491 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h3445639 : InS N p 3445639 := forced H h10627 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h12768031 : InS N p 12768031 := forced H h260723 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h3782087 : InS N p 3782087 := forced H h12768031 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h5554207 : InS N p 5554207 := forced H h461147 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h9917027 : InS N p 9917027 := forced H h112771 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h10628003 : InS N p 10628003 := forced H h331 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h28231127 : InS N p 28231127 := forced H h461147 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h40091927 : InS N p 40091927 := forced H h2311 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))
  have h45672551 : InS N p 45672551 := forced H h314491 (by norm_num) (by norm_num)
    (dvd_sum_of_mod (by norm_num) (by decide +kernel))

  have hT : ∀ q ∈ ({43, 71, 127, 211, 379, 463, 491, 547, 743, 827, 883, 1051, 1471, 1667, 2003, 2311, 2339, 2591, 2927, 3823, 3851, 4159, 4327, 5503, 5531, 5839, 5923, 6007, 7547, 8191, 8779, 10627, 14939, 15107, 20483, 22639, 27259, 32803, 34231, 34763, 45319, 46663, 55903, 58367, 85667, 112771, 154211, 157571, 162779, 260723, 293147, 309107, 407639, 461147, 559483, 728267, 737507, 796951, 816047, 1316239, 1423843, 2123087, 2129051, 2546083, 3445639, 3782087, 4799131, 4903207, 5554207, 9917027, 10628003, 16079911, 28231127, 35990879, 40091927, 41233879, 45672551} : Finset ℕ), InS N p q ∧ q % 7 = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨h43, by norm_num⟩,
    ⟨h71, by norm_num⟩,
    ⟨h127, by norm_num⟩,
    ⟨h211, by norm_num⟩,
    ⟨h379, by norm_num⟩,
    ⟨h463, by norm_num⟩,
    ⟨h491, by norm_num⟩,
    ⟨h547, by norm_num⟩,
    ⟨h743, by norm_num⟩,
    ⟨h827, by norm_num⟩,
    ⟨h883, by norm_num⟩,
    ⟨h1051, by norm_num⟩,
    ⟨h1471, by norm_num⟩,
    ⟨h1667, by norm_num⟩,
    ⟨h2003, by norm_num⟩,
    ⟨h2311, by norm_num⟩,
    ⟨h2339, by norm_num⟩,
    ⟨h2591, by norm_num⟩,
    ⟨h2927, by norm_num⟩,
    ⟨h3823, by norm_num⟩,
    ⟨h3851, by norm_num⟩,
    ⟨h4159, by norm_num⟩,
    ⟨h4327, by norm_num⟩,
    ⟨h5503, by norm_num⟩,
    ⟨h5531, by norm_num⟩,
    ⟨h5839, by norm_num⟩,
    ⟨h5923, by norm_num⟩,
    ⟨h6007, by norm_num⟩,
    ⟨h7547, by norm_num⟩,
    ⟨h8191, by norm_num⟩,
    ⟨h8779, by norm_num⟩,
    ⟨h10627, by norm_num⟩,
    ⟨h14939, by norm_num⟩,
    ⟨h15107, by norm_num⟩,
    ⟨h20483, by norm_num⟩,
    ⟨h22639, by norm_num⟩,
    ⟨h27259, by norm_num⟩,
    ⟨h32803, by norm_num⟩,
    ⟨h34231, by norm_num⟩,
    ⟨h34763, by norm_num⟩,
    ⟨h45319, by norm_num⟩,
    ⟨h46663, by norm_num⟩,
    ⟨h55903, by norm_num⟩,
    ⟨h58367, by norm_num⟩,
    ⟨h85667, by norm_num⟩,
    ⟨h112771, by norm_num⟩,
    ⟨h154211, by norm_num⟩,
    ⟨h157571, by norm_num⟩,
    ⟨h162779, by norm_num⟩,
    ⟨h260723, by norm_num⟩,
    ⟨h293147, by norm_num⟩,
    ⟨h309107, by norm_num⟩,
    ⟨h407639, by norm_num⟩,
    ⟨h461147, by norm_num⟩,
    ⟨h559483, by norm_num⟩,
    ⟨h728267, by norm_num⟩,
    ⟨h737507, by norm_num⟩,
    ⟨h796951, by norm_num⟩,
    ⟨h816047, by norm_num⟩,
    ⟨h1316239, by norm_num⟩,
    ⟨h1423843, by norm_num⟩,
    ⟨h2123087, by norm_num⟩,
    ⟨h2129051, by norm_num⟩,
    ⟨h2546083, by norm_num⟩,
    ⟨h3445639, by norm_num⟩,
    ⟨h3782087, by norm_num⟩,
    ⟨h4799131, by norm_num⟩,
    ⟨h4903207, by norm_num⟩,
    ⟨h5554207, by norm_num⟩,
    ⟨h9917027, by norm_num⟩,
    ⟨h10628003, by norm_num⟩,
    ⟨h16079911, by norm_num⟩,
    ⟨h28231127, by norm_num⟩,
    ⟨h35990879, by norm_num⟩,
    ⟨h40091927, by norm_num⟩,
    ⟨h41233879, by norm_num⟩,
    ⟨h45672551, by norm_num⟩⟩
  have hcard : ({43, 71, 127, 211, 379, 463, 491, 547, 743, 827, 883, 1051, 1471, 1667, 2003, 2311, 2339, 2591, 2927, 3823, 3851, 4159, 4327, 5503, 5531, 5839, 5923, 6007, 7547, 8191, 8779, 10627, 14939, 15107, 20483, 22639, 27259, 32803, 34231, 34763, 45319, 46663, 55903, 58367, 85667, 112771, 154211, 157571, 162779, 260723, 293147, 309107, 407639, 461147, 559483, 728267, 737507, 796951, 816047, 1316239, 1423843, 2123087, 2129051, 2546083, 3445639, 3782087, 4799131, 4903207, 5554207, 9917027, 10628003, 16079911, 28231127, 35990879, 40091927, 41233879, 45672551} : Finset ℕ).card = 77 := by decide +kernel
  have hle := count_le H h7 _ hT
  rw [hcard] at hle
  exact absurd hle (by norm_num)

end OPN76

#print axioms OPN76.not_perfect
