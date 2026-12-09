import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Equal exponents with a prime `r = 2β + 1`: the prime `r` divides `N`

Let `N` be an odd perfect number and `p` a prime such that every prime `q ≠ p` dividing `N`
does so to exactly the power `r - 1`, where `r ≥ 3` is prime. Then `r ∣ N`.

Together with the fact that `r` is not the special prime (Hughes 2026, `notSpecial_of_prime`),
this puts `r` among the non-special primes, which is where a forced-prime certificate starts.

Proof, assuming `r ∤ N`.
1. For each non-special prime `q`, every prime factor `ℓ` of `σ(q^{r-1}) = ∑_{i<r} q^i` is `p`:
   otherwise `ℓ ≡ 1 (mod r)` divides `N`, and then `r ∣ σ(ℓ^{r-1}) ∣ 2N`. So `σ(q^{r-1}) = p^e`.
2. Hence `q^{r-1} ∣ σ(p^a)`. As `p^e - 1 = q (1 + q + ⋯)` is divisible by `q` only once,
   this forces `q ∣ a + 1`.
3. Take the largest non-special prime `q`. Then `∑_{i<q} p^i ∣ σ(p^a) ∣ 2N` has a prime factor
   `ℓ ≠ q`; it is `≡ 1 (mod q)`, so `ℓ > q`, yet `ℓ` is again a non-special prime of `N`.

The statement assumes neither `p ∣ N` nor `p ≡ 1 (mod 4)`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace OPNPrime

/-- `q` is a non-special prime factor of `N`. -/
abbrev InS (N p q : ℕ) : Prop := q.Prime ∧ q ∣ N ∧ q ≠ p

/-- Standing hypotheses. -/
structure Setup (N p r : ℕ) : Prop where
  pos : N ≠ 0
  odd : Odd N
  perf : σ 1 N = 2 * N
  hp : p.Prime
  hr : r.Prime
  hr3 : 3 ≤ r
  exp : ∀ q, InS N p q → N.factorization q = r - 1

variable {N p r : ℕ}

lemma sigma_factorization (H : Setup N p r) :
    σ 1 N = ∏ q ∈ N.primeFactors, σ 1 (q ^ N.factorization q) := by
  rw [IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma H.pos]
  rfl

lemma mem_primeFactors_of_InS (H : Setup N p r) {q : ℕ} (hq : InS N p q) :
    q ∈ N.primeFactors :=
  Nat.mem_primeFactors.2 ⟨hq.1, hq.2.1, H.pos⟩

lemma InS_of_mem_erase {q : ℕ} (hq : q ∈ N.primeFactors.erase p) : InS N p q := by
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hq
  exact ⟨Nat.prime_of_mem_primeFactors hmem, Nat.dvd_of_mem_primeFactors hmem, hne⟩

lemma odd_of_InS (H : Setup N p r) {q : ℕ} (hq : InS N p q) : Odd q :=
  Odd.of_dvd_nat H.odd hq.2.1

lemma r_odd (H : Setup N p r) : r % 2 = 1 :=
  Nat.odd_iff.1 (H.hr.odd_of_ne_two (by have := H.hr3; omega))

lemma sigma_q (H : Setup N p r) {q : ℕ} (hq : InS N p q) :
    σ 1 (q ^ N.factorization q) = ∑ i ∈ range r, q ^ i := by
  rw [H.exp q hq, sigma_one_apply_prime_pow hq.1, Nat.sub_add_cancel (by have := H.hr3; omega)]

/-- `σ(N) = σ(p^a) · ∏_q σ(q^{r-1})`. -/
lemma sigma_split (H : Setup N p r) :
    σ 1 N = (∑ i ∈ range (N.factorization p + 1), p ^ i) *
      ∏ q ∈ N.primeFactors.erase p, ∑ i ∈ range r, q ^ i := by
  have hprod : ∏ q ∈ N.primeFactors.erase p, ∑ i ∈ range r, q ^ i =
      ∏ q ∈ N.primeFactors.erase p, σ 1 (q ^ N.factorization q) :=
    Finset.prod_congr rfl fun q hq => (sigma_q H (InS_of_mem_erase hq)).symm
  rw [hprod, ← sigma_one_apply_prime_pow H.hp, sigma_factorization H]
  by_cases hpN : p ∈ N.primeFactors
  · exact (Finset.mul_prod_erase _ (fun q => σ 1 (q ^ N.factorization q)) hpN).symm
  · have h0 : N.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h => hpN (Nat.mem_primeFactors.2 ⟨H.hp, h, H.pos⟩)
    rw [Finset.erase_eq_of_notMem hpN, h0, pow_zero, isMultiplicative_sigma.map_one, one_mul]

/-- An odd divisor of `σ(N) = 2N` divides `N`. -/
lemma dvd_N (H : Setup N p r) {d : ℕ} (hd : d ∣ σ 1 N) (hodd : Odd d) : d ∣ N := by
  rw [H.perf] at hd
  exact (Nat.coprime_two_right.2 hodd).dvd_of_dvd_mul_left hd

lemma sum_dvd_sigma (H : Setup N p r) {q : ℕ} (hq : InS N p q) :
    (∑ i ∈ range r, q ^ i) ∣ σ 1 N := by
  rw [← sigma_q H hq, sigma_factorization H]
  exact Finset.dvd_prod_of_mem (fun t => σ 1 (t ^ N.factorization t)) (mem_primeFactors_of_InS H hq)

lemma dvd_N_of_dvd_sum (H : Setup N p r) {q ℓ : ℕ} (hq : InS N p q) (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2)
    (h : ℓ ∣ ∑ i ∈ range r, q ^ i) : ℓ ∣ N :=
  dvd_N H (h.trans (sum_dvd_sigma H hq)) (hℓ.odd_of_ne_two h2)

lemma sum_pos {q n : ℕ} (hn : 1 ≤ n) : 0 < ∑ i ∈ range n, q ^ i :=
  Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, Finset.mem_range.2 hn, by simp⟩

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

lemma geom_succ (x : ℤ) (s : ℕ) :
    ∑ i ∈ range (s + 1), x ^ i = 1 + x * ∑ i ∈ range s, x ^ i := by
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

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

lemma mod_eq_one_of_dvd_sub_one {a ℓ : ℕ} (ha : 1 < a) (hℓ : 1 ≤ ℓ) (h : a ∣ ℓ - 1) :
    ℓ % a = 1 := by
  have h0 : (ℓ - 1) % a = 0 := Nat.mod_eq_zero_of_dvd h
  have e : ℓ = (ℓ - 1) + 1 := by omega
  rw [e, Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]

lemma sum_mod_of_mod_one {q a n : ℕ} (ha : 1 < a) (hq : q % a = 1) :
    (∑ i ∈ range n, q ^ i) % a = n % a := by
  rw [Finset.sum_nat_mod]
  have h1 : ∀ i ∈ range n, q ^ i % a = 1 := fun i _ => by
    rw [Nat.pow_mod, hq, one_pow, Nat.mod_eq_of_lt ha]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- `N` is not a power of `p`, so some non-special prime divides it. -/
lemma exists_InS (H : Setup N p r) : ∃ q, InS N p q := by
  by_contra hcon
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = p := by
    intro d hd hdN
    by_contra hne
    exact hcon ⟨d, hd, hdN, hne⟩
  have hN := Nat.eq_prime_pow_of_unique_prime_dvd H.pos huniq
  have hperf := H.perf
  generalize N.primeFactorsList.length = k at hN
  rw [hN, sigma_one_apply_prime_pow H.hp, Finset.sum_range_succ] at hperf
  have hlt : ∑ i ∈ range k, p ^ i < p ^ k :=
    Nat.geomSum_lt H.hp.two_le (fun i hi => Finset.mem_range.1 hi)
  omega

/-- Step 1: if `r ∤ N`, every prime factor of `σ(q^{r-1})` is `p`. -/
lemma eq_p (H : Setup N p r) (hrN : ¬ r ∣ N) {q ℓ : ℕ} (hq : InS N p q) (hℓ : ℓ.Prime)
    (h : ℓ ∣ ∑ i ∈ range r, q ^ i) : ℓ = p := by
  by_contra hℓp
  have hr3 := H.hr3
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact r.Prime := ⟨H.hr⟩
  have hodd := geom_sum_odd q r (r_odd H)
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have hℓN : ℓ ∣ N := dvd_N_of_dvd_sum H hq hℓ hℓ2 h
  have hℓr : ℓ ≠ r := fun e => hrN (by rw [← e]; exact hℓN)
  have hq1 : (q : ZMod ℓ) ≠ 1 := by
    intro h1
    exact hℓr ((Nat.prime_dvd_prime_iff_eq hℓ H.hr).1 (dvd_of_dvd_geom_of_eq_one h h1))
  have hq0 : (q : ZMod ℓ) ≠ 0 := ne_zero_of_dvd_geom hℓ (by omega) h
  have hord : orderOf (q : ZMod ℓ) = r := orderOf_eq_prime (pow_eq_one_of_dvd_geom h) hq1
  have hdvd : r ∣ ℓ - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hq0
  have hℓmod : ℓ % r = 1 := mod_eq_one_of_dvd_sub_one (by omega) hℓ.one_lt.le hdvd
  apply hrN
  have hsum : r ∣ ∑ i ∈ range r, ℓ ^ i := by
    apply Nat.dvd_of_mod_eq_zero
    rw [sum_mod_of_mod_one (by omega) hℓmod, Nat.mod_self]
  exact dvd_N_of_dvd_sum H ⟨hℓ, hℓN, hℓp⟩ H.hr (by omega) hsum

/-- So `σ(q^{r-1})` is a power of `p`. -/
lemma eq_pow (H : Setup N p r) (hrN : ¬ r ∣ N) {q : ℕ} (hq : InS N p q) :
    ∃ e, ∑ i ∈ range r, q ^ i = p ^ e :=
  ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (sum_pos (by have := H.hr3; omega)).ne'
    (fun hd hdd => eq_p H hrN hq hd hdd)⟩

lemma coprime_prod (H : Setup N p r) (hrN : ¬ r ∣ N) {q : ℕ} (hq : InS N p q) :
    Nat.Coprime q (∏ t ∈ N.primeFactors.erase p, ∑ i ∈ range r, t ^ i) := by
  apply Nat.Coprime.prod_right
  intro t ht
  obtain ⟨e, he⟩ := eq_pow H hrN (InS_of_mem_erase ht)
  rw [he]
  exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hq.1 H.hp).2 hq.2.2)

/-- Step 2a: `q^{r-1} ∣ σ(p^a)`. -/
lemma pow_dvd_sigma_p (H : Setup N p r) (hrN : ¬ r ∣ N) {q : ℕ} (hq : InS N p q) :
    q ^ (r - 1) ∣ ∑ i ∈ range (N.factorization p + 1), p ^ i := by
  have h1 : q ^ (r - 1) ∣ N := by
    have := Nat.ordProj_dvd N q
    rwa [H.exp q hq] at this
  have h2 : q ^ (r - 1) ∣ σ 1 N := by
    rw [H.perf]
    exact h1.trans (dvd_mul_left N 2)
  rw [sigma_split H] at h2
  exact (Nat.Coprime.pow_left _ (coprime_prod H hrN hq)).dvd_of_dvd_mul_right h2

/-- Step 2b: `q ∣ a + 1`. -/
lemma dvd_succ (H : Setup N p r) (hrN : ¬ r ∣ N) {q : ℕ} (hq : InS N p q) :
    q ∣ N.factorization p + 1 := by
  have hr3 := H.hr3
  have : Fact q.Prime := ⟨hq.1⟩
  have hA : q ^ 2 ∣ ∑ i ∈ range (N.factorization p + 1), p ^ i :=
    (pow_dvd_pow q (by omega : 2 ≤ r - 1)).trans (pow_dvd_sigma_p H hrN hq)
  by_contra hqa
  obtain ⟨e, he⟩ := eq_pow H hrN hq
  have hqA : q ∣ ∑ i ∈ range (N.factorization p + 1), p ^ i :=
    (dvd_pow_self q two_ne_zero).trans hA
  have hxa : (p : ZMod q) ^ (N.factorization p + 1) = 1 := pow_eq_one_of_dvd_geom hqA
  have hxe : (p : ZMod q) ^ e = 1 := by
    have h1 : ((∑ i ∈ range r, q ^ i : ℕ) : ZMod q) = 1 := by
      push_cast
      rw [ZMod.natCast_self]
      obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [hs, Finset.sum_range_succ']
      simp
    rw [he] at h1
    push_cast at h1
    exact h1
  obtain ⟨m, hm⟩ := orderOf_dvd_of_pow_eq_one hxa
  obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one hxe
  set d := orderOf (p : ZMod q) with hd
  have hy1 : ((p ^ d : ℕ) : ZMod q) = 1 := by
    push_cast
    exact pow_orderOf_eq_one _
  have hT : ¬ q ∣ ∑ j ∈ range m, (p ^ d) ^ j := by
    intro hT
    apply hqa
    rw [hm]
    exact Dvd.dvd.mul_left (dvd_of_dvd_geom_of_eq_one hT hy1) d
  have e1 : (∑ i ∈ range (N.factorization p + 1), (p : ℤ) ^ i) * ((p : ℤ) - 1) =
      (p : ℤ) ^ (N.factorization p + 1) - 1 := geom_sum_mul _ _
  have e2 : (∑ j ∈ range m, ((p : ℤ) ^ d) ^ j) * ((p : ℤ) ^ d - 1) =
      (p : ℤ) ^ (N.factorization p + 1) - 1 := by
    rw [geom_sum_mul, ← pow_mul, ← hm]
  have h1 : (q : ℤ) ^ 2 ∣ (∑ j ∈ range m, ((p : ℤ) ^ d) ^ j) * ((p : ℤ) ^ d - 1) := by
    rw [e2, ← e1]
    apply Dvd.dvd.mul_right
    exact_mod_cast hA
  have hcop : IsCoprime ((q : ℤ) ^ 2) (∑ j ∈ range m, ((p : ℤ) ^ d) ^ j) := by
    have := Nat.isCoprime_iff_coprime.2
      (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hT))
    exact_mod_cast this
  have h2 : (q : ℤ) ^ 2 ∣ (p : ℤ) ^ d - 1 := hcop.dvd_of_dvd_mul_left h1
  have h3 : (q : ℤ) ^ 2 ∣ (p : ℤ) ^ e - 1 := by
    refine h2.trans ?_
    have := sub_dvd_pow_sub_pow ((p : ℤ) ^ d) 1 k
    rwa [one_pow, ← pow_mul, ← hk] at this
  have hpe : (p : ℤ) ^ e = ∑ i ∈ range r, (q : ℤ) ^ i := by exact_mod_cast he.symm
  obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [hpe, hs, geom_succ, add_sub_cancel_left, pow_two] at h3
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.1.ne_zero
  have h4 : (q : ℤ) ∣ ∑ i ∈ range s, (q : ℤ) ^ i := (mul_dvd_mul_iff_left hq0).1 h3
  have h5 : q ∣ ∑ i ∈ range s, q ^ i := by exact_mod_cast h4
  have h6 := natCast_sum_eq_zero h5
  rw [ZMod.natCast_self] at h6
  obtain ⟨t, ht⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [ht, Finset.sum_range_succ'] at h6
  simp at h6

/-- Step 3a: for an odd prime `q` and a prime `p ≠ q`, `∑_{i<q} p^i` has a prime factor `≠ q`. -/
lemma exists_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hpq : p ≠ q) :
    ∃ ℓ, ℓ.Prime ∧ ℓ ∣ ∑ i ∈ range q, p ^ i ∧ ℓ ≠ q := by
  by_contra hcon
  push Not at hcon
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hΦ0 : (∑ i ∈ range q, p ^ i) ≠ 0 := (sum_pos (by omega)).ne'
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hΦ0 (fun hd hdd => hcon _ hd hdd)
  generalize (∑ i ∈ range q, p ^ i).primeFactorsList.length = k at hpow
  have hgt : q < ∑ i ∈ range q, p ^ i := by
    obtain ⟨s, hs⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
    have hle : ∀ i ∈ range s, 2 ≤ p ^ (i + 1) := fun i _ =>
      le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero i) p)
    have hsum := Finset.sum_le_sum hle
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    rw [hs, Finset.sum_range_succ', pow_zero]
    omega
  have hk : 2 ≤ k := by
    by_contra hk
    push Not at hk
    interval_cases k
    · rw [hpow, pow_zero] at hgt; omega
    · rw [hpow, pow_one] at hgt; omega
  have hq2 : q ^ 2 ∣ ∑ i ∈ range q, p ^ i := by
    rw [hpow]
    exact pow_dvd_pow q hk
  have hqΦ : q ∣ ∑ i ∈ range q, p ^ i := (dvd_pow_self q two_ne_zero).trans hq2
  have hx0 : (p : ZMod q) ≠ 0 := by
    intro h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 ((ZMod.natCast_eq_zero_iff _ _).1 h0)).symm
  have hxq : (p : ZMod q) ^ q = 1 := pow_eq_one_of_dvd_geom hqΦ
  have hfermat : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hx1 : (p : ZMod q) = 1 := by
    have h : (p : ZMod q) ^ q = (p : ZMod q) ^ (q - 1) * (p : ZMod q) := by
      rw [← pow_succ, Nat.sub_add_cancel hq.one_lt.le]
    rw [hxq, hfermat, one_mul] at h
    exact h.symm
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (p : ℤ) = 1 + q * b := by
    have hdvd : (q : ℤ) ∣ (p : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hx1, sub_self]
    obtain ⟨b, hb⟩ := hdvd
    exact ⟨b, by linarith⟩
  have hsq := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) b (hq.odd_of_ne_two (by omega))
  simp only [one_pow, mul_one] at hsq
  rw [← hb] at hsq
  have h2 : (q : ℤ) ^ 2 ∣ ∑ i ∈ range q, (p : ℤ) ^ i := by exact_mod_cast hq2
  have h3 : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
    have := dvd_sub h2 hsq
    rwa [sub_sub_cancel] at this
  have hq3' : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have := Int.le_of_dvd (by omega) h3
  nlinarith

/-- **Theorem.** In a perfect number `N` that is odd, if a prime `p` is such that every other
prime factor of `N` occurs to exactly the power `r - 1`, with `r ≥ 3` prime, then `r ∣ N`. -/
theorem prime_dvd (N p r : ℕ) (hN : N.Perfect) (hodd : Odd N) (hp : p.Prime) (hr : r.Prime)
    (hr3 : 3 ≤ r) (hexp : ∀ q, q.Prime → q ∣ N → q ≠ p → N.factorization q = r - 1) :
    r ∣ N := by
  by_contra hrN
  have hpos : N ≠ 0 := hN.2.ne'
  have hperf : σ 1 N = 2 * N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).1 hN
  have H : Setup N p r := ⟨hpos, hodd, hperf, hp, hr, hr3,
    fun q hq => hexp q hq.1 hq.2.1 hq.2.2⟩
  obtain ⟨q0, hq0⟩ := exists_InS H
  have hS : (N.primeFactors.erase p).Nonempty :=
    ⟨q0, Finset.mem_erase.2 ⟨hq0.2.2, mem_primeFactors_of_InS H hq0⟩⟩
  -- the largest non-special prime
  obtain ⟨q, hqS, hqmax⟩ : ∃ q ∈ N.primeFactors.erase p, ∀ t ∈ N.primeFactors.erase p, t ≤ q :=
    ⟨_, Finset.max'_mem _ hS, fun t ht => Finset.le_max' _ t ht⟩
  have hq : InS N p q := InS_of_mem_erase hqS
  have hq3 : 3 ≤ q := by
    obtain ⟨j, hj⟩ := odd_of_InS H hq
    have := hq.1.two_le
    omega
  obtain ⟨m, hm⟩ := dvd_succ H hrN hq
  obtain ⟨ℓ, hℓ, hℓΦ, hℓq⟩ := exists_prime_ne hp hq.1 hq3 hq.2.2.symm
  have hΦσ : (∑ i ∈ range q, p ^ i) ∣ σ 1 N := by
    rw [sigma_split H, hm, geom_split p q m hp.two_le, mul_assoc]
    exact dvd_mul_right _ _
  have hΦodd := geom_sum_odd p q (Nat.odd_iff.1 (odd_of_InS H hq))
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hℓΦ
    omega
  have hℓN : ℓ ∣ N := dvd_N H (hℓΦ.trans hΦσ) (hℓ.odd_of_ne_two hℓ2)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact q.Prime := ⟨hq.1⟩
  have hℓp : ℓ ≠ p := by
    rintro rfl
    have h0 := natCast_sum_eq_zero hℓΦ
    rw [ZMod.natCast_self] at h0
    obtain ⟨t, ht⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
    rw [ht, Finset.sum_range_succ'] at h0
    simp at h0
  have hle : ℓ ≤ q := hqmax ℓ (Finset.mem_erase.2 ⟨hℓp, mem_primeFactors_of_InS H ⟨hℓ, hℓN, hℓp⟩⟩)
  have hx1 : (p : ZMod ℓ) ≠ 1 := by
    intro h1
    exact hℓq ((Nat.prime_dvd_prime_iff_eq hℓ hq.1).1 (dvd_of_dvd_geom_of_eq_one hℓΦ h1))
  have hx0 : (p : ZMod ℓ) ≠ 0 := ne_zero_of_dvd_geom hℓ (by omega) hℓΦ
  have hord : orderOf (p : ZMod ℓ) = q := orderOf_eq_prime (pow_eq_one_of_dvd_geom hℓΦ) hx1
  have hdvd : q ∣ ℓ - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have := Nat.le_of_dvd (by have := hℓ.two_le; omega) hdvd
  omega

end OPNPrime

#print axioms OPNPrime.prime_dvd
