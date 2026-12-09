import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.FinCases

/-!
# A prime `x` with `x^2 + x + 1` square-full

Answers Question 9 of P. Ochem and J. Zelinsky, *On odd perfect numbers with exactly one even
exponent greater than 2* (arXiv:2607.19746): such a prime exists.

    x = 47116128896261596331524418282573,
    x^2 + x + 1 = 7^3 · 2544031832644333879196802002161^2.

Every prime factor of `7^3 · a^2` divides it at least twice, so the number is square-full.
Primality of `x` is proved by a Pratt certificate: Lucas's test (`lucas_primality`) at every node,
with the modular powers evaluated by `reduce_mod_char` and the leaves proved prime by `norm_num`.

The example comes from the Pell equation `X^2 - 343 Y^2 = -3` (`X = 2x + 1`, `Y = 2a`), whose
smallest solution `(37, 2)` gives `18^2 + 18 + 1 = 7^3`.
-/

namespace OZ9

/-- Lucas's test as a certificate: a full factorization of `p - 1` into primes, and a witness `a`
of order `p - 1`. -/
theorem pratt {p : ℕ} (a : ZMod p) (l : List (ℕ × ℕ)) (_hp : 2 ≤ p)
    (hn : p - 1 = (l.map fun x => x.1 ^ x.2).prod)
    (hprime : ∀ x ∈ l, x.1.Prime)
    (hpow : a ^ (p - 1) = 1)
    (hq : ∀ x ∈ l, a ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  have hmem : ∀ {r : ℕ}, r.Prime → r ∣ p - 1 → ∃ x ∈ l, x.1 = r := by
    intro r hr h
    rw [hn] at h
    clear hn hpow hq _hp
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at h
      exact absurd h hr.one_lt.ne'
    | cons y t ih =>
      simp only [List.map_cons, List.prod_cons] at h
      rcases (Nat.Prime.dvd_mul hr).1 h with h1 | h1
      · refine ⟨y, by simp, ?_⟩
        exact ((Nat.prime_dvd_prime_iff_eq hr (hprime y (by simp))).1 (hr.dvd_of_dvd_pow h1)).symm
      · obtain ⟨z, hz, hz'⟩ := ih (fun w hw => hprime w (List.mem_cons_of_mem _ hw)) h1
        exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩
  apply lucas_primality p a hpow
  intro r hr hdvd
  obtain ⟨x, hx, rfl⟩ := hmem hr hdvd
  exact hq x hx

set_option maxRecDepth 100000 in
theorem prime_666928600411 : Nat.Prime 666928600411 :=
  pratt (13 : ZMod 666928600411) [(2, 1), (3, 1), (5, 1), (23, 1), (966563189, 1)] (by norm_num) (by norm_num)
    (by
      intro x hx
      fin_cases hx
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by reduce_mod_char)
    (by
      intro x hx
      fin_cases hx <;> (dsimp only; intro h; reduce_mod_char at h; exact absurd h (by decide)))

set_option maxRecDepth 100000 in
theorem prime_12004714807399 : Nat.Prime 12004714807399 :=
  pratt (6 : ZMod 12004714807399) [(2, 1), (3, 2), (666928600411, 1)] (by norm_num) (by norm_num)
    (by
      intro x hx
      fin_cases hx
      · norm_num
      · norm_num
      · exact prime_666928600411)
    (by reduce_mod_char)
    (by
      intro x hx
      fin_cases hx <;> (dsimp only; intro h; reduce_mod_char at h; exact absurd h (by decide)))

set_option maxRecDepth 100000 in
theorem prime_192750846182877882539 : Nat.Prime 192750846182877882539 :=
  pratt (2 : ZMod 192750846182877882539) [(2, 1), (17, 2), (27779, 1), (12004714807399, 1)] (by norm_num) (by norm_num)
    (by
      intro x hx
      fin_cases hx
      · norm_num
      · norm_num
      · norm_num
      · exact prime_12004714807399)
    (by reduce_mod_char)
    (by
      intro x hx
      fin_cases hx <;> (dsimp only; intro h; reduce_mod_char at h; exact absurd h (by decide)))

set_option maxRecDepth 100000 in
theorem prime_47116128896261596331524418282573 : Nat.Prime 47116128896261596331524418282573 :=
  pratt (2 : ZMod 47116128896261596331524418282573) [(2, 2), (6299, 1), (9701563, 1), (192750846182877882539, 1)] (by norm_num) (by norm_num)
    (by
      intro x hx
      fin_cases hx
      · norm_num
      · norm_num
      · norm_num
      · exact prime_192750846182877882539)
    (by reduce_mod_char)
    (by
      intro x hx
      fin_cases hx <;> (dsimp only; intro h; reduce_mod_char at h; exact absurd h (by decide)))

/-- **Answer to Question 9.** There is a prime `x` such that `x^2 + x + 1` is square-full:
every prime dividing it divides it at least twice. -/
theorem answer :
    ∃ x : ℕ, x.Prime ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ x ^ 2 + x + 1 → ℓ ^ 2 ∣ x ^ 2 + x + 1 := by
  refine ⟨47116128896261596331524418282573, prime_47116128896261596331524418282573, ?_⟩
  intro ℓ hℓ hdvd
  have e : (47116128896261596331524418282573 : ℕ) ^ 2 + 47116128896261596331524418282573 + 1 =
      7 ^ 3 * 2544031832644333879196802002161 ^ 2 := by norm_num
  rw [e] at hdvd ⊢
  rcases (Nat.Prime.dvd_mul hℓ).1 hdvd with h | h
  · have h7 : ℓ = 7 := (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).1 (hℓ.dvd_of_dvd_pow h)
    subst h7
    exact Dvd.dvd.mul_right (pow_dvd_pow 7 (by norm_num)) _
  · exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (hℓ.dvd_of_dvd_pow h) 2) _

end OZ9

#print axioms OZ9.answer
