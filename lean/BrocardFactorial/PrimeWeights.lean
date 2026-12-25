/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-/
module

public import BrocardFactorial.SpectralConstants
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Summing local orders in the twelfth-power cover

The active weight is a sum over rational primes, after adding local degree
weights over each prime. The two wild primes are treated separately, even
when neither divides the numerator or denominator of the reduced fraction.
-/

@[expose] public section
namespace BrocardFactorial

noncomputable section
open Finset Real

/-- Activation threshold and contact order in Proposition 6.1, in units of log p. -/
def contactOrder (N p : ℕ) : ℕ :=
  if p = 2 ∨ p = 3 then
    if 5 ≤ N.factorization p then N.factorization p - (12 : ℕ).factorization p else 0
  else if 2 ≤ N.factorization p then N.factorization p else 0

/-- Sum of the active contacts before multiplication by the interval weight. -/
def contactSum (N : ℕ) : ℝ :=
  ∑ p ∈ N.primeFactors, (contactOrder N p : ℝ) * log p

theorem log_factorization {N : ℕ} (hN : N ≠ 0) :
    log N = ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * log p := by
  have hf : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N :=
    Nat.prod_factorization_pow_eq_self hN
  calc
    log N = log (∏ p ∈ N.primeFactors, (p : ℝ) ^ N.factorization p) := by
      congr 1
      exact_mod_cast hf.symm
    _ = _ := by
      rw [Real.log_prod]
      · simp only [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

private lemma log_prime_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_le)

private lemma twelve_two : (12 : ℕ).factorization 2 = 2 := by
  rw [Nat.factorization_def _ Nat.prime_two]
  decide +kernel

private lemma twelve_three : (12 : ℕ).factorization 3 = 1 := by
  rw [Nat.factorization_def _ Nat.prime_three]
  decide +kernel

/-- Every positive contact satisfies the strict Hensel criterion. -/
theorem contact_admissible {N p : ℕ} (hp : p.Prime) (hc : 0 < contactOrder N p) :
    2 * (12 : ℕ).factorization p < N.factorization p ∧
    contactOrder N p = N.factorization p - (12 : ℕ).factorization p ∧
    2 ≤ contactOrder N p := by
  by_cases hw : p = 2 ∨ p = 3
  · rcases hw with rfl | rfl <;> simp [contactOrder, twelve_two, twelve_three] at hc ⊢ <;>
      split_ifs at * <;> omega
  have hn : ¬p ∣ 12 := by
    rw [show (12 : ℕ) = 2 * 2 * 3 by decide, hp.dvd_mul, hp.dvd_mul]
    have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; have := hp.two_le; omega
    have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; have := hp.two_le; omega
    simp [h2, h3]
  simp only [contactOrder, ite_eq_right hw, Nat.factorization_eq_zero_of_not_dvd hn] at hc ⊢
  split_ifs at * <;> omega

/-- Simple prime factors can be lost when multiplying by g only at primes of g. -/
theorem simple_product_scaling {g N : ℕ} (hg : g ≠ 0) (hN : N ≠ 0) :
    simplePrimeProd N ∣ g * simplePrimeProd (g*N) := by
  unfold simplePrimeProd
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).prime
  · intro p hp
    obtain ⟨hpN, hm⟩ := mem_filter.mp hp
    by_cases hpg : p ∣ g
    · exact dvd_mul_of_dvd_left hpg _
    apply dvd_mul_of_dvd_right
    apply Finset.dvd_prod_of_mem
    refine mem_filter.mpr ⟨Nat.primeFactors_mono (dvd_mul_left N g) (mul_ne_zero hg hN) hpN, ?_⟩
    rw [Nat.factorization_mul hg hN, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpg, zero_add, hm]

private lemma weight_sum {N : ℕ} (hN : N ≠ 0) :
    powerfulLogWeight N =
      ∑ p ∈ N.primeFactors, (if 2 ≤ N.factorization p then (N.factorization p : ℝ) else 0) *
        log p := by
  unfold powerfulLogWeight simplePrimeProd
  rw [log_factorization hN, Nat.cast_prod, log_prod, sum_filter, ← sum_sub_distrib]
  · apply sum_congr rfl
    intro p hp
    have hpos : 0 < N.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    by_cases h : N.factorization p = 1
    · simp [h]
    · simp [h, show 2 ≤ N.factorization p by omega]
  · intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero

/-- Positive integers prime to 6 (such as factorial shifts `n! ± 1` for `n ≥ 3`) suffer no loss of active weight. -/
theorem contact_exact {N : ℕ} (hN : N ≠ 0) (h2 : ¬2 ∣ N) (h3 : ¬3 ∣ N) :
    contactSum N = powerfulLogWeight N := by
  rw [weight_sum hN]
  apply sum_congr rfl
  intro p hp
  have h := Nat.dvd_of_mem_primeFactors hp
  have hw : ¬ (p = 2 ∨ p = 3) := by rintro (rfl | rfl) <;> contradiction
  simp [contactOrder, hw]

theorem contact_le_log {N : ℕ} (hN : N ≠ 0) : contactSum N ≤ log N := by
  rw [log_factorization hN]
  apply sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_right _ (log_prime_nonneg (Nat.prime_of_mem_primeFactors hp))
  exact_mod_cast (show contactOrder N p ≤ N.factorization p by unfold contactOrder; split_ifs <;> omega)

private lemma cost_single (N q : ℕ) (hq : q.Prime) :
    (∑ p ∈ N.primeFactors, if p = q then 4 * log p else 0) ≤ 4 * log q := by
  rw [Finset.sum_ite_eq']
  split
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (log_prime_nonneg hq)

private lemma cost_both {N : ℕ} (hN : N ≠ 0) :
    powerfulLogWeight N ≤ contactSum N + 4 * log 6 := by
  rw [weight_sum hN, show (6 : ℝ) = 2 * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), mul_add]
  refine le_trans ?_ (add_le_add (le_refl (contactSum N))
    (add_le_add (cost_single N 2 Nat.prime_two) (cost_single N 3 Nat.prime_three)))
  unfold contactSum
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hl := log_prime_nonneg (Nat.prime_of_mem_primeFactors hp)
  by_cases hw : p = 2 ∨ p = 3
  · rcases hw with rfl | rfl <;>
      simp only [contactOrder, twelve_two, twelve_three, or_true, true_or,
        ite_true, ite_false, show ¬ (2 : ℕ) = 3 by decide, show ¬ (3 : ℕ) = 2 by decide,
        zero_add, add_zero] <;>
      rw [← add_mul] <;> apply mul_le_mul_of_nonneg_right _ hl <;>
      split_ifs <;> norm_cast <;> omega
  · obtain ⟨h2,h3⟩ := not_or.mp hw
    simp [contactOrder, h2, h3]

/-- The simple-prime and wild-prime costs in (6.6), with no assumption about
the intersection of the prime factors of g and N. -/
theorem contact_lower {g N : ℕ} (hg : g ≠ 0) (hN : N ≠ 0) :
    log N - log g - log (simplePrimeProd (g * N)) - 4 * log 6 ≤ contactSum N := by
  have hs := (target1_spectral_constants_and_simple_primes.1 N).2.2.1
  have ht := (target1_spectral_constants_and_simple_primes.1 (g * N)).2.2.1
  have hm := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hg) ht) (simple_product_scaling hg hN)
  have he := log_le_log (show (0 : ℝ) < simplePrimeProd N by exact_mod_cast hs)
    (show (simplePrimeProd N : ℝ) ≤ ↑(g * simplePrimeProd (g*N)) by exact_mod_cast hm)
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at he
  have h := cost_both hN
  unfold powerfulLogWeight at h
  linarith

end
end BrocardFactorial
