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

public import BrocardFactorial.PrimeWeights
import BrocardFactorial.LocalStability
import BrocardFactorial.UniversalGap
import BrocardFactorial.LegendreTelescoping
import Mathlib.Tactic

/-!
# Pole losses for the reduced fraction and exact factorial specialization
-/
@[expose] public section
noncomputable section
namespace BrocardFactorial
open Real Finset

/-- All primes where contact, pole order or loss can be nonzero. -/
def coverSupport (D U N : ℕ) : Finset ℕ :=
  insert 2 (insert 3 ((D * U).primeFactors ∪ N.primeFactors))

theorem support_prime {D U N p : ℕ} (hp : p ∈ coverSupport D U N) : p.Prime := by
  simp only [coverSupport, mem_insert, mem_union] at hp
  rcases hp with rfl | rfl | h | h
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_of_mem_primeFactors h
  · exact Nat.prime_of_mem_primeFactors h

/-- Absolute difference in exponents before taking a twelfth root. -/
def poleIndex (D U p : ℕ) : ℕ :=
  Int.natAbs ((D.factorization p : ℤ) - U.factorization p)

/-- Normalized inactive loss, vanishing off the support and at active primes. -/
def lossOrder (D U N p : ℕ) : ℝ :=
  if contactOrder N p = 0 ∧ (p = 2 ∨ p = 3 ∨ p ∣ D * U) then
    localDefect p (poleIndex D U p) else 0

/-- The entire loss after division by R. -/
def coverLoss (D U N : ℕ) : ℝ :=
  ∑ p ∈ coverSupport D U N, lossOrder D U N p * log p

theorem contact_zero_of_not_dvd {N p : ℕ} (h : ¬p ∣ N) : contactOrder N p = 0 := by
  simp [contactOrder, Nat.factorization_eq_zero_of_not_dvd h]

private lemma tame_defect {p : ℕ} (hp : p.Prime) (h : 3 < p) (r : ℕ) :
    localDefect p r = max 0 (1 - (r : ℝ) / 12) := by
  have hn : ¬p ∣ 12 := by
    rw [show (12 : ℕ) = 2 * 2 * 3 by decide, hp.dvd_mul, hp.dvd_mul]
    have h2 : ¬p ∣ 2 := fun h' => by have := Nat.le_of_dvd (by decide : 0 < 2) h'; omega
    have h3 : ¬p ∣ 3 := fun h' => by have := Nat.le_of_dvd (by decide : 0 < 3) h'; omega
    simp [h2,h3]
  simp [localDefect, g0Val, show p ≠ 2 by omega, show p ≠ 3 by omega,
    Nat.factorization_eq_zero_of_not_dvd hn]

private lemma sum_exp_le {M : ℕ} (h : M ≠ 0) (s : Finset ℕ) :
    ∑ p ∈ s, (M.factorization p : ℝ) * log p ≤ log M := by
  rw [log_factorization h]
  calc
    _ = ∑ p ∈ s ∩ M.primeFactors, (M.factorization p : ℝ) * log p := by
      symm
      apply sum_subset inter_subset_left
      intro p hp hn
      have he : M.factorization p = 0 := by
        by_contra he
        exact hn (mem_inter.mpr ⟨hp, Finsupp.mem_support_iff.mpr he⟩)
      simp [he]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro p hp _
      exact mul_nonneg (Nat.cast_nonneg _)
        (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))

private lemma sum_tame_le (X : ℕ) (s : Finset ℕ) :
    ∑ p ∈ s, (if p ∈ X.primeFactors then max 0 (1 - (X.factorization p : ℝ) / 12)
      else 0) * log p ≤ tameLoss X := by
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2) ?_
  intro p hp _
  exact mul_nonneg (le_max_left _ _)
    (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))

private lemma local_cost {X g U N p : ℕ} (hX : 0 < X) (hg : 0 < g) (hd : g ∣ X)
    (hU : 0 < U) (hcop : (X / g).Coprime U) (hp : Nat.Prime p) :
    lossOrder (X/g) U N p ≤
      (if p ∈ X.primeFactors then max 0 (1 - (X.factorization p : ℝ) / 12) else 0) +
      (g.factorization p : ℝ) / 12 + U.factorization p +
      ((if p = 2 then (5 : ℝ) / 2 else 0) + (if p = 3 then 3 / 2 else 0)) := by
  have ht : 0 ≤ (if p ∈ X.primeFactors then max 0 (1 - (X.factorization p : ℝ) / 12)
      else 0) := by split <;> simp
  unfold lossOrder
  split
  case isFalse => positivity
  case isTrue h =>
    by_cases hw : p = 2 ∨ p = 3
    case pos =>
      rcases hw with rfl | rfl
      · apply le_add_of_nonneg_of_le (by positivity)
        have hf : (12 : ℕ).factorization 2 = 2 := by
          rw [Nat.factorization_def _ Nat.prime_two]; decide +kernel
        norm_num [localDefect, g0Val, hf]
        linarith [Nat.cast_nonneg (α := ℝ) (poleIndex (X/g) U 2)]
      · apply le_add_of_nonneg_of_le (by positivity)
        have hf : (12 : ℕ).factorization 3 = 1 := by
          rw [Nat.factorization_def _ Nat.prime_three]; decide +kernel
        norm_num [localDefect, g0Val, hf]
        linarith [Nat.cast_nonneg (α := ℝ) (poleIndex (X/g) U 3)]
    · have hdiv : p ∣ X / g * U := by tauto
      have h3 : 3 < p := by
        have := hp.two_le
        omega
      rw [tame_defect hp h3]
      apply le_add_of_le_of_nonneg _ (by positivity)
      have hm : p ∈ X.primeFactors ↔ p ∣ X := by simp [Nat.mem_primeFactors, hp, hX.ne']
      simpa only [hm, poleIndex] using
        target8_universal_gap_reduction_and_erdos_936.1 p X g U hp h3 hX hg hd hU hcop hdiv

/-- Total inactive loss of Proposition 6.1, Step 3. -/
theorem cover_loss_le {X g U N : ℕ} (hX : 0 < X) (hg : 0 < g) (hd : g ∣ X)
    (hU : 0 < U) (hcop : (X / g).Coprime U) :
    coverLoss (X / g) U N ≤ tameLoss X + log g / 12 + log U + 4 := by
  let s := coverSupport (X/g) U N
  have h2 : 2 ∈ s := by simp [s, coverSupport]
  have h3 : 3 ∈ s := by simp [s, coverSupport]
  have he := sum_le_sum (s := s) (fun p hp =>
    mul_le_mul_of_nonneg_right (local_cost (N := N) hX hg hd hU hcop (support_prime hp))
      (log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast (support_prime hp).one_le)))
  simp only [add_mul, sum_add_distrib, div_mul_eq_mul_div, ← sum_div, ite_mul, zero_mul,
    sum_ite_eq', h2, h3, ↓reduceIte, Nat.cast_ofNat] at he
  have ht := sum_tame_le X s
  simp only [ite_mul, zero_mul] at ht
  have hw := target7_local_defect_and_stability_margin.2.1
  unfold coverLoss
  change ∑ p ∈ s, _ ≤ _
  linarith only [he, ht, sum_exp_le hg.ne' s, sum_exp_le hU.ne' s, hw]

theorem no_common_prime {D U N p : ℕ} (hcop : D.Coprime U)
    (he : N = D + U ∨ N + U = D) (hp : p.Prime) (hd : p ∣ D) : ¬ p ∣ N := by
  intro hn
  have hu : p ∣ U := by
    rcases he with he | he
    · rw [he] at hn
      exact (Nat.dvd_add_iff_right hd).mpr hn
    · rw [← he] at hd
      exact (Nat.dvd_add_iff_right hn).mpr hd
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd hu)

private lemma factorial_term {n N p : ℕ} (hn : 100 ≤ n)
    (he : N = n.factorial + 1 ∨ N + 1 = n.factorial) (hp : p.Prime)
    (hd : p ∣ n.factorial) :
    lossOrder n.factorial 1 N p = max 0 (1 - (n.factorial.factorization p : ℝ) / 12) := by
  have hN := no_common_prime (Nat.coprime_one_right _) he hp hd
  have hindex : poleIndex n.factorial 1 p = n.factorial.factorization p := by
    simp [poleIndex]
  have hc := contact_zero_of_not_dvd hN
  simp only [lossOrder, hc, mul_one, hd, or_true, and_self, ↓reduceIte, hindex]
  have h := target2_telescoping_legendre_and_factorial_log.2.2.2.1 n hn
  have hw := target7_local_defect_and_stability_margin.1
  by_cases h3 : 3 < p
  · exact tame_defect hp h3 _
  have : p = 2 ∨ p = 3 := by have := hp.two_le; omega
  rcases this with rfl | rfl
  · rw [hw.2.1 _ h.1, max_eq_left]
    have : (30 : ℝ) ≤ n.factorial.factorization 2 := by exact_mod_cast h.1
    linarith
  · rw [hw.2.2.1 _ h.2, max_eq_left]
    have : (18 : ℝ) ≤ n.factorial.factorization 3 := by exact_mod_cast h.2
    linarith

/-- Exact specialization at N = n! ± 1. The wild primes are poles but
their first-order losses vanish. -/
theorem factorial_local_weights {n N : ℕ} (hn : 100 ≤ n)
    (he : N = Nat.factorial n + 1 ∨ N + 1 = Nat.factorial n) :
    ¬2 ∣ N ∧ ¬3 ∣ N ∧ contactSum N = powerfulLogWeight N ∧
      coverLoss (Nat.factorial n) 1 N = tameLoss (Nat.factorial n) := by
  have h2 := Nat.dvd_factorial (by decide : 0 < 2) (show 2 ≤ n by omega)
  have h3 := Nat.dvd_factorial (by decide : 0 < 3) (show 3 ≤ n by omega)
  have hN2 := no_common_prime (Nat.coprime_one_right _) he Nat.prime_two h2
  have hN3 := no_common_prime (Nat.coprime_one_right _) he Nat.prime_three h3
  have hN : N ≠ 0 := fun h => hN2 (h.symm ▸ dvd_zero 2)
  refine ⟨hN2, hN3, contact_exact hN hN2 hN3, ?_⟩
  unfold coverLoss tameLoss
  have hs : n.factorial.primeFactors ⊆ coverSupport n.factorial 1 N := by
    intro p hp
    simp [coverSupport, hp]
  rw [← sum_subset hs]
  · apply sum_congr rfl
    intro p hp
    rw [factorial_term hn he (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  · intro p hp hn'
    have hnd : ¬p ∣ n.factorial :=
      fun h => hn' (Nat.mem_primeFactors.mpr ⟨support_prime hp, h, Nat.factorial_ne_zero _⟩)
    have he2 : p ≠ 2 := by rintro rfl; contradiction
    have he3 : p ≠ 3 := by rintro rfl; contradiction
    simp [lossOrder, he2, he3, hnd]

end BrocardFactorial
end
