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

public import BrocardFactorial.Core
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Target 1 — Exact Spectral Constants and Simple Prime Factor Algebra

Proves `target1_spectral_constants_and_simple_primes` unconditionally from Mathlib:
- Section 1 Eq. (1.2): `IsPowerful M ↔ 1 ≤ M ∧ simplePrimeProd M = 1`, `simplePrimeProd M ∣ M`,
  `1 ≤ simplePrimeProd M`, and `IsThreeFull M → IsPowerful M`;
- Lemma 4.1 Eq. (4.3): exact closed form `QStar = 1 - √(5/8)` and rational bounds
  `40/191 < QStar < 21/100`, `49/1146 < QStar - 1/6`, `49/240 < 1 - 1/(6 QStar)`, `1/QStar < 191/40`;
- Proposition 5.1 Eq. (5.2): exact closed form `QThree = (4 √(8/9) - 2)/7`, `43/500 < QThree - 1/6`,
  and `QThree < 1`;
- Proposition 6.1 & Corollary 6.2 constant bounds: `2 QStar - 1/12 < 1`,
  `10 + QStar(1 + 4 log 6) < 20`, `20/QStar < 191/2`, `0 < (49/240) * 1000 * log 2 - 191/2`,
  and `600 < 1000 * log 2`.
-/

namespace BrocardFactorial

open scoped BigOperators

/-! ### 1. Simple Prime Factors and Powerful Numbers (Section 1, Eq. 1.2) -/

private lemma simple_prime_algebra (M : ℕ) :
    (IsPowerful M ↔ 1 ≤ M ∧ simplePrimeProd M = 1) ∧
    simplePrimeProd M ∣ M ∧ 1 ≤ simplePrimeProd M ∧ (IsThreeFull M → IsPowerful M) := by
  have hprod_pos : 1 ≤ simplePrimeProd M := by
    unfold simplePrimeProd
    apply Nat.one_le_iff_ne_zero.mpr
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hdvd : simplePrimeProd M ∣ M := by
    unfold simplePrimeProd
    apply Finset.prod_primes_dvd M
    · intro p hp; exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime
    · intro p hp; exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hiff : IsPowerful M ↔ 1 ≤ M ∧ simplePrimeProd M = 1 := by
    constructor
    · intro hP
      refine ⟨hP.1, ?_⟩
      unfold simplePrimeProd
      have hemp : M.primeFactors.filter (fun p => M.factorization p = 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hge2 := hP.2 p hp_prime hp_dvd
        omega
      rw [hemp, Finset.prod_empty]
    · rintro ⟨hM1, hprod1⟩
      refine ⟨hM1, ?_⟩
      intro p hp hdvd_p
      have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd_p, by omega⟩
      have hv_pos : 1 ≤ M.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      by_contra hlt
      have hv1 : M.factorization p = 1 := by omega
      have hmem_f : p ∈ M.primeFactors.filter (fun q => M.factorization q = 1) :=
        Finset.mem_filter.mpr ⟨hmem, hv1⟩
      have hp_dvd_1 : p ∣ 1 := by
        rw [← hprod1]
        exact Finset.dvd_prod_of_mem _ hmem_f
      have : p ≤ 1 := Nat.le_of_dvd zero_lt_one hp_dvd_1
      exact absurd this (by have := hp.two_le; omega)
  have h3to2 : IsThreeFull M → IsPowerful M := fun h =>
    ⟨h.1, fun p hp hd => le_trans (by norm_num) (h.2 p hp hd)⟩
  exact ⟨hiff, hdvd, hprod_pos, h3to2⟩

/-! ### 2. Exact Closed Forms and Rational Bounds for `QStar` and `QThree` -/

private lemma QStar_closed_form_and_bounds :
    QStar = 1 - Real.sqrt (5 / 8) ∧
    (40 : ℝ) / 191 < QStar ∧ QStar < 21 / 100 ∧
    (49 : ℝ) / 1146 < QStar - 1 / 6 ∧
    (49 : ℝ) / 240 < 1 - 1 / (6 * QStar) ∧
    1 / QStar < 191 / 40 := by
  have hsq : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  have hsq_pos : 0 < Real.sqrt (5 / 8) := Real.sqrt_pos.mpr (by norm_num)
  have hb_pos : 0 < 1 + Real.sqrt (5 / 8) := by linarith
  have hQ_eq : QStar = 1 - Real.sqrt (5 / 8) := by
    unfold QStar J2Star RStar bStar
    have hR_ne : 8 * (1 + Real.sqrt (5 / 8)) / 3 - 1 / (1 + Real.sqrt (5 / 8)) ≠ 0 := by
      have h1 : 1 / (1 + Real.sqrt (5 / 8)) < 1 := (div_lt_one hb_pos).mpr (by linarith)
      linarith
    rw [div_eq_iff hR_ne]
    field_simp [ne_of_gt hb_pos]
    nlinarith [hsq]
  have hsq_lt : Real.sqrt (5 / 8) < 151 / 191 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq_gt : (79 : ℝ) / 100 < Real.sqrt (5 / 8) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hQ_gt : (40 : ℝ) / 191 < QStar := by linarith
  have hQ_lt : QStar < 21 / 100 := by linarith
  have hQ_pos : 0 < QStar := by linarith
  have hinv_lt : 1 / QStar < 191 / 40 := by
    rw [div_lt_div_iff₀ hQ_pos (by norm_num)]
    linarith
  have h16_gt : (49 : ℝ) / 240 < 1 - 1 / (6 * QStar) := by
    have h6 : 1 / (6 * QStar) < 191 / 240 := by
      have : 1 / (6 * QStar) = (1 / QStar) / 6 := by ring
      rw [this]
      linarith
    linarith
  exact ⟨hQ_eq, hQ_gt, hQ_lt, by linarith, h16_gt, hinv_lt⟩

private lemma QThree_closed_form_and_bounds :
    QThree = (4 * Real.sqrt (8 / 9) - 2) / 7 ∧
    (43 : ℝ) / 500 < QThree - 1 / 6 ∧ QThree < 1 := by
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hQ3_eq : QThree = (4 * Real.sqrt (8 / 9) - 2) / 7 := by
    unfold QThree J3Three RThree
    field_simp [ne_of_gt h3_pos]
  have h89_gt : (11306 : ℝ) / 12000 < Real.sqrt (8 / 9) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h89_lt : Real.sqrt (8 / 9) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨hQ3_eq, ?_, ?_⟩
  · rw [hQ3_eq]; linarith
  · rw [hQ3_eq]; linarith

private lemma spectral_constant_ceilings :
    2 * QStar - 1 / 12 < 1 ∧
    10 + QStar * (1 + 4 * Real.log 6) < 20 ∧
    20 / QStar < 191 / 2 ∧
    0 < (49 : ℝ) / 240 * 1000 * Real.log 2 - 191 / 2 ∧
    600 < 1000 * Real.log 2 := by
  have hQ := QStar_closed_form_and_bounds
  have hQ_pos : 0 < QStar := by linarith [hQ.2.1]
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog6_lt : Real.log 6 < 3 * Real.log 2 := by
    have h68 : (6 : ℝ) < (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have := Real.log_lt_log (by norm_num) h68
    simpa [Real.log_pow] using this
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  refine ⟨by linarith [hQ.2.2.1], ?_, ?_, by linarith, by linarith⟩
  · have h1 : 1 + 4 * Real.log 6 < 10 := by linarith
    nlinarith [hQ.2.2.1]
  · have : 20 / QStar = 20 * (1 / QStar) := by ring
    rw [this]
    linarith [hQ.2.2.2.2.2]

/-! ### 3. Assembly of Target 1 -/

/-- **Target 1 (Sec. 1 Eq. (1.2), Lemma 4.1 Eq. (4.3), Prop. 5.1 Eq. (5.2), Prop. 6.1/Cor. 6.2 constants — Unconditional).** -/
public theorem target1_spectral_constants_and_simple_primes :
    (∀ M : ℕ, (IsPowerful M ↔ 1 ≤ M ∧ simplePrimeProd M = 1) ∧
      simplePrimeProd M ∣ M ∧ 1 ≤ simplePrimeProd M ∧ (IsThreeFull M → IsPowerful M)) ∧
    (QStar = 1 - Real.sqrt (5 / 8) ∧
      (40 : ℝ) / 191 < QStar ∧ QStar < 21 / 100 ∧
      (49 : ℝ) / 1146 < QStar - 1 / 6 ∧
      (49 : ℝ) / 240 < 1 - 1 / (6 * QStar) ∧
      1 / QStar < 191 / 40) ∧
    (QThree = (4 * Real.sqrt (8 / 9) - 2) / 7 ∧
      (43 : ℝ) / 500 < QThree - 1 / 6 ∧ QThree < 1) ∧
    (2 * QStar - 1 / 12 < 1 ∧
      10 + QStar * (1 + 4 * Real.log 6) < 20 ∧
      20 / QStar < 191 / 2 ∧
      0 < (49 : ℝ) / 240 * 1000 * Real.log 2 - 191 / 2 ∧
      600 < 1000 * Real.log 2) :=
  ⟨simple_prime_algebra,
   QStar_closed_form_and_bounds,
   QThree_closed_form_and_bounds,
   spectral_constant_ceilings⟩

end BrocardFactorial
