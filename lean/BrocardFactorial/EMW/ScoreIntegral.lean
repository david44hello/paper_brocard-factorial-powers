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

public import BrocardFactorial.EMW.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Exact Local Spectral Score Integrals (`[OAI26emw, Definition 3.4 & Lemma 15.10]`)

Evaluates the Definition 3.4 integral
`emwPsi a b w c d = (∫ u in a..b, min (2 * w) (min (2 * c / u) (w + d / u)) / u) - log (b / a) * w`
for the two quadratic intervals `a = 3 / (8 * b)`, `b ∈ {√3, bStar}`:
- Inactive places (`w = 0`, `c = 0`, `d ≤ 0`): `emwPsi a b 0 0 d = (8 * b / 3 - 1 / b) * d`;
- Active places (`c > 0`, `q ∈ [1/2, 1]`, `d = q * c`, `t = (2 / √3) * √(q * (2 - q))`,
  `w = t * c`): `emwPsi a b w c d - w * log 2 = ((4 / √3) * √(q * (2 - q)) - 2 / b) * c`.
-/

@[expose] public section

namespace BrocardFactorial
namespace EMW

noncomputable section

private lemma integral_inv_sq_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    ∫ u in x..y, (u ^ 2)⁻¹ = 1 / x - 1 / y := by
  have h0 : (0 : ℝ) ∉ Set.uIcc x y := by
    rw [Set.uIcc_of_le hxy]
    intro h
    linarith [h.1]
  have heq : ∫ u in x..y, (u ^ 2)⁻¹ = ∫ u in x..y, u ^ (-2 : ℤ) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
  rw [heq, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  have h1 : (-2 : ℤ) + 1 = -1 := by norm_num
  rw [h1, zpow_neg_one, zpow_neg_one]
  push_cast
  field_simp [hx.ne', hy.ne']
  ring

private lemma integral_inv_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ∫ u in x..y, u⁻¹ = Real.log (y / x) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc x y := by
    rw [Set.uIcc_of_le hxy]
    intro h
    linarith [h.1]
  exact integral_inv h0

/-- Inactive-place score: for `w = c = 0` and `d ≤ 0`, `emwPsi a b 0 0 d = (1/a - 1/b) * d`. -/
theorem emwPsi_inactive {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : d ≤ 0) :
    emwPsi a b 0 0 d = (1 / a - 1 / b) * d := by
  unfold emwPsi
  rw [mul_zero (Real.log (b / a)), sub_zero]
  have hcongr :
      ∫ u in a..b, min (2 * 0) (min (2 * 0 / u) (0 + d / u)) / u =
      ∫ u in a..b, d * (u ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hab.le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have hdu : d / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd hu_pos.le
    simp only [mul_zero, zero_div, zero_add]
    rw [min_eq_right hdu, min_eq_right hdu]
    field_simp [hu_pos.ne']
  rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_sq_of_pos ha (ha.trans hab) hab.le]
  ring

/-- Weight multiplier range: for `q ∈ [1/2, 1]`, `1 ≤ (2 / √3) * √(q * (2 - q)) ≤ 2 / √3`. -/
theorem weight_mult_bounds {q : ℝ} (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 1) :
    1 ≤ (2 / Real.sqrt 3) * Real.sqrt (q * (2 - q)) ∧
    (2 / Real.sqrt 3) * Real.sqrt (q * (2 - q)) ≤ 2 / Real.sqrt 3 := by
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hq_lo : (3 / 4 : ℝ) ≤ q * (2 - q) := by nlinarith
  have hq_hi : q * (2 - q) ≤ 1 := by nlinarith
  have hsqrt_lo : Real.sqrt 3 / 2 ≤ Real.sqrt (q * (2 - q)) := by
    calc Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ Real.sqrt (q * (2 - q)) := Real.sqrt_le_sqrt hq_lo
  have hsqrt_hi : Real.sqrt (q * (2 - q)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hq_hi
  constructor
  · have h1 : (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 := by field_simp [hsq3_pos.ne']
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hsqrt_lo (by positivity)
  · exact mul_le_of_le_one_right (by positivity) hsqrt_hi

private lemma emwPsi_active_piecewise {a b q t c u₁ u₂ : ℝ}
    (ha_pos : 0 < a) (ht_pos : 0 < t) (hc_pos : 0 < c)
    (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 1)
    (hu₁ : u₁ = q / t) (hu₂ : u₂ = (2 - q) / t)
    (ha_u₁ : a ≤ u₁) (hu₁_u₂ : u₁ ≤ u₂) (hu₂_b : u₂ ≤ b) :
    ∫ u in a..b, min (2 * (t * c)) (min (2 * c / u) (t * c + q * c / u)) / u =
      (2 * (t * c)) * Real.log (u₁ / a) +
      ((t * c) * Real.log (u₂ / u₁) + (q * c) * (1 / u₁ - 1 / u₂)) +
      (2 * c) * (1 / u₂ - 1 / b) := by
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le ha_pos ha_u₁
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁_pos hu₁_u₂
  have hb_pos : 0 < b := lt_of_lt_of_le hu₂_pos hu₂_b
  have hcont : ContinuousOn
      (fun u : ℝ => min (2 * (t * c)) (min (2 * c / u) (t * c + q * c / u)) / u)
      (Set.Icc a b) := by
    have hne : ∀ u ∈ Set.Icc a b, u ≠ 0 := fun u hu => (lt_of_lt_of_le ha_pos hu.1).ne'
    fun_prop (disch := assumption)
  have hint1 : IntervalIntegrable
      (fun u : ℝ => min (2 * (t * c)) (min (2 * c / u) (t * c + q * c / u)) / u)
      MeasureTheory.volume a u₁ :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl (hu₁_u₂.trans hu₂_b))).intervalIntegrable_of_Icc ha_u₁
  have hint2 : IntervalIntegrable
      (fun u : ℝ => min (2 * (t * c)) (min (2 * c / u) (t * c + q * c / u)) / u)
      MeasureTheory.volume u₁ u₂ :=
    (hcont.mono (Set.Icc_subset_Icc ha_u₁ hu₂_b)).intervalIntegrable_of_Icc hu₁_u₂
  have hint3 : IntervalIntegrable
      (fun u : ℝ => min (2 * (t * c)) (min (2 * c / u) (t * c + q * c / u)) / u)
      MeasureTheory.volume u₂ b :=
    (hcont.mono (Set.Icc_subset_Icc (ha_u₁.trans hu₁_u₂) le_rfl)).intervalIntegrable_of_Icc hu₂_b
  have hI1 :
      ∫ u in a..u₁, min (2 * (t * c)) (min (2 * c / u) (t * c + q * c / u)) / u =
      (2 * (t * c)) * Real.log (u₁ / a) := by
    have hc1 :
        ∫ u in a..u₁, min (2 * (t * c)) (min (2 * c / u) (t * c + q * c / u)) / u =
        ∫ u in a..u₁, (2 * (t * c)) * u⁻¹ := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ha_u₁] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
      have htu : t * u ≤ q := (le_div_iff₀' ht_pos).mp (hu₁ ▸ hu.2)
      have hle1 : 2 * (t * c) ≤ t * c + q * c / u := by
        have : t * c ≤ q * c / u := by rw [le_div_iff₀ hu_pos]; nlinarith
        linarith
      have hle2 : 2 * (t * c) ≤ 2 * c / u := by
        rw [le_div_iff₀ hu_pos]; nlinarith
      rw [min_eq_left (le_min hle2 hle1), div_eq_mul_inv]
    rw [hc1, intervalIntegral.integral_const_mul, integral_inv_pos ha_pos ha_u₁]
  have hI2 :
      ∫ u in u₁..u₂, min (2 * (t * c)) (min (2 * c / u) (t * c + q * c / u)) / u =
      (t * c) * Real.log (u₂ / u₁) + (q * c) * (1 / u₁ - 1 / u₂) := by
    have hc2 :
        ∫ u in u₁..u₂, min (2 * (t * c)) (min (2 * c / u) (t * c + q * c / u)) / u =
        ∫ u in u₁..u₂, ((t * c) * u⁻¹ + (q * c) * (u ^ 2)⁻¹) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hu₁_u₂] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hu₁_pos hu.1
      have hlo : q ≤ t * u := (div_le_iff₀' ht_pos).mp (hu₁ ▸ hu.1)
      have hhi : t * u ≤ 2 - q := (le_div_iff₀' ht_pos).mp (hu₂ ▸ hu.2)
      have hle1 : t * c + q * c / u ≤ 2 * (t * c) := by
        have : q * c / u ≤ t * c := by rw [div_le_iff₀ hu_pos]; nlinarith
        linarith
      have hle2 : t * c + q * c / u ≤ 2 * c / u := by
        rw [← sub_nonneg]
        have heq : 2 * c / u - (t * c + q * c / u) = (2 * c - (t * c * u + q * c)) / u := by
          field_simp [hu_pos.ne']
        rw [heq]
        exact div_nonneg (by nlinarith) hu_pos.le
      rw [min_eq_right hle2, min_eq_right hle1]
      field_simp [hu_pos.ne']
    have hint2a : IntervalIntegrable (fun u : ℝ => (t * c) * u⁻¹) MeasureTheory.volume u₁ u₂ := by
      have hne : ∀ u ∈ Set.Icc u₁ u₂, u ≠ 0 := fun u hu => (lt_of_lt_of_le hu₁_pos hu.1).ne'
      exact ContinuousOn.intervalIntegrable_of_Icc hu₁_u₂ (by fun_prop (disch := assumption))
    have hint2b : IntervalIntegrable (fun u : ℝ => (q * c) * (u ^ 2)⁻¹) MeasureTheory.volume u₁ u₂ := by
      have hne : ∀ u ∈ Set.Icc u₁ u₂, u ^ 2 ≠ 0 := fun u hu =>
        pow_ne_zero 2 (lt_of_lt_of_le hu₁_pos hu.1).ne'
      exact ContinuousOn.intervalIntegrable_of_Icc hu₁_u₂ (by fun_prop (disch := assumption))
    rw [hc2, intervalIntegral.integral_add hint2a hint2b,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_inv_pos hu₁_pos hu₁_u₂, integral_inv_sq_of_pos hu₁_pos hu₂_pos hu₁_u₂]
  have hI3 :
      ∫ u in u₂..b, min (2 * (t * c)) (min (2 * c / u) (t * c + q * c / u)) / u =
      (2 * c) * (1 / u₂ - 1 / b) := by
    have hc3 :
        ∫ u in u₂..b, min (2 * (t * c)) (min (2 * c / u) (t * c + q * c / u)) / u =
        ∫ u in u₂..b, (2 * c) * (u ^ 2)⁻¹ := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hu₂_b] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hu₂_pos hu.1
      have hlo : 2 - q ≤ t * u := (div_le_iff₀' ht_pos).mp (hu₂ ▸ hu.1)
      have hle1 : 2 * c / u ≤ t * c + q * c / u := by
        rw [← sub_nonneg]
        have heq : t * c + q * c / u - 2 * c / u = (t * c * u + q * c - 2 * c) / u := by
          field_simp [hu_pos.ne']
        rw [heq]
        exact div_nonneg (by nlinarith) hu_pos.le
      have hle2 : 2 * c / u ≤ 2 * (t * c) := by
        rw [div_le_iff₀ hu_pos]; nlinarith
      rw [min_eq_left hle1, min_eq_right hle2]
      field_simp [hu_pos.ne']
    rw [hc3, intervalIntegral.integral_const_mul, integral_inv_sq_of_pos hu₂_pos hb_pos hu₂_b]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2, hI3]

private lemma emwPsi_active_algebra {a b q t c u₁ u₂ : ℝ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (_ht_pos : 0 < t) (hu₁_pos : 0 < u₁) (hu₂_pos : 0 < u₂)
    (hq_ne : q ≠ 0) (h2q_ne : 2 - q ≠ 0)
    (hu₁ : u₁ = q / t) (hu₂ : u₂ = (2 - q) / t)
    (hprod : u₁ * u₂ = 2 * a * b) :
    2 * (t * c) * Real.log (u₁ / a) +
      (t * c * Real.log (u₂ / u₁) + q * c * (1 / u₁ - 1 / u₂)) +
      2 * c * (1 / u₂ - 1 / b) - Real.log (b / a) * (t * c) - t * c * Real.log 2 =
    (2 * t - 2 / b) * c := by
  have hlog : 2 * Real.log (u₁ / a) + Real.log (u₂ / u₁) - Real.log (b / a) - Real.log 2 = 0 := by
    rw [Real.log_div hu₁_pos.ne' ha_pos.ne', Real.log_div hu₂_pos.ne' hu₁_pos.ne',
      Real.log_div hb_pos.ne' ha_pos.ne']
    have hL := congrArg Real.log hprod
    rw [Real.log_mul hu₁_pos.ne' hu₂_pos.ne', Real.log_mul (by positivity) hb_pos.ne',
      Real.log_mul (by norm_num) ha_pos.ne'] at hL
    linarith
  have hrat : q * c * (1 / u₁ - 1 / u₂) + 2 * c * (1 / u₂ - 1 / b) = (2 * t - 2 / b) * c := by
    rw [hu₁, hu₂]
    field_simp [hq_ne, h2q_ne, _ht_pos.ne', hb_pos.ne']
    ring
  linear_combination (t * c) * hlog + hrat

/-- Active-place score (`[OAI26emw, Lemma 15.10]`): for `b ∈ {√3, bStar}`, `a = 3 / (8 * b)`,
`q ∈ [1/2, 1]`, `c > 0`, `d = q * c`, and `w = (2 / √3) * √(q * (2 - q)) * c`,
`emwPsi a b w c d - w * log 2 = ((4 / √3) * √(q * (2 - q)) - 2 / b) * c`. -/
theorem emwPsi_active {b q c : ℝ}
    (hb : b = Real.sqrt 3 ∨ b = bStar)
    (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 1) (hc : 0 ≤ c) :
    let a := 3 / (8 * b)
    let t := (2 / Real.sqrt 3) * Real.sqrt (q * (2 - q))
    let J := (4 / Real.sqrt 3) * Real.sqrt (q * (2 - q)) - 2 / b
    emwPsi a b (t * c) c (q * c) - (t * c) * Real.log 2 = J * c := by
  intro a t J
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [emwPsi]
  have hb_gt : (3 / 2 : ℝ) < b := by
    rcases hb with rfl | rfl
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · unfold bStar
      have : (1 / 2 : ℝ) < Real.sqrt (5 / 8) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
  have hb_pos : 0 < b := by linarith
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_lt : a < 1 / 2 := by
    dsimp only [a]; rw [div_lt_iff₀ (by positivity)]; linarith
  have htb := weight_mult_bounds hq1 hq2
  have ht_pos : 0 < t := by linarith [htb.1]
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq2q_nn : 0 ≤ q * (2 - q) := by nlinarith
  have ht_sq : t ^ 2 = (4 / 3 : ℝ) * (q * (2 - q)) := by
    dsimp only [t]
    rw [mul_pow, div_pow, hsq3_sq, Real.sq_sqrt hq2q_nn]
    ring
  set u₁ : ℝ := q / t
  set u₂ : ℝ := (2 - q) / t
  have hu₁_pos : 0 < u₁ := div_pos (by linarith) ht_pos
  have hu₂_pos : 0 < u₂ := div_pos (by linarith) ht_pos
  have hu₁_ge : (1 / 2 : ℝ) ≤ u₁ := by
    have hsq : (1 / 4 : ℝ) ≤ u₁ ^ 2 := by
      dsimp only [u₁]; rw [div_pow, ht_sq, le_div_iff₀ (by nlinarith)]; nlinarith
    nlinarith [hu₁_pos]
  have hu₁_le_u₂ : u₁ ≤ u₂ := by
    dsimp only [u₁, u₂]; exact div_le_div_of_nonneg_right (by linarith) ht_pos.le
  have hu₂_le : u₂ ≤ 3 / 2 := by
    have hsq : u₂ ^ 2 ≤ 9 / 4 := by
      dsimp only [u₂]; rw [div_pow, ht_sq, div_le_iff₀ (by nlinarith)]; nlinarith
    nlinarith [hu₂_pos]
  have hprod : u₁ * u₂ = 2 * a * b := by
    have h1 : u₁ * u₂ = 3 / 4 := by
      dsimp only [u₁, u₂]
      have hmul : q / t * ((2 - q) / t) = (q * (2 - q)) / t ^ 2 := by ring
      rw [hmul, ht_sq]
      have hq_ne : q ≠ 0 := by linarith
      have h2q_ne : 2 - q ≠ 0 := by linarith
      field_simp [hq_ne, h2q_ne]
    have h2 : 2 * a * b = 3 / 4 := by
      dsimp only [a]; field_simp [hb_pos.ne']; ring
    linarith
  have hsplit := emwPsi_active_piecewise (b := b) ha_pos ht_pos hc_pos hq1 hq2 rfl rfl
    (by linarith) hu₁_le_u₂ (by linarith)
  have halg := emwPsi_active_algebra (c := c) ha_pos hb_pos ht_pos hu₁_pos hu₂_pos
    (by linarith) (by linarith) rfl rfl hprod
  have h2t : 2 * t - 2 / b = J := by dsimp only [t, J]; ring
  unfold emwPsi
  rw [hsplit, halg, h2t]

end
end EMW
end BrocardFactorial
