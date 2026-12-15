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
public import BrocardFactorial.EMWExternal
import BrocardFactorial.CoverFieldTower
import BrocardFactorial.LocalJetAndDefects
import BrocardFactorial.LocalStability
import BrocardFactorial.SpectralConstants
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Target 11 — Derivation of `SpectralCoverBounds` from Generic External `EMWExternalInput`

Proves `target11_derive_spectral_cover_bounds` (all three clauses of `SpectralCoverBounds`:
Eqs. 4.4, 5.3, and combined 6.6 + 6.8) from:
- `EMWExternalInput` (generic corollary of `[OAI26emw]`, pp. 10–17 & 160–166),
- `BrocardFactorial.CoverFieldTower` (`exists_cover_galois_field`),
- `BrocardFactorial.LocalJetAndDefects` (`cover_local_data`, `cover_loss_le`,
  `factorial_local_weights`, `contact_le_log`, `contact_lower`), and
- unconditional targets (`target1`, `target7`).
-/

namespace BrocardFactorial

open Real Finset

/-! ### Elementary Numerical & Monotonicity Helpers -/

private lemma two_pow_524_lt_factorial_100 : 2 ^ 524 < Nat.factorial 100 := by
  have h1 : 2 ^ 159 < ∏ i ∈ Finset.Ico 1 41, i := by decide
  have h2 : 2 ^ 173 < ∏ i ∈ Finset.Ico 41 71, i := by decide
  have h3 : 2 ^ 192 < ∏ i ∈ Finset.Ico 71 101, i := by decide
  have hprod :
      (∏ i ∈ Finset.Ico 1 41, i) * (∏ i ∈ Finset.Ico 41 71, i) *
        (∏ i ∈ Finset.Ico 71 101, i) = Nat.factorial 100 := by
    rw [Finset.prod_Ico_consecutive (fun i => i) (by decide : 1 ≤ 41) (by decide : 41 ≤ 71),
      Finset.prod_Ico_consecutive (fun i => i) (by decide : 1 ≤ 71) (by decide : 71 ≤ 101),
      Finset.prod_Ico_id_eq_factorial]
  have hpow : 2 ^ 524 = 2 ^ 159 * 2 ^ 173 * 2 ^ 192 := by
    rw [← pow_add, ← pow_add]
  rw [hpow, ← hprod]
  exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) h3

private lemma log_factorial_ge_363 {n : ℕ} (hn : 100 ≤ n) :
    (363 : ℝ) ≤ Real.log (Nat.factorial n : ℝ) := by
  have hfac : 2 ^ 524 < Nat.factorial n :=
    lt_of_lt_of_le two_pow_524_lt_factorial_100 (Nat.factorial_le hn)
  have hcast : ((2 : ℝ) ^ 524) < (Nat.factorial n : ℝ) := by exact_mod_cast hfac
  have hlog := Real.log_lt_log (by positivity) hcast
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith [Real.log_two_gt_d9]

private lemma tameLoss_nonneg (X : ℕ) : 0 ≤ tameLoss X := by
  unfold tameLoss
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (le_max_left _ _)
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))

private lemma log_two_lt_bound : Real.log 2 < 0.6932 := by
  linarith [Real.log_two_lt_d9]

private lemma log_three_lt_bound : Real.log 3 < 1.1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (11 : ℝ) / 10) 6
  have hval : (3 : ℝ) < ∑ i ∈ Finset.range 6, ((11 : ℝ) / 10) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have h11 : ((11 : ℝ) / 10) = 1.1 := by norm_num
  rw [h11] at hsum
  linarith

private lemma log_twelve_lt_bound : Real.log 12 < 2.4864 := by
  have h12 : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
  rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  linarith [log_two_lt_bound, log_three_lt_bound]

private lemma archimedean_bStar_lt :
    2 * Real.log 12 + Real.log (8 * bStar ^ 2 / 3) + 4 * (-0.9752 : ℝ) < 3.3 := by
  have hbStar_lt : 8 * bStar ^ 2 / 3 < 9 := by
    unfold bStar
    have hsq : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
    have hsq_lt : Real.sqrt (5 / 8) < 151 / 191 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    nlinarith
  have hbStar_pos : 0 < 8 * bStar ^ 2 / 3 := by
    unfold bStar
    have : 0 ≤ Real.sqrt (5 / 8) := Real.sqrt_nonneg _
    positivity
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    have : (9 : ℝ) = 3 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    push_cast
    ring
  have hlog_bStar : Real.log (8 * bStar ^ 2 / 3) < 2.2 := by
    have hlt := Real.log_lt_log hbStar_pos hbStar_lt
    linarith [log_three_lt_bound]
  linarith [log_twelve_lt_bound]

private lemma archimedean_sqrt3_lt :
    2 * Real.log 12 + Real.log 8 + 4 * (-0.962 : ℝ) < 3.3 := by
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [this, Real.log_pow]
    push_cast
    ring
  linarith [log_twelve_lt_bound, log_two_lt_bound]

private lemma RStar_gt_four : (4 : ℝ) < RStar := by
  unfold RStar bStar
  have hsq : (79 : ℝ) / 100 < Real.sqrt (5 / 8) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hb_gt : (179 : ℝ) / 100 < 1 + Real.sqrt (5 / 8) := by linarith
  have hb_pos : 0 < 1 + Real.sqrt (5 / 8) := by linarith
  have hinv : 1 / (1 + Real.sqrt (5 / 8)) < 100 / 179 := by
    rw [div_lt_div_iff₀ hb_pos (by norm_num)]
    linarith
  linarith

private lemma RThree_gt_four : (4 : ℝ) < RThree := by
  unfold RThree
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hsq_pos]
  have hsq_lt : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma QStar_pos : (0 : ℝ) < QStar := by
  linarith [target1_spectral_constants_and_simple_primes.2.1.2.1]

private lemma QStar_lt_three_tenths : QStar < (3 : ℝ) / 10 := by
  rw [target1_spectral_constants_and_simple_primes.2.1.1]
  have hsq : (7 : ℝ) / 10 < Real.sqrt (5 / 8) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma exp_cubic_lower {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  nlinarith [sq_nonneg x]

private lemma log_one_add_inv_sq_le {M : ℝ} (hM : 4 ≤ M) :
    Real.log (1 + M ^ (-2 : ℤ)) ≤ 1 / 10 := by
  have hM_pos : 0 < M := by linarith
  have hpow : M ^ (-2 : ℤ) = (M ^ 2)⁻¹ := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
  have hsq : (16 : ℝ) ≤ M ^ 2 := by nlinarith
  have hinv_pos : 0 < (M ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hinv_le : (M ^ 2)⁻¹ ≤ 1 / 16 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hsq
  have hlog : Real.log (1 + (M ^ 2)⁻¹) ≤ (M ^ 2)⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (M ^ 2)⁻¹)]
  rw [hpow]
  linarith

private lemma frame_error_div_le {H W R M t : ℝ} (hW0 : 0 ≤ W) (hWH : W ≤ H + 1)
    (hR : 4 < R) (ht1 : t ≤ 116 / 100) (hM : 4 * (H + 1) ≤ M) (hH1 : 0 < H + 1) :
    (4 / M) * (t * W) / R ≤ 29 / 100 := by
  have hM_pos : 0 < M := by linarith
  have hR_pos : 0 < R := by linarith
  have hRM_pos : 0 < R * M := mul_pos hR_pos hM_pos
  have hnum : 4 * (t * W) ≤ (29 / 100) * (R * M) := by
    have h1 : t * W ≤ (116 / 100) * (H + 1) := by nlinarith
    have h2 : 4 * (t * W) ≤ (116 / 100) * (4 * (H + 1)) := by linarith
    have h3 : (116 / 100) * (4 * (H + 1)) ≤ (116 / 100) * M := by nlinarith
    have h4 : (116 / 100) * M ≤ (29 / 100) * (R * M) := by nlinarith
    linarith
  rw [div_mul_eq_mul_div, div_div, mul_comm M R, div_le_iff₀ hRM_pos]
  exact hnum

private lemma t_half_eq_one :
    (2 / Real.sqrt 3) * Real.sqrt ((1 / 2 : ℝ) * (2 - 1 / 2)) = 1 := by
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hval : (1 / 2 : ℝ) * (2 - 1 / 2) = 3 / 4 := by norm_num
  rw [hval, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  field_simp [hsq_pos.ne']

private lemma J_half_eq_J2Star :
    (4 / Real.sqrt 3) * Real.sqrt ((1 / 2 : ℝ) * (2 - 1 / 2)) - 2 / bStar = J2Star := by
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hval : (1 / 2 : ℝ) * (2 - 1 / 2) = 3 / 4 := by norm_num
  unfold J2Star
  rw [hval, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  field_simp [hsq_pos.ne']
  ring

private lemma R_sqrt3_eq_RThree :
    8 * Real.sqrt 3 / 3 - 1 / Real.sqrt 3 = RThree := by
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  unfold RThree
  field_simp [hsq_pos.ne']
  nlinarith

private lemma t_two_thirds_le :
    (2 / Real.sqrt 3) * Real.sqrt ((2 / 3 : ℝ) * (2 - 2 / 3)) ≤ 2 / Real.sqrt 3 ∧
    (2 / Real.sqrt 3) * Real.sqrt ((2 / 3 : ℝ) * (2 - 2 / 3)) ≤ 116 / 100 := by
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq89_le : Real.sqrt ((2 / 3 : ℝ) * (2 - 2 / 3)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    norm_num
  have h1 : (2 / Real.sqrt 3) * Real.sqrt ((2 / 3 : ℝ) * (2 - 2 / 3)) ≤ 2 / Real.sqrt 3 :=
    mul_le_of_le_one_right (by positivity) hsq89_le
  have hsq3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : 2 / Real.sqrt 3 ≤ 116 / 100 := by
    rw [div_le_iff₀ hsq3_pos]
    linarith
  exact ⟨h1, h1.trans h2⟩

private lemma contactSum_nonneg (N : ℕ) : 0 ≤ contactSum N := by
  unfold contactSum
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))

private lemma rpow_neg_div_eq_inv {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 : ℝ) / 12) = (x ^ ((1 : ℝ) / 12))⁻¹ := by
  rw [neg_div, Real.rpow_neg hx.le]

private lemma p_adic_eq_of_sign {D U N : ℕ} {σ : ℤ} {p : ℕ} [Fact p.Prime] {z : ℂ_[p]}
    (hsign : (σ = 1 ∧ N = D + U) ∨ (σ = -1 ∧ N + U = D))
    (hz : (D : ℂ_[p]) * z ^ 12 = -((σ : ℂ_[p]) * (U : ℂ_[p]))) :
    (D : ℂ_[p]) * z ^ 12 = (D : ℂ_[p]) - (N : ℂ_[p]) := by
  rw [hz]
  rcases hsign with ⟨rfl, rfl⟩ | ⟨rfl, hDU⟩
  · push_cast
    ring
  · have hcast : (N : ℂ_[p]) + (U : ℂ_[p]) = (D : ℂ_[p]) := by exact_mod_cast hDU
    push_cast
    linear_combination hcast

private lemma stability_from_target7 {H W M t : ℝ} (hH : 363 ≤ H) (hW : H / 2 ≤ W)
    (hM : 1 ≤ M) (ht : t ≤ 2 / Real.sqrt 3) :
    let hsp := H / 12 + (1 / 2) * Real.log (1 + M ^ (-2 : ℤ))
    RStar / 2 < (1 / 2) * W - t * (hsp + (1 / 2) * Real.log 2) ∧
    RThree / 2 < (1 / 2) * W - t * (hsp + (1 / 2) * Real.log 2) := by
  intro hsp
  have hM2_le : M ^ (-2 : ℤ) ≤ (1 : ℝ) ^ (-(1 : ℝ) / 6) := by
    rw [Real.one_rpow, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hsq : (1 : ℝ) ≤ M ^ 2 := by nlinarith
    exact inv_le_one_of_one_le₀ hsq
  have hM2_pos : 0 < M ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_two]
    positivity
  have hlog_le : Real.log (1 + M ^ (-2 : ℤ)) ≤ Real.log (1 + (1 : ℝ) ^ (-(1 : ℝ) / 6)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsp_le :
      hsp + (1 / 2) * Real.log 2 ≤
        H / 12 + (1 / 2) * Real.log (1 + (1 : ℝ) ^ (-(1 : ℝ) / 6)) + (1 / 2) * Real.log 2 := by
    dsimp only [hsp]
    linarith
  have hsp_nn : 0 ≤ hsp + (1 / 2) * Real.log 2 := by
    dsimp only [hsp]
    have h1 : 0 ≤ Real.log (1 + M ^ (-2 : ℤ)) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hmul :
      t * (hsp + (1 / 2) * Real.log 2) ≤
        (2 / Real.sqrt 3) *
          (H / 12 + (1 / 2) * Real.log (1 + (1 : ℝ) ^ (-(1 : ℝ) / 6)) + (1 / 2) * Real.log 2) := by
    have hpos : 0 ≤ 2 / Real.sqrt 3 := by positivity
    calc
      t * (hsp + (1 / 2) * Real.log 2)
          ≤ (2 / Real.sqrt 3) * (hsp + (1 / 2) * Real.log 2) :=
            mul_le_mul_of_nonneg_right ht hsp_nn
      _ ≤ (2 / Real.sqrt 3) *
            (H / 12 + (1 / 2) * Real.log (1 + (1 : ℝ) ^ (-(1 : ℝ) / 6)) + (1 / 2) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hsp_le hpos
  have h7 := target7_local_defect_and_stability_margin.2.2.1 H 1 W hH le_rfl hW
  exact ⟨by linarith [h7.1], by linarith [h7.2]⟩

private lemma factorial_M_lower {H : ℝ} (hH : 363 ≤ H) :
    4 * (H + 1) ≤ Real.exp (H / 12) := by
  have hcub := exp_cubic_lower (show 0 ≤ H / 12 by linarith)
  have hH2 : (131769 : ℝ) ≤ H ^ 2 := by nlinarith
  have hpoly : 4 * (H + 1) ≤ (H / 12) ^ 3 / 6 := by
    have : (H / 12) ^ 3 / 6 = H * H ^ 2 / 10368 := by ring
    rw [this]
    nlinarith
  exact hpoly.trans hcub

private lemma general_M_lower {HX : ℝ} (hHX : 600 ≤ HX) :
    4 * (HX + 1) ≤ Real.exp (3 / 40 * HX) := by
  have hcub := exp_cubic_lower (show 0 ≤ 3 / 40 * HX by linarith)
  have hHX2 : (360000 : ℝ) ≤ HX ^ 2 := by nlinarith
  have hpoly : 4 * (HX + 1) ≤ (3 / 40 * HX) ^ 3 / 6 := by
    have : (3 / 40 * HX) ^ 3 / 6 = 27 * (HX * HX ^ 2) / 384000 := by ring
    rw [this]
    nlinarith
  exact hpoly.trans hcub

/-! ### Clause 1 — Master Spectral Bound for `n! ± 1` (Eq. 4.4) -/

private lemma spectral_clause_1 (hEMW : EMWExternalInput) :
    ∀ n : ℕ, 100 ≤ n → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      QStar * (Real.log ((Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ)) -
          Real.log (simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + σ)) : ℝ)) ≤
        Real.log (Nat.factorial n : ℝ) / 6 + tameLoss (Nat.factorial n) + 4 := by
  intro n hn σ hσ
  set D := Nat.factorial n
  set N := Int.toNat ((D : ℤ) + σ)
  have hD_gt : 2 ^ 524 < D :=
    lt_of_lt_of_le two_pow_524_lt_factorial_100 (Nat.factorial_le hn)
  have hDU : 1 < D := by
    have : (1 : ℕ) < 2 ^ 524 := one_lt_pow₀ (by decide) (by decide)
    omega
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hsign : (σ = 1 ∧ N = D + 1) ∨ (σ = -1 ∧ N + 1 = D) := by
    rcases hσ with rfl | rfl
    · left; refine ⟨rfl, ?_⟩; dsimp only [N]; omega
    · right; refine ⟨rfl, ?_⟩; dsimp only [N]; omega
  have he : N = D + 1 ∨ N + 1 = D := by
    rcases hsign with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact .inl h; exact .inr h]
  have hN_ne : N ≠ 0 := by omega
  have hloc_w := factorial_local_weights hn he
  have hW_eq : contactSum N = Real.log (N : ℝ) - Real.log (simplePrimeProd N : ℝ) :=
    hloc_w.2.2.1
  rw [← hW_eq]
  set H := Real.log (D : ℝ)
  set W := contactSum N
  have hH : (363 : ℝ) ≤ H := log_factorial_ge_363 hn
  by_cases hW : H / 2 ≤ W
  · obtain ⟨E, _, _, _, _, ζ, z, k, hζ, hk2, hk24, hfin, hz0, _, hC, hCp⟩ :=
      exists_cover_galois_field D 1 (by decide) hDU σ hσ
    set M := (D : ℝ) ^ ((1 : ℝ) / 12)
    have hM_eq : M = Real.exp (H / 12) := by
      dsimp only [M, H]
      rw [Real.rpow_def_of_pos hD_pos]
      congr 1
      ring
    have hM_big : 4 * (H + 1) ≤ M := hM_eq ▸ factorial_M_lower hH
    have hM4 : (4 : ℝ) ≤ M := by linarith
    have hC' : ∀ ι : E →+* ℂ, ‖ι z‖ = M⁻¹ := by
      intro ι
      have := hC ι
      rw [Nat.cast_one, div_one, rpow_neg_div_eq_inv hD_pos] at this
      exact this
    have hCp' : ∀ (p : ℕ) [Fact p.Prime] (ι : E →+* ℂ_[p]),
        ι z ∈ {w : ℂ_[p] | (D : ℂ_[p]) * w ^ 12 = (D : ℂ_[p]) - (N : ℂ_[p])} := by
      intro p _ ι
      exact p_adic_eq_of_sign hsign (hCp p ι)
    have hlocal := cover_local_data (D := D) (U := 1) (N := N) (by decide) hDU
      (Nat.coprime_one_right D) he (Or.inl rfl)
    rw [hloc_w.2.2.2] at hlocal
    have hstab := (stability_from_target7 (H := H) (W := W) (M := M) (t := 1)
      hH hW (by linarith) (by
        have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith)).1
    have hemw := hEMW E ζ z k M _ (1 / 2) W (tameLoss D) (H / 12) bStar (-0.9752)
      hζ hk2 hfin hz0 hM4 hC' hCp' hlocal (by norm_num) (by norm_num) (Or.inr ⟨rfl, rfl⟩)
      (by simpa only [t_half_eq_one, RStar] using hstab)
    simp only [t_half_eq_one, J_half_eq_J2Star, one_mul] at hemw
    change J2Star * W - RStar * tameLoss D ≤
      RStar * (2 * (H / 12 + 1 / 2 * Real.log (1 + M ^ (-2 : ℤ))) +
        Real.log ((k : ℝ) / 2) + Real.log (8 * bStar ^ 2 / 3) +
        Real.log 12 + 4 * (-0.9752 : ℝ)) + 4 / M * W at hemw
    have hR4 : (4 : ℝ) < RStar := RStar_gt_four
    have hRpos : 0 < RStar := by linarith
    have hdiv :
        QStar * W - tameLoss D ≤
          H / 6 + Real.log (1 + M ^ (-2 : ℤ)) + Real.log ((k : ℝ) / 2) +
          Real.log (8 * bStar ^ 2 / 3) + Real.log 12 + 4 * (-0.9752 : ℝ) +
          (4 / M) * (1 * W) / RStar := by
      have h1 := (div_le_div_iff_of_pos_right hRpos).mpr hemw
      unfold QStar
      have hLHS : (J2Star * W - RStar * tameLoss D) / RStar = J2Star / RStar * W - tameLoss D := by
        field_simp [hRpos.ne']
      have hRHS :
          (RStar * (2 * (H / 12 + 1 / 2 * Real.log (1 + M ^ (-2 : ℤ))) +
            Real.log ((k : ℝ) / 2) + Real.log (8 * bStar ^ 2 / 3) +
            Real.log 12 + 4 * (-0.9752 : ℝ)) + 4 / M * W) / RStar =
          H / 6 + Real.log (1 + M ^ (-2 : ℤ)) + Real.log ((k : ℝ) / 2) +
            Real.log (8 * bStar ^ 2 / 3) + Real.log 12 + 4 * (-0.9752 : ℝ) +
            (4 / M) * (1 * W) / RStar := by
        field_simp [hRpos.ne']
        ring
      rw [hLHS, hRHS] at h1
      exact h1
    have hk_log : Real.log ((k : ℝ) / 2) ≤ Real.log 12 := by
      apply Real.log_le_log
      · have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      · have : (k : ℝ) ≤ 24 := by exact_mod_cast hk24
        linarith
    have hN_le : (N : ℝ) ≤ 2 * (D : ℝ) := by
      have : N ≤ 2 * D := by omega
      exact_mod_cast this
    have hW_le : W ≤ H + 1 := by
      have h1 : W ≤ Real.log (N : ℝ) := contact_le_log hN_ne
      have h2 : Real.log (N : ℝ) ≤ Real.log (2 * (D : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hN_ne)) hN_le
      rw [Real.log_mul (by norm_num) hD_pos.ne'] at h2
      linarith [log_two_lt_bound]
    have herr := frame_error_div_le (t := 1) (contactSum_nonneg N) hW_le hR4
      (by norm_num) hM_big (by linarith)
    have hlogM := log_one_add_inv_sq_le hM4
    linarith [archimedean_bStar_lt]
  · have hWlt : W < H / 2 := not_le.mp hW
    have hQpos := QStar_pos
    have hQlt := QStar_lt_three_tenths
    have hTnn := tameLoss_nonneg D
    have hWnn := contactSum_nonneg N
    nlinarith

/-! ### Clause 2 — 3-Full Spectral Bound for `n! ± 1` (Eq. 5.3) -/

private lemma spectral_clause_2 (hEMW : EMWExternalInput) :
    ∀ n : ℕ, 100 ≤ n → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      IsThreeFull (Int.toNat ((Nat.factorial n : ℤ) + σ)) →
      QThree * Real.log ((Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ)) ≤
        tameLoss (Nat.factorial n) + Real.log (Nat.factorial n : ℝ) / 6 + 4 := by
  intro n hn σ hσ h3full
  set D := Nat.factorial n
  set N := Int.toNat ((D : ℤ) + σ)
  have hD_gt : 2 ^ 524 < D :=
    lt_of_lt_of_le two_pow_524_lt_factorial_100 (Nat.factorial_le hn)
  have hDU : 1 < D := by
    have : (1 : ℕ) < 2 ^ 524 := one_lt_pow₀ (by decide) (by decide)
    omega
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hsign : (σ = 1 ∧ N = D + 1) ∨ (σ = -1 ∧ N + 1 = D) := by
    rcases hσ with rfl | rfl
    · left; refine ⟨rfl, ?_⟩; dsimp only [N]; omega
    · right; refine ⟨rfl, ?_⟩; dsimp only [N]; omega
  have he : N = D + 1 ∨ N + 1 = D := by
    rcases hsign with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact .inl h; exact .inr h]
  have hN_ne : N ≠ 0 := by omega
  have hpow : IsPowerful N :=
    ⟨h3full.1, fun p hp hd => le_trans (by decide : 2 ≤ 3) (h3full.2 p hp hd)⟩
  have hP1 : simplePrimeProd N = 1 :=
    ((target1_spectral_constants_and_simple_primes.1 N).1.mp hpow).2
  have hloc_w := factorial_local_weights hn he
  have hW_eq : contactSum N = Real.log (N : ℝ) := by
    rw [hloc_w.2.2.1, powerfulLogWeight, hP1, Nat.cast_one, Real.log_one, sub_zero]
  set H := Real.log (D : ℝ)
  set W := contactSum N
  have hH : (363 : ℝ) ≤ H := log_factorial_ge_363 hn
  have hN_ge : (D : ℝ) / 2 ≤ (N : ℝ) := by
    have : D ≤ 2 * N := by omega
    have hcast : (D : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast this
    linarith
  have hW : H / 2 ≤ W := by
    rw [show W = Real.log (N : ℝ) from hW_eq]
    have h1 : Real.log ((D : ℝ) / 2) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith) hN_ge
    rw [Real.log_div hD_pos.ne' (by norm_num)] at h1
    linarith [log_two_lt_bound]
  obtain ⟨E, _, _, _, _, ζ, z, k, hζ, hk2, hk24, hfin, hz0, _, hC, hCp⟩ :=
    exists_cover_galois_field D 1 (by decide) hDU σ hσ
  set M := (D : ℝ) ^ ((1 : ℝ) / 12)
  have hM_eq : M = Real.exp (H / 12) := by
    dsimp only [M, H]
    rw [Real.rpow_def_of_pos hD_pos]
    congr 1
    ring
  have hM_big : 4 * (H + 1) ≤ M := hM_eq ▸ factorial_M_lower hH
  have hM4 : (4 : ℝ) ≤ M := by linarith
  have hC' : ∀ ι : E →+* ℂ, ‖ι z‖ = M⁻¹ := by
    intro ι
    have := hC ι
    rw [Nat.cast_one, div_one, rpow_neg_div_eq_inv hD_pos] at this
    exact this
  have hCp' : ∀ (p : ℕ) [Fact p.Prime] (ι : E →+* ℂ_[p]),
      ι z ∈ {w : ℂ_[p] | (D : ℂ_[p]) * w ^ 12 = (D : ℂ_[p]) - (N : ℂ_[p])} := by
    intro p _ ι
    exact p_adic_eq_of_sign hsign (hCp p ι)
  have hlocal := cover_local_data (D := D) (U := 1) (N := N) (by decide) hDU
    (Nat.coprime_one_right D) he (Or.inr ⟨rfl, h3full, hloc_w.1, hloc_w.2.1⟩)
  rw [hloc_w.2.2.2] at hlocal
  set t3 := (2 / Real.sqrt 3) * Real.sqrt ((2 / 3 : ℝ) * (2 - 2 / 3))
  have ht3_le := t_two_thirds_le
  have hstab := (stability_from_target7 (H := H) (W := W) (M := M) (t := t3)
    hH hW (by linarith) ht3_le.1).2
  have h8 : 8 * (Real.sqrt 3) ^ 2 / 3 = (8 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hJ3 : (4 / Real.sqrt 3) * Real.sqrt ((2 / 3 : ℝ) * (2 - 2 / 3)) - 2 / Real.sqrt 3 =
      J3Three := by
    unfold J3Three
    norm_num
  have hemw := hEMW E ζ z k M _ (2 / 3) W (tameLoss D) (H / 12) (Real.sqrt 3) (-0.962)
    hζ hk2 hfin hz0 hM4 hC' hCp' hlocal (by norm_num) (by norm_num) (Or.inl ⟨rfl, rfl⟩)
    (by simpa only [R_sqrt3_eq_RThree] using hstab)
  rw [R_sqrt3_eq_RThree, h8, hJ3] at hemw
  have hR4 : (4 : ℝ) < RThree := RThree_gt_four
  have hRpos : 0 < RThree := by linarith
  have hdiv :
      QThree * W - tameLoss D ≤
        H / 6 + Real.log (1 + M ^ (-2 : ℤ)) + Real.log ((k : ℝ) / 2) +
        Real.log 8 + Real.log 12 + 4 * (-0.962 : ℝ) +
        (4 / M) * (t3 * W) / RThree := by
    have h1 := (div_le_div_iff_of_pos_right hRpos).mpr hemw
    unfold QThree
    have hLHS : (J3Three * W - RThree * tameLoss D) / RThree =
        J3Three / RThree * W - tameLoss D := by
      field_simp [hRpos.ne']
    have hRHS :
        (RThree * (2 * (H / 12 + 1 / 2 * Real.log (1 + M ^ (-2 : ℤ))) +
          Real.log ((k : ℝ) / 2) + Real.log 8 + Real.log 12 + 4 * (-0.962 : ℝ)) +
          4 / M * (t3 * W)) / RThree =
        H / 6 + Real.log (1 + M ^ (-2 : ℤ)) + Real.log ((k : ℝ) / 2) +
          Real.log 8 + Real.log 12 + 4 * (-0.962 : ℝ) +
          (4 / M) * (t3 * W) / RThree := by
      field_simp [hRpos.ne']
      ring
    rw [hLHS, hRHS] at h1
    exact h1
  have hk_log : Real.log ((k : ℝ) / 2) ≤ Real.log 12 := by
    apply Real.log_le_log
    · have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    · have : (k : ℝ) ≤ 24 := by exact_mod_cast hk24
      linarith
  have hN_le : (N : ℝ) ≤ 2 * (D : ℝ) := by
    have : N ≤ 2 * D := by omega
    exact_mod_cast this
  have hW_le : W ≤ H + 1 := by
    have h1 : W ≤ Real.log (N : ℝ) := contact_le_log hN_ne
    have h2 : Real.log (N : ℝ) ≤ Real.log (2 * (D : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hN_ne)) hN_le
    rw [Real.log_mul (by norm_num) hD_pos.ne'] at h2
    linarith [log_two_lt_bound]
  have herr := frame_error_div_le (t := t3) (contactSum_nonneg N) hW_le hR4
    ht3_le.2 hM_big (by linarith)
  have hlogM := log_one_add_inv_sq_le hM4
  rw [← hW_eq]
  linarith [archimedean_sqrt3_lt]

/-! ### Clause 3 — Universal Shift Spectral Bound (Combined Eqs. 6.6 + 6.8) -/

private lemma spectral_clause_3 (hEMW : EMWExternalInput) :
    ∀ (X : ℕ) (A : ℤ), 2 ≤ X → 600 ≤ Real.log (X : ℝ) → A ≠ 0 → 0 < (X : ℤ) + A →
      Real.log (|A| : ℝ) ≤ Real.log (X : ℝ) / 10 →
      let g := Nat.gcd X A.natAbs
      let U := A.natAbs / g
      QStar * (Real.log (X : ℝ) - 2 * Real.log (g : ℝ) - 1 -
          Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ) - 4 * Real.log 6) ≤
        (Real.log (X : ℝ) - Real.log (g : ℝ)) / 6 + tameLoss X +
          Real.log (g : ℝ) / 12 + Real.log (U : ℝ) + 10 := by
  intro X A hX2 hHX hAne hXApos hAlog
  dsimp only
  set g := Nat.gcd X A.natAbs
  set D := X / g
  set U := A.natAbs / g
  set M_tot := Int.toNat ((X : ℤ) + A)
  have hXpos : 0 < X := by omega
  have hAabs_pos : 0 < A.natAbs := Int.natAbs_pos.mpr hAne
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left A.natAbs hXpos
  have hgdX : g ∣ X := Nat.gcd_dvd_left X A.natAbs
  have hgdA : g ∣ A.natAbs := Nat.gcd_dvd_right X A.natAbs
  have hgD : g * D = X := Nat.mul_div_cancel' hgdX
  have hgU : g * U = A.natAbs := Nat.mul_div_cancel' hgdA
  have hcop : D.Coprime U := Nat.coprime_div_gcd_div_gcd hg_pos
  have hUpos : 0 < U := Nat.div_pos (Nat.le_of_dvd hAabs_pos hgdA) hg_pos
  have hAabs_real : |(A : ℝ)| = (A.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hAlog' : Real.log (A.natAbs : ℝ) ≤ Real.log (X : ℝ) / 10 := by
    rwa [← hAabs_real]
  have hX_real_pos : (0 : ℝ) < X := by exact_mod_cast hXpos
  have hA_real_pos : (0 : ℝ) < A.natAbs := by exact_mod_cast hAabs_pos
  have hg_real_pos : (0 : ℝ) < g := by exact_mod_cast hg_pos
  have hU_real_pos : (0 : ℝ) < U := by exact_mod_cast hUpos
  -- D / U = X / |A| ≥ exp(9/10 * log X) ≥ exp(540) > 2
  have hratio_ge : Real.exp (9 / 10 * Real.log (X : ℝ)) ≤ (X : ℝ) / (A.natAbs : ℝ) := by
    rw [← Real.le_log_iff_exp_le (div_pos hX_real_pos hA_real_pos),
      Real.log_div hX_real_pos.ne' hA_real_pos.ne']
    linarith
  have h2U_lt_D : 2 * U < D := by
    have h540 : (2 : ℝ) < Real.exp (9 / 10 * Real.log (X : ℝ)) := by
      have h1 : (2 : ℝ) < 1 + 9 / 10 * Real.log (X : ℝ) := by linarith
      linarith [Real.add_one_le_exp (9 / 10 * Real.log (X : ℝ))]
    have hXA : (2 : ℝ) * (A.natAbs : ℝ) < (X : ℝ) := by
      have : (2 : ℝ) < (X : ℝ) / (A.natAbs : ℝ) := lt_of_lt_of_le h540 hratio_ge
      rwa [lt_div_iff₀ hA_real_pos] at this
    have hnat : 2 * A.natAbs < X := by exact_mod_cast hXA
    have : g * (2 * U) < g * D := by
      rw [hgD, show g * (2 * U) = 2 * (g * U) by ring, hgU]
      exact hnat
    exact Nat.lt_of_mul_lt_mul_left this
  have hDU : U < D := by omega
  have hDpos : 0 < D := by omega
  have hD_real_pos : (0 : ℝ) < D := by exact_mod_cast hDpos
  set σ : ℤ := if 0 < A then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp only [σ]
    split_ifs <;> [exact .inl rfl; exact .inr rfl]
  set N := if 0 < A then D + U else D - U
  have hsign : (σ = 1 ∧ N = D + U) ∨ (σ = -1 ∧ N + U = D) := by
    dsimp only [σ, N]
    split_ifs
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, by omega⟩
  have he : N = D + U ∨ N + U = D := by
    rcases hsign with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact .inl h; exact .inr h]
  have hNpos : 0 < N := by omega
  have hgN : g * N = M_tot := by
    have hcast : ((g * N : ℕ) : ℤ) = (X : ℤ) + A := by
      dsimp only [N]
      split_ifs with hApos
      · calc ((g * (D + U) : ℕ) : ℤ)
            = ((g * D + g * U : ℕ) : ℤ) := by ring_nf
          _ = ((X + A.natAbs : ℕ) : ℤ) := by rw [hgD, hgU]
          _ = (X : ℤ) + A := by
              rw [Nat.cast_add, Int.natCast_natAbs, abs_of_pos hApos]
      · have hAneg : A < 0 := lt_of_le_of_ne (not_lt.mp hApos) hAne
        have hAeq : (A.natAbs : ℤ) = -A := Int.ofNat_natAbs_of_nonpos (le_of_lt hAneg)
        have hUD : U ≤ D := le_of_lt hDU
        calc ((g * (D - U) : ℕ) : ℤ)
            = (g : ℤ) * ((D : ℤ) - (U : ℤ)) := by
              rw [Nat.cast_mul, Nat.cast_sub hUD]
          _ = ((g * D : ℕ) : ℤ) - ((g * U : ℕ) : ℤ) := by push_cast; ring
          _ = (X : ℤ) - (A.natAbs : ℤ) := by rw [hgD, hgU]
          _ = (X : ℤ) + A := by rw [hAeq]; ring
    dsimp only [M_tot]
    omega
  have hlogD : Real.log (D : ℝ) = Real.log (X : ℝ) - Real.log (g : ℝ) := by
    have hXcast : (X : ℝ) = (g : ℝ) * (D : ℝ) := by exact_mod_cast hgD.symm
    rw [hXcast, Real.log_mul hg_real_pos.ne' hD_real_pos.ne']
    ring
  have hlog_g_le : Real.log (g : ℝ) ≤ Real.log (X : ℝ) / 10 := by
    have hg_le_A : (g : ℝ) ≤ (A.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd hAabs_pos hgdA
    exact (Real.log_le_log hg_real_pos hg_le_A).trans hAlog'
  have hHD_ge : (363 : ℝ) ≤ Real.log (D : ℝ) := by linarith
  -- Lower bound on W = contactSum N via contact_lower (Eq. 6.6)
  have hN_ge_halfD : (D : ℝ) / 2 ≤ (N : ℝ) := by
    have : D ≤ 2 * N := by omega
    have hcast : (D : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast this
    linarith
  have hlogN_ge : Real.log (X : ℝ) - Real.log (g : ℝ) - 1 ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (by linarith) hN_ge_halfD
    rw [Real.log_div hD_real_pos.ne' (by norm_num)] at h1
    linarith [log_two_lt_bound]
  have hW_lower :
      Real.log (X : ℝ) - 2 * Real.log (g : ℝ) - 1 - Real.log (simplePrimeProd M_tot : ℝ) -
        4 * Real.log 6 ≤ contactSum N := by
    have hcl := contact_lower hg_pos.ne' hNpos.ne'
    rw [hgN] at hcl
    linarith
  have hQpos := QStar_pos
  suffices hmain :
      QStar * contactSum N ≤
        (Real.log (X : ℝ) - Real.log (g : ℝ)) / 6 + tameLoss X +
          Real.log (g : ℝ) / 12 + Real.log (U : ℝ) + 10 by
    exact (mul_le_mul_of_nonneg_left hW_lower hQpos.le).trans hmain
  set HX := Real.log (X : ℝ)
  set HD := Real.log (D : ℝ)
  set W := contactSum N
  have hlogg_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast hg_pos)
  have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hUpos)
  have hTnn := tameLoss_nonneg X
  by_cases hW : HX / 2 ≤ W
  · have hWD : HD / 2 ≤ W := by linarith
    obtain ⟨E, _, _, _, _, ζ, z, k, hζ, hk2, hk24, hfin, hz0, _, hC, hCp⟩ :=
      exists_cover_galois_field D U hUpos hDU σ hσ
    have hDU_pos : (0 : ℝ) < (D : ℝ) / (U : ℝ) := div_pos hD_real_pos hU_real_pos
    set M := ((D : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 12)
    have hDU_eq_XA : (D : ℝ) / (U : ℝ) = (X : ℝ) / (A.natAbs : ℝ) := by
      have hXcast : (X : ℝ) = (g : ℝ) * (D : ℝ) := by exact_mod_cast hgD.symm
      have hAcast : (A.natAbs : ℝ) = (g : ℝ) * (U : ℝ) := by exact_mod_cast hgU.symm
      rw [hXcast, hAcast]
      field_simp [hg_real_pos.ne', hU_real_pos.ne']
    have hM_ge_exp : Real.exp (3 / 40 * HX) ≤ M := by
      dsimp only [M]
      rw [hDU_eq_XA, Real.rpow_def_of_pos (div_pos hX_real_pos hA_real_pos)]
      apply Real.exp_le_exp.mpr
      have hlog_ge : 9 / 10 * HX ≤ Real.log ((X : ℝ) / (A.natAbs : ℝ)) := by
        rw [Real.le_log_iff_exp_le (div_pos hX_real_pos hA_real_pos)]
        exact hratio_ge
      linarith
    have hM_big : 4 * (HX + 1) ≤ M := (general_M_lower hHX).trans hM_ge_exp
    have hM4 : (4 : ℝ) ≤ M := by linarith
    have hC' : ∀ ι : E →+* ℂ, ‖ι z‖ = M⁻¹ := by
      intro ι
      rw [hC ι, rpow_neg_div_eq_inv hDU_pos]
    have hCp' : ∀ (p : ℕ) [Fact p.Prime] (ι : E →+* ℂ_[p]),
        ι z ∈ {w : ℂ_[p] | (D : ℂ_[p]) * w ^ 12 = (D : ℂ_[p]) - (N : ℂ_[p])} := by
      intro p _ ι
      exact p_adic_eq_of_sign hsign (hCp p ι)
    have hlocal := cover_local_data (D := D) (U := U) (N := N) hUpos hDU hcop he (Or.inl rfl)
    have hstab := (stability_from_target7 (H := HD) (W := W) (M := M) (t := 1)
      hHD_ge hWD (by linarith) (by
        have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith)).1
    have hemw := hEMW E ζ z k M _ (1 / 2) W (coverLoss D U N) (HD / 12) bStar (-0.9752)
      hζ hk2 hfin hz0 hM4 hC' hCp' hlocal (by norm_num) (by norm_num) (Or.inr ⟨rfl, rfl⟩)
      (by simpa only [t_half_eq_one, RStar] using hstab)
    simp only [t_half_eq_one, J_half_eq_J2Star, one_mul] at hemw
    change J2Star * W - RStar * coverLoss D U N ≤
      RStar * (2 * (HD / 12 + 1 / 2 * Real.log (1 + M ^ (-2 : ℤ))) +
        Real.log ((k : ℝ) / 2) + Real.log (8 * bStar ^ 2 / 3) +
        Real.log 12 + 4 * (-0.9752 : ℝ)) + 4 / M * W at hemw
    have hR4 : (4 : ℝ) < RStar := RStar_gt_four
    have hRpos : 0 < RStar := by linarith
    have hdiv :
        QStar * W - coverLoss D U N ≤
          HD / 6 + Real.log (1 + M ^ (-2 : ℤ)) + Real.log ((k : ℝ) / 2) +
          Real.log (8 * bStar ^ 2 / 3) + Real.log 12 + 4 * (-0.9752 : ℝ) +
          (4 / M) * (1 * W) / RStar := by
      have h1 := (div_le_div_iff_of_pos_right hRpos).mpr hemw
      unfold QStar
      have hLHS : (J2Star * W - RStar * coverLoss D U N) / RStar =
          J2Star / RStar * W - coverLoss D U N := by
        field_simp [hRpos.ne']
      have hRHS :
          (RStar * (2 * (HD / 12 + 1 / 2 * Real.log (1 + M ^ (-2 : ℤ))) +
            Real.log ((k : ℝ) / 2) + Real.log (8 * bStar ^ 2 / 3) +
            Real.log 12 + 4 * (-0.9752 : ℝ)) + 4 / M * W) / RStar =
          HD / 6 + Real.log (1 + M ^ (-2 : ℤ)) + Real.log ((k : ℝ) / 2) +
            Real.log (8 * bStar ^ 2 / 3) + Real.log 12 + 4 * (-0.9752 : ℝ) +
            (4 / M) * (1 * W) / RStar := by
        field_simp [hRpos.ne']
        ring
      rw [hLHS, hRHS] at h1
      exact h1
    have hloss := cover_loss_le (N := N) hXpos hg_pos hgdX hUpos hcop
    have hk_log : Real.log ((k : ℝ) / 2) ≤ Real.log 12 := by
      apply Real.log_le_log
      · have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      · have : (k : ℝ) ≤ 24 := by exact_mod_cast hk24
        linarith
    have hN_le : (N : ℝ) ≤ 2 * (D : ℝ) := by
      have : N ≤ 2 * D := by omega
      exact_mod_cast this
    have hW_le : W ≤ HX + 1 := by
      have h1 : W ≤ Real.log (N : ℝ) := contact_le_log hNpos.ne'
      have h2 : Real.log (N : ℝ) ≤ Real.log (2 * (D : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hNpos) hN_le
      rw [Real.log_mul (by norm_num) hD_real_pos.ne'] at h2
      linarith [log_two_lt_bound]
    have herr := frame_error_div_le (t := 1) (contactSum_nonneg N) hW_le hR4
      (by norm_num) hM_big (by linarith)
    have hlogM := log_one_add_inv_sq_le hM4
    linarith [archimedean_bStar_lt]
  · have hWlt : W < HX / 2 := not_le.mp hW
    have hQlt := QStar_lt_three_tenths
    have hWnn := contactSum_nonneg N
    nlinarith

/-! ### Target 11 — Derivation of `SpectralCoverBounds` from Generic External `EMWExternalInput` -/

/-- **Target 11 (Sections 2–6, Props. 4.2, 5.1, 6.1 spectral step — Reduction from `[OAI26emw]`):**
Derives all three clauses of `SpectralCoverBounds (fun M => Real.log (simplePrimeProd M : ℝ)) tameLoss`
(Eqs. 4.4, 5.3, and combined 6.6 + 6.8) from the generic external `[OAI26emw]` spectral corollary
`EMWExternalInput` via `CoverFieldTower` (`exists_cover_galois_field`), `LocalJetAndDefects`
(`cover_local_data`, `cover_loss_le`, `factorial_local_weights`, `contact_le_log`, `contact_lower`),
and unconditional targets (`target1`, `target7`). -/
public theorem target11_derive_spectral_cover_bounds
    (hEMW : EMWExternalInput) :
    SpectralCoverBounds (fun M => Real.log (simplePrimeProd M : ℝ)) tameLoss :=
  ⟨spectral_clause_1 hEMW, spectral_clause_2 hEMW, spectral_clause_3 hEMW⟩

end BrocardFactorial
