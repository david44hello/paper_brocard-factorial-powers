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
# Target 7 — Local Jet Defects, Stability Margin, and Archimedean Ceilings

Proves `target7_local_defect_and_stability_margin` unconditionally from Mathlib:
- Lemma 3.1 Eqs. (3.1), (3.6): local jet-defect cases `Δ_p(r) = 0` for `(p > 3, r ≥ 12)`,
  `(p = 2, r ≥ 30)`, `(p = 3, r ≥ 18)`, and `Δ_p(r) = 1 - r/12` for `(p > 3, 1 ≤ r ≤ 11)`;
- Proposition 6.1 Step 3: wild-prime combined inactive bound `(5/2) log 2 + (3/2) log 3 < 4`;
- Lemma 3.2 Eq. (3.7): numerical stability-margin lower bounds exceeding `RStar / 2` and
  `RThree / 2` for `H ≥ 363`, `D ≥ 1`, `W ≥ H / 2` (used with `EMW/WedgeStability.lean` for
  line concentration);
- Propositions 4.2 and 5.1 (Eqs. 4.5, 5.3): archimedean constant ceilings `< 4`.
-/

namespace BrocardFactorial

private lemma factorization_twelve_two : Nat.factorization 12 2 = 2 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  rw [h12, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_of_ne (by norm_num)]
  norm_num

private lemma factorization_twelve_three : Nat.factorization 12 3 = 1 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  rw [h12, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by norm_num),
    Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_same]

private lemma factorization_twelve_gt_three {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    Nat.factorization 12 p = 0 := by
  have hndvd : ¬ (p ∣ 12) := by
    intro h
    have hle : p ≤ 12 := Nat.le_of_dvd (by norm_num) h
    interval_cases p <;> first | omega | (norm_num at hp)
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

private lemma local_defect_cases :
    (∀ p r : ℕ, Nat.Prime p → 3 < p → 12 ≤ r → localDefect p r = 0) ∧
    (∀ r : ℕ, 30 ≤ r → localDefect 2 r = 0) ∧
    (∀ r : ℕ, 18 ≤ r → localDefect 3 r = 0) ∧
    (∀ p r : ℕ, Nat.Prime p → 3 < p → 1 ≤ r → r ≤ 11 →
      localDefect p r = 1 - (r : ℝ) / 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p r hp hp3 hr
    unfold localDefect g0Val
    have hnot : ¬ (p = 2 ∨ p = 3) := by omega
    simp only [hnot, ↓reduceIte, factorization_twelve_gt_three hp hp3]
    have hr' : (12 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [max_eq_left]
    push_cast
    linarith
  · intro r hr
    unfold localDefect g0Val
    simp only [true_or, ↓reduceIte, factorization_twelve_two]
    have hr' : (30 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [max_eq_left]
    push_cast
    linarith
  · intro r hr
    unfold localDefect g0Val
    simp only [or_true, ↓reduceIte, factorization_twelve_three]
    have hr' : (18 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [max_eq_left]
    push_cast
    linarith
  · intro p r hp hp3 _ hr11
    unfold localDefect g0Val
    have hnot : ¬ (p = 2 ∨ p = 3) := by omega
    simp only [hnot, ↓reduceIte, factorization_twelve_gt_three hp hp3]
    have hr' : (r : ℝ) ≤ 11 := by exact_mod_cast hr11
    rw [max_eq_right]
    · push_cast; ring
    · push_cast; linarith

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

private lemma wild_prime_bound :
    (5 : ℝ) / 2 * Real.log 2 + (3 : ℝ) / 2 * Real.log 3 < 4 := by
  linarith [log_two_lt_bound, log_three_lt_bound]

private lemma stability_margin_bound (H D W : ℝ) (hH : 363 ≤ H) (hD : 1 ≤ D) (hW : H / 2 ≤ W) :
    RStar / 2 < (1 : ℝ) / 2 * W - (2 / Real.sqrt 3) *
      (H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2) ∧
    RThree / 2 < (1 : ℝ) / 2 * W - (2 / Real.sqrt 3) *
      (H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2) := by
  have hsq3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq3_pos : 0 < Real.sqrt 3 := by linarith
  have hs_lt : 2 / Real.sqrt 3 < 116 / 100 := by
    rw [div_lt_iff₀ hsq3_pos]
    linarith
  have hs_pos : 0 < 2 / Real.sqrt 3 := by positivity
  have hD_rpow : D ^ (-(1 : ℝ) / 6) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num)
  have hD_pos : 0 < D ^ (-(1 : ℝ) / 6) := Real.rpow_pos_of_pos (by linarith) _
  have hlogD : Real.log (1 + D ^ (-(1 : ℝ) / 6)) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbracket_pos :
      0 < H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2 := by
    have hlogD_nn : 0 ≤ Real.log (1 + D ^ (-(1 : ℝ) / 6)) := Real.log_nonneg (by linarith)
    linarith
  have hbracket_le :
      H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2 ≤
        H / 12 + 0.6932 := by
    linarith [hlogD, log_two_lt_bound]
  have hrhs_ge :
      (50 : ℝ) < (1 : ℝ) / 2 * W - (2 / Real.sqrt 3) *
        (H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2) := by
    have hprod :
        (2 / Real.sqrt 3) *
          (H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2) <
          (116 / 100) * (H / 12 + 0.6932) := by
      calc (2 / Real.sqrt 3) *
            (H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2)
          ≤ (2 / Real.sqrt 3) * (H / 12 + 0.6932) :=
            mul_le_mul_of_nonneg_left hbracket_le (le_of_lt hs_pos)
        _ < (116 / 100) * (H / 12 + 0.6932) :=
            mul_lt_mul_of_pos_right hs_lt (by linarith)
    linarith
  have hRStar_lt : RStar / 2 < 50 := by
    unfold RStar bStar
    have hsq : Real.sqrt (5 / 8) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsq_nn : 0 ≤ Real.sqrt (5 / 8) := Real.sqrt_nonneg _
    have hinv_nn : 0 ≤ 1 / (1 + Real.sqrt (5 / 8)) := by positivity
    linarith
  have hRThree_lt : RThree / 2 < 50 := by
    unfold RThree
    have : 7 / Real.sqrt 3 < 5 := by
      rw [div_lt_iff₀ hsq3_pos]
      linarith
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma archimedean_ceilings :
    Real.log (1 + (100 : ℝ) ^ (-10 : ℤ)) + 2 * Real.log 12 +
      Real.log (8 * bStar ^ 2 / 3) + 4 * (-0.9752 : ℝ) < 4 ∧
    Real.log (1 + (100 : ℝ) ^ (-10 : ℤ)) + 2 * Real.log 12 +
      Real.log 8 + 4 * (-0.962 : ℝ) < 4 := by
  have htiny : Real.log (1 + (100 : ℝ) ^ (-10 : ℤ)) ≤ (100 : ℝ) ^ (-10 : ℤ) := by
    have hpos : (0 : ℝ) < 1 + (100 : ℝ) ^ (-10 : ℤ) := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have htiny_lt : Real.log (1 + (100 : ℝ) ^ (-10 : ℤ)) < 0.001 :=
    lt_of_le_of_lt htiny (by norm_num)
  have hlog12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    have h12 : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
    rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hlog12_lt : Real.log 12 < 2.4864 := by
    rw [hlog12]
    linarith [log_two_lt_bound, log_three_lt_bound]
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    push_cast
    ring
  have hlog8_lt : Real.log 8 < 2.08 := by
    rw [hlog8]
    linarith [log_two_lt_bound]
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
  have hlog_bStar : Real.log (8 * bStar ^ 2 / 3) < 2.2 := by
    have hlt : Real.log (8 * bStar ^ 2 / 3) < Real.log 9 :=
      Real.log_lt_log hbStar_pos hbStar_lt
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      have : (9 : ℝ) = 3 ^ 2 := by norm_num
      rw [this, Real.log_pow]
      push_cast
      ring
    linarith [log_three_lt_bound]
  exact ⟨by linarith, by linarith⟩

/-- **Target 7 (Sec. 3.1–3.2 Eqs. (3.1), (3.6)–(3.7), Prop. 4.2/5.1/6.1 constants — Unconditional):**
1. Local jet-defect cases (Lemma 3.1): `Δ_p(r) = 0` for `(p > 3, r ≥ 12)`, `(p = 2, r ≥ 30)`,
   `(p = 3, r ≥ 18)`, and `Δ_p(r) = 1 - r/12` for `(p > 3, 1 ≤ r ≤ 11)`;
2. Wild-prime combined inactive bound `(5/2) log 2 + (3/2) log 3 < 4` (Prop. 6.1 Step 3);
3. Numerical stability-margin lower bounds exceeding `RStar / 2` and `RThree / 2` for `H ≥ 363`,
   `D ≥ 1`, `W ≥ H/2` (used with `EMW/WedgeStability.lean` for Lemma 3.2);
4. Archimedean constant ceilings `< 4` for Prop. 4.2 (Eq. 4.5) and Prop. 5.1 (Eq. 5.3). -/
public theorem target7_local_defect_and_stability_margin :
    ((∀ p r : ℕ, Nat.Prime p → 3 < p → 12 ≤ r → localDefect p r = 0) ∧
      (∀ r : ℕ, 30 ≤ r → localDefect 2 r = 0) ∧
      (∀ r : ℕ, 18 ≤ r → localDefect 3 r = 0) ∧
      (∀ p r : ℕ, Nat.Prime p → 3 < p → 1 ≤ r → r ≤ 11 →
        localDefect p r = 1 - (r : ℝ) / 12)) ∧
    ((5 : ℝ) / 2 * Real.log 2 + (3 : ℝ) / 2 * Real.log 3 < 4) ∧
    (∀ (H D W : ℝ), 363 ≤ H → 1 ≤ D → H / 2 ≤ W →
      RStar / 2 < (1 : ℝ) / 2 * W - (2 / Real.sqrt 3) *
        (H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2) ∧
      RThree / 2 < (1 : ℝ) / 2 * W - (2 / Real.sqrt 3) *
        (H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2)) ∧
    (Real.log (1 + (100 : ℝ) ^ (-10 : ℤ)) + 2 * Real.log 12 +
        Real.log (8 * bStar ^ 2 / 3) + 4 * (-0.9752 : ℝ) < 4 ∧
      Real.log (1 + (100 : ℝ) ^ (-10 : ℤ)) + 2 * Real.log 12 +
        Real.log 8 + 4 * (-0.962 : ℝ) < 4) :=
  ⟨local_defect_cases, wild_prime_bound, stability_margin_bound, archimedean_ceilings⟩

end BrocardFactorial
