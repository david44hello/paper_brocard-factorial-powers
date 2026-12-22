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
import BrocardFactorial.SpectralConstants
import Mathlib.Tactic

/-!
# Target 8 — Universal Gap Algebraic Closure and Erdős #936 `a^n ± 1`

Proves `target8_universal_gap_reduction_and_erdos_936` (standalone implications in Lean 4 + Mathlib):
- Proposition 6.1 Step 3 (unconditional): inactive prime-loss decomposition for `p > 3` dividing
  `DU = (X/g) U`;
- Proposition 6.1 algebraic closure (implication): given the combined Step-4 bound (6.6)+(6.8)
  in the `log |A| ≤ log X / 10` regime, derives the universal gap inequality Eq. (6.1)/(1.8)
  (including the `log |A| > H_X / 10` branch);
- Corollary 6.2 / Theorem 1.4(3) (implication): given Eq. (6.1) at `(X, A) = (a^n, σ)`, derives
  `0 < (49/240) n log a - 191/2 ≤ log P(a^n ± 1)` and `¬ IsPowerful (a^n ± 1)` for every `a ≥ 2`,
  `n ≥ 1000`.
-/

namespace BrocardFactorial

open scoped BigOperators

private lemma tameLoss_nonneg (X : ℕ) : 0 ≤ tameLoss X := by
  unfold tameLoss
  refine Finset.sum_nonneg ?_
  intro p hp
  have hp_ge2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  exact mul_nonneg (le_max_left _ _) hlog

private lemma tameLoss_pow_eq_zero (a n : ℕ) (ha : 2 ≤ a) (hn : 12 ≤ n) :
    tameLoss (a ^ n) = 0 := by
  unfold tameLoss
  refine Finset.sum_eq_zero ?_
  intro p hp
  have hpa : p ∈ a.primeFactors := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, hprime.dvd_of_dvd_pow hdvd, by omega⟩
  have hva : 1 ≤ a.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpa)
  have hvan : 12 ≤ (a ^ n).factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  have hvan' : (12 : ℝ) ≤ ((a ^ n).factorization p : ℝ) := by exact_mod_cast hvan
  have hmax : max (0 : ℝ) (1 - ((a ^ n).factorization p : ℝ) / 12) = 0 :=
    max_eq_left (by linarith)
  rw [hmax, zero_mul]

private lemma inactive_prime_loss_bound (p X g U : ℕ) (hp : Nat.Prime p) (_hp3 : 3 < p)
    (hX : 1 ≤ X) (hg : 1 ≤ g) (hgX : g ∣ X) (hU : 1 ≤ U)
    (hcop : Nat.Coprime (X / g) U) (hpDU : p ∣ (X / g) * U) :
    let r := Int.natAbs (((X / g).factorization p : ℤ) - (U.factorization p : ℤ))
    max (0 : ℝ) (1 - (r : ℝ) / 12) ≤
      (if p ∣ X then max (0 : ℝ) (1 - (X.factorization p : ℝ) / 12) else 0) +
      (g.factorization p : ℝ) / 12 + (U.factorization p : ℝ) := by
  dsimp only
  rcases hp.dvd_mul.mp hpDU with hpD | hpU
  · have hD_dvd_X : X / g ∣ X := Nat.div_dvd_of_dvd hgX
    have hpX : p ∣ X := dvd_trans hpD hD_dvd_X
    simp only [hpX, ↓reduceIte]
    have hp_not_U : ¬ (p ∣ U) := fun hU' => by
      have hdvd_gcd : p ∣ Nat.gcd (X / g) U := Nat.dvd_gcd hpD hU'
      rw [hcop.gcd_eq_one] at hdvd_gcd
      have := Nat.le_of_dvd zero_lt_one hdvd_gcd
      have := hp.two_le
      omega
    have hvU : U.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_not_U
    have hD_pos : 0 < X / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgX) (by omega)
    have hXg : g * (X / g) = X := Nat.mul_div_cancel' hgX
    have hvX : X.factorization p = g.factorization p + (X / g).factorization p := by
      conv_lhs => rw [← hXg]
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have hr : Int.natAbs (((X / g).factorization p : ℤ) - (U.factorization p : ℤ)) =
        (X / g).factorization p := by
      rw [hvU]
      simp
    rw [hr, hvU]
    have hvX' : (X.factorization p : ℝ) = (g.factorization p : ℝ) + ((X / g).factorization p : ℝ) := by
      exact_mod_cast hvX
    have hg_nn : (0 : ℝ) ≤ (g.factorization p : ℝ) / 12 := by positivity
    have hmax_nn : (0 : ℝ) ≤ max (0 : ℝ) (1 - (X.factorization p : ℝ) / 12) := le_max_left _ _
    have hmax_ge : 1 - (X.factorization p : ℝ) / 12 ≤ max (0 : ℝ) (1 - (X.factorization p : ℝ) / 12) :=
      le_max_right _ _
    rw [Nat.cast_zero, add_zero]
    exact max_le (by linarith) (by linarith)
  · have hmem : p ∈ U.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpU, by omega⟩
    have hvU : 1 ≤ U.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    have hvU' : (1 : ℝ) ≤ (U.factorization p : ℝ) := by exact_mod_cast hvU
    have hif_nn : (0 : ℝ) ≤ (if p ∣ X then max (0 : ℝ) (1 - (X.factorization p : ℝ) / 12) else 0) := by
      split_ifs
      · exact le_max_left _ _
      · exact le_refl _
    have hg_nn : (0 : ℝ) ≤ (g.factorization p : ℝ) / 12 := by positivity
    have hr_nn : (0 : ℝ) ≤
        (Int.natAbs (((X / g).factorization p : ℤ) - (U.factorization p : ℤ)) : ℝ) / 12 := by
      positivity
    exact max_le (by linarith) (by linarith)

private lemma universal_gap_algebraic_closure (X : ℕ) (A : ℤ) (_hX2 : 2 ≤ X)
    (hlogX : 600 ≤ Real.log (X : ℝ)) (hA_ne : A ≠ 0) (_hXA : 0 < (X : ℤ) + A)
    (hspec : Real.log (|A| : ℝ) ≤ Real.log (X : ℝ) / 10 →
      let g := Nat.gcd X A.natAbs
      let U := A.natAbs / g
      QStar * (Real.log (X : ℝ) - 2 * Real.log (g : ℝ) - 1 -
          Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ) - 4 * Real.log 6) ≤
        (Real.log (X : ℝ) - Real.log (g : ℝ)) / 6 + tameLoss X +
          Real.log (g : ℝ) / 12 + Real.log (U : ℝ) + 10) :
    (QStar - 1 / 6) * Real.log (X : ℝ) - tameLoss X - 20 ≤
      Real.log (|A| : ℝ) + QStar * Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ) := by
  have hT1 := target1_spectral_constants_and_simple_primes
  have hQ_gt : (40 : ℝ) / 191 < QStar := hT1.2.1.2.1
  have hQ_lt : QStar < 21 / 100 := hT1.2.1.2.2.1
  have hQ_pos : 0 < QStar := by linarith
  have h2Q : 2 * QStar - 1 / 12 < 1 := hT1.2.2.2.1
  have hconst : 10 + QStar * (1 + 4 * Real.log 6) < 20 := hT1.2.2.2.2.1
  have hP_ge1 : 1 ≤ simplePrimeProd (Int.toNat ((X : ℤ) + A)) :=
    (hT1.1 (Int.toNat ((X : ℤ) + A))).2.2.1
  have hlogP_nn : 0 ≤ Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hP_ge1)
  have hTX_nn : 0 ≤ tameLoss X := tameLoss_nonneg X
  by_cases hA_le : Real.log (|A| : ℝ) ≤ Real.log (X : ℝ) / 10
  · have h68 := hspec hA_le
    dsimp only at h68
    set g := Nat.gcd X A.natAbs
    set U := A.natAbs / g
    have hA_pos : 0 < A.natAbs := Int.natAbs_pos.mpr hA_ne
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right X hA_pos
    have hg_dvd : g ∣ A.natAbs := Nat.gcd_dvd_right X A.natAbs
    have hgU : g * U = A.natAbs := Nat.mul_div_cancel' hg_dvd
    have hU_pos : 0 < U := Nat.div_pos (Nat.le_of_dvd hA_pos hg_dvd) hg_pos
    have hlogg_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast hg_pos)
    have hlogA_eq : Real.log (|A| : ℝ) = Real.log (g : ℝ) + Real.log (U : ℝ) := by
      have hcast : (|A| : ℝ) = ((A.natAbs : ℕ) : ℝ) := by
        simp [Int.cast_abs]
      rw [hcast, ← hgU, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast ne_of_gt hg_pos) (by exact_mod_cast ne_of_gt hU_pos)]
    have hg_coeff : (2 * QStar - 1 / 12) * Real.log (g : ℝ) ≤ Real.log (g : ℝ) := by
      nlinarith
    nlinarith [h68, hlogA_eq, hg_coeff, hconst]
  · push Not at hA_le
    have hQP_nn : 0 ≤ QStar * Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ) :=
      mul_nonneg (le_of_lt hQ_pos) hlogP_nn
    nlinarith [hA_le, hQ_lt, hlogX, hTX_nn, hQP_nn]

private lemma erdos_936_from_universal_gap (a n : ℕ) (σ : ℤ) (ha : 2 ≤ a) (hn : 1000 ≤ n)
    (hσ : σ = 1 ∨ σ = -1)
    (hgap : (QStar - 1 / 6) * Real.log ((a ^ n : ℕ) : ℝ) - tameLoss (a ^ n) - 20 ≤
      Real.log (|σ| : ℝ) +
        QStar * Real.log (simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) : ℝ)) :
    0 < (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ∧
    (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ≤
      Real.log (simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) : ℝ) ∧
    ¬ IsPowerful (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) := by
  have hT1 := target1_spectral_constants_and_simple_primes
  have hQ_gt : (40 : ℝ) / 191 < QStar := hT1.2.1.2.1
  have hQ_pos : 0 < QStar := by linarith
  have h16_gt : (49 : ℝ) / 240 < 1 - 1 / (6 * QStar) := hT1.2.1.2.2.2.2.1
  have h20Q : 20 / QStar < 191 / 2 := hT1.2.2.2.2.2.1
  have hpos_const : 0 < (49 : ℝ) / 240 * 1000 * Real.log 2 - 191 / 2 := hT1.2.2.2.2.2.2.1
  have hTzero : tameLoss (a ^ n) = 0 := tameLoss_pow_eq_zero a n ha (by omega)
  have hlogσ : Real.log (|σ| : ℝ) = 0 := by
    rcases hσ with rfl | rfl <;> norm_num
  have hlog_pow : Real.log ((a ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log (a : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hTzero, hlogσ, hlog_pow, sub_zero, zero_add] at hgap
  have hloga_ge : Real.log 2 ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast ha)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloga_pos : 0 < Real.log (a : ℝ) := by linarith
  have hn' : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_loga_pos : 0 < (n : ℝ) * Real.log (a : ℝ) := mul_pos (by linarith) hloga_pos
  have hpos : 0 < (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 := by
    have hmul : (1000 : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log (a : ℝ) :=
      mul_le_mul hn' hloga_ge (le_of_lt hlog2_pos) (by linarith)
    nlinarith
  have hdiv : ((QStar - 1 / 6) * ((n : ℝ) * Real.log (a : ℝ)) - 20) / QStar ≤
      Real.log (simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) : ℝ) := by
    rw [div_le_iff₀ hQ_pos]
    linarith
  have halg : ((QStar - 1 / 6) * ((n : ℝ) * Real.log (a : ℝ)) - 20) / QStar =
      (1 - 1 / (6 * QStar)) * ((n : ℝ) * Real.log (a : ℝ)) - 20 / QStar := by
    field_simp [ne_of_gt hQ_pos]
  rw [halg] at hdiv
  have hmain : (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ≤
      Real.log (simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) : ℝ) := by
    have h1 : (49 : ℝ) / 240 * ((n : ℝ) * Real.log (a : ℝ)) <
        (1 - 1 / (6 * QStar)) * ((n : ℝ) * Real.log (a : ℝ)) :=
      mul_lt_mul_of_pos_right h16_gt hn_loga_pos
    linarith
  have hnotpow : ¬ IsPowerful (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) := by
    intro hP
    have hP1 : simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) = 1 :=
      ((hT1.1 _).1.mp hP).2
    rw [hP1, Nat.cast_one, Real.log_one] at hmain
    linarith
  exact ⟨hpos, hmain, hnotpow⟩

/-- **Target 8 (Proposition 6.1 algebraic closure, Step 3 prime-loss inequality, Corollary 6.2 — Standalone Implications):**
1. Prop. 6.1 Step 3 inactive prime-loss bound for `p > 3` dividing `DU = (X/g) U` with `Coprime D U`;
2. Prop. 6.1 algebraic closure: for any `X ≥ 2` (`log X ≥ 600`) and nonzero `A` (`X + A > 0`),
   the combined Step-4 bound (6.6)+(6.8) (in the `log |A| ≤ log X / 10` regime) implies the
   universal gap inequality `log |A| + QStar log P(X + A) ≥ (QStar - 1/6) log X - T_X - 20` (Eq. 6.1 / 1.8);
3. Corollary 6.2 / Theorem 1.4(3): for any `a ≥ 2`, `n ≥ 1000`, `σ ∈ {1, -1}`, Eq. (6.1) at
   `(X, A) = (a^n, σ)` implies `0 < (49/240) n log a - 191/2 ≤ log P(a^n + σ)` (hence `¬ IsPowerful (a^n + σ)`). -/
public theorem target8_universal_gap_reduction_and_erdos_936 :
    (∀ (p X g U : ℕ), Nat.Prime p → 3 < p → 1 ≤ X → 1 ≤ g → g ∣ X → 1 ≤ U →
      Nat.Coprime (X / g) U → p ∣ (X / g) * U →
      let r := Int.natAbs (((X / g).factorization p : ℤ) - (U.factorization p : ℤ))
      max (0 : ℝ) (1 - (r : ℝ) / 12) ≤
        (if p ∣ X then max (0 : ℝ) (1 - (X.factorization p : ℝ) / 12) else 0) +
        (g.factorization p : ℝ) / 12 + (U.factorization p : ℝ)) ∧
    (∀ (X : ℕ) (A : ℤ), 2 ≤ X → 600 ≤ Real.log (X : ℝ) → A ≠ 0 → 0 < (X : ℤ) + A →
      (Real.log (|A| : ℝ) ≤ Real.log (X : ℝ) / 10 →
        let g := Nat.gcd X A.natAbs
        let U := A.natAbs / g
        QStar * (Real.log (X : ℝ) - 2 * Real.log (g : ℝ) - 1 -
            Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ) - 4 * Real.log 6) ≤
          (Real.log (X : ℝ) - Real.log (g : ℝ)) / 6 + tameLoss X +
            Real.log (g : ℝ) / 12 + Real.log (U : ℝ) + 10) →
      (QStar - 1 / 6) * Real.log (X : ℝ) - tameLoss X - 20 ≤
        Real.log (|A| : ℝ) + QStar * Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ)) ∧
    (∀ (a n : ℕ) (σ : ℤ), 2 ≤ a → 1000 ≤ n → (σ = 1 ∨ σ = -1) →
      ((QStar - 1 / 6) * Real.log ((a ^ n : ℕ) : ℝ) - tameLoss (a ^ n) - 20 ≤
        Real.log (|σ| : ℝ) +
          QStar * Real.log (simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) : ℝ)) →
      0 < (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ∧
      (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ≤
        Real.log (simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) : ℝ) ∧
      ¬ IsPowerful (Int.toNat (((a ^ n : ℕ) : ℤ) + σ))) :=
  ⟨inactive_prime_loss_bound, universal_gap_algebraic_closure, erdos_936_from_universal_gap⟩

end BrocardFactorial
