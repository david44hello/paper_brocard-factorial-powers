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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Target 9 — Power-Scale Gap Around `n!` and Uniform Logarithmic Cutoff

Proves `target9_power_scale_gap_and_log_cutoff` (standalone implications in Lean 4 + Mathlib):
- Theorem 1.4(2) Eq. (1.9) (implication): given `T(n) < 0.7416 n`, `¬ IsPowerful n!`, and Eq. (6.1)
  at `(n!, M - n!)`, derives the power-scale gap chain
  `(n!)^{1/10000} < (n!)^{Q* - 1/6} exp(-T(n) - 20) ≤ |M - n!|` for `n ≥ 10^8` and powerful `M`;
- Theorem 1.4(2) Eq. (1.10) (implication): under the same hypotheses for nonzero shifts `A`, derives
  the uniform logarithmic cutoff `n < max(10^8, 1000 log |A|)` whenever `|n! + A|` is powerful or
  `n! + A = m^k` (`k ≥ 2`);
- Small-shift cutoff (unconditional): `1 ≤ |A| ≤ 10 → 1000 log |A| < 10^8`.
-/

namespace BrocardFactorial

private lemma factorial_log_gt (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * (Real.log (n : ℝ) - 1) < Real.log (Nat.factorial n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hstep : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have hsub : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        field_simp [ne_of_gt hk_pos]
        ring
      linarith
    have hmul : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
      rw [← Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)]
      have := mul_le_mul_of_nonneg_left hstep (le_of_lt hk_pos)
      rwa [mul_one_div_cancel (ne_of_gt hk_pos)] at this
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (ne_of_gt (by exact_mod_cast Nat.succ_pos k))
      (ne_of_gt hfac_pos), Nat.cast_succ]
    linarith

private lemma log_ten_gt : (23 : ℝ) / 10 < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hx : |(23 : ℝ) / 40| ≤ 1 := by norm_num
  have hbd := Real.exp_bound hx (n := 6) (by norm_num)
  have hval : ∑ m ∈ Finset.range 6, ((23 : ℝ) / 40) ^ m / (m.factorial : ℝ) < 17771 / 10000 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hrem : |((23 : ℝ) / 40)| ^ 6 * (((6 : ℕ) : ℝ) + 1) / ((Nat.factorial 6 : ℝ) * (6 : ℕ)) <
      1 / 10000 := by
    simp [Nat.factorial]
    norm_num
  have hexp_lt : Real.exp ((23 : ℝ) / 40) < 17772 / 10000 := by
    have hle := (abs_sub_le_iff.mp hbd).1
    linarith
  have hpow : Real.exp ((23 : ℝ) / 10) = (Real.exp ((23 : ℝ) / 40)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hpow]
  have hexp_nn : 0 ≤ Real.exp ((23 : ℝ) / 40) := le_of_lt (Real.exp_pos _)
  have h4 : (Real.exp ((23 : ℝ) / 40)) ^ 4 < ((17772 : ℝ) / 10000) ^ 4 :=
    pow_lt_pow_left₀ hexp_lt hexp_nn (by norm_num)
  have hnum : ((17772 : ℝ) / 10000) ^ 4 < 10 := by norm_num
  linarith

private lemma log_1e8_gt : (184 : ℝ) / 10 < Real.log (100000000 : ℝ) := by
  have h10 : (100000000 : ℝ) = (10 : ℝ) ^ 8 := by norm_num
  rw [h10, Real.log_pow]
  push_cast
  linarith [log_ten_gt]

private lemma factorial_log_1e8_gt {n : ℕ} (hn : 100000000 ≤ n) :
    (174 : ℝ) / 10 * (n : ℝ) < Real.log (Nat.factorial n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hfac := factorial_log_gt n hn2
  have hn_ge : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : (184 : ℝ) / 10 < Real.log (n : ℝ) :=
    lt_of_lt_of_le log_1e8_gt (Real.log_le_log (by norm_num) hn_ge)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  nlinarith

private lemma power_scale_gap_chain (n M : ℕ) (hn : 100000000 ≤ n) (hM : IsPowerful M)
    (hT : tameLoss (Nat.factorial n) < 0.7416 * (n : ℝ))
    (hnotpow : ¬ IsPowerful (Nat.factorial n))
    (hgap : (QStar - 1 / 6) * Real.log (Nat.factorial n : ℝ) - tameLoss (Nat.factorial n) - 20 ≤
      Real.log (|(M : ℤ) - (Nat.factorial n : ℤ)| : ℝ) +
        QStar * Real.log (simplePrimeProd M : ℝ)) :
    (Nat.factorial n : ℝ) ^ ((1 : ℝ) / 10000) <
      (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) ∧
    (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) ≤
      |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)| := by
  have hT1 := target1_spectral_constants_and_simple_primes
  have hQ16 : (49 : ℝ) / 1146 < QStar - 1 / 6 := hT1.2.1.2.2.2.1
  have hP1 : simplePrimeProd M = 1 := ((hT1.1 M).1.mp hM).2
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hH_gt : (174 : ℝ) / 10 * (n : ℝ) < Real.log (Nat.factorial n : ℝ) :=
    factorial_log_1e8_gt hn
  have hn_ge : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_lt :
      ((1 : ℝ) / 10000) * Real.log (Nat.factorial n : ℝ) <
        (QStar - 1 / 6) * Real.log (Nat.factorial n : ℝ) - tameLoss (Nat.factorial n) - 20 := by
    have hcoeff : (49 : ℝ) / 1146 - 1 / 10000 < QStar - 1 / 6 - 1 / 10000 := by linarith
    have hH_pos : 0 < Real.log (Nat.factorial n : ℝ) := by linarith
    have h1 : ((49 : ℝ) / 1146 - 1 / 10000) * ((174 : ℝ) / 10 * (n : ℝ)) <
        (QStar - 1 / 6 - 1 / 10000) * Real.log (Nat.factorial n : ℝ) := by
      have ha : ((49 : ℝ) / 1146 - 1 / 10000) * ((174 : ℝ) / 10 * (n : ℝ)) <
          ((49 : ℝ) / 1146 - 1 / 10000) * Real.log (Nat.factorial n : ℝ) :=
        mul_lt_mul_of_pos_left hH_gt (by norm_num)
      have hb : ((49 : ℝ) / 1146 - 1 / 10000) * Real.log (Nat.factorial n : ℝ) <
          (QStar - 1 / 6 - 1 / 10000) * Real.log (Nat.factorial n : ℝ) :=
        mul_lt_mul_of_pos_right hcoeff hH_pos
      linarith
    linarith
  have hchain1 :
      (Nat.factorial n : ℝ) ^ ((1 : ℝ) / 10000) <
        (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) := by
    rw [Real.rpow_def_of_pos hfac_pos, Real.rpow_def_of_pos hfac_pos, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hne : M ≠ Nat.factorial n := fun h => hnotpow (h ▸ hM)
  have hdiff_ne : ((M : ℤ) - (Nat.factorial n : ℤ)) ≠ 0 := by omega
  have habs_pos : (0 : ℝ) < |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)| := by
    exact abs_pos.mpr (by exact_mod_cast hdiff_ne)
  have hcast_abs : (|(M : ℤ) - (Nat.factorial n : ℤ)| : ℝ) =
      |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)| := by
    push_cast
    rfl
  rw [hP1, Nat.cast_one, Real.log_one, mul_zero, add_zero, hcast_abs] at hgap
  have hchain2 :
      (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) ≤
        |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hfac_pos, ← Real.exp_add]
    have hle := Real.exp_le_exp.mpr (show Real.log (Nat.factorial n : ℝ) * (QStar - 1 / 6) +
        (-tameLoss (Nat.factorial n) - 20) ≤ Real.log |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)| by
      linarith)
    rwa [Real.exp_log habs_pos] at hle
  exact ⟨hchain1, hchain2⟩

private lemma pow_isPowerful_of_pos {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    IsPowerful (m ^ k) := by
  refine ⟨Nat.one_le_pow k m hm, ?_⟩
  intro p hp hdvd
  have hpm : p ∣ m := hp.dvd_of_dvd_pow hdvd
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
  have hvm : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  nlinarith

private lemma uniform_log_cutoff (n : ℕ) (A : ℤ) (hA_ne : A ≠ 0)
    (hT : 100000000 ≤ n → tameLoss (Nat.factorial n) < 0.7416 * (n : ℝ))
    (hnotpow : 100000000 ≤ n → ¬ IsPowerful (Nat.factorial n))
    (hgap : 100000000 ≤ n → 0 < (Nat.factorial n : ℤ) + A →
      (QStar - 1 / 6) * Real.log (Nat.factorial n : ℝ) - tameLoss (Nat.factorial n) - 20 ≤
        Real.log (|A| : ℝ) +
          QStar * Real.log (simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + A)) : ℝ))
    (hpow : IsPowerful (Int.natAbs ((Nat.factorial n : ℤ) + A)) ∨
      ∃ m k : ℕ, 2 ≤ k ∧ (Nat.factorial n : ℤ) + A = (m : ℤ) ^ k) :
    (n : ℝ) < max (100000000 : ℝ) (1000 * Real.log (|A| : ℝ)) := by
  by_cases hn : n < 100000000
  · have hn' : (n : ℝ) < 100000000 := by exact_mod_cast hn
    exact lt_of_lt_of_le hn' (le_max_left _ _)
  · push Not at hn
    have hH_gt : (174 : ℝ) / 10 * (n : ℝ) < Real.log (Nat.factorial n : ℝ) :=
      factorial_log_1e8_gt hn
    have hn_ge : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hA_pos : (0 : ℝ) < (|A| : ℝ) := by
      have : (0 : ℤ) < |A| := abs_pos.mpr hA_ne
      exact_mod_cast this
    suffices hlogA : (n : ℝ) < 1000 * Real.log (|A| : ℝ) from
      lt_of_lt_of_le hlogA (le_max_right _ _)
    by_cases hpos : 0 < (Nat.factorial n : ℤ) + A
    · set M := Int.toNat ((Nat.factorial n : ℤ) + A)
      have hM_eq : (M : ℤ) = (Nat.factorial n : ℤ) + A := Int.toNat_of_nonneg (le_of_lt hpos)
      have hM_pos : 1 ≤ M := by omega
      have hM_pow : IsPowerful M := by
        rcases hpow with hP | ⟨m, k, hk, hmk⟩
        · have hnat : Int.natAbs ((Nat.factorial n : ℤ) + A) = M := by omega
          rwa [hnat] at hP
        · have hM_mk : M = m ^ k := by
            have : (M : ℤ) = ((m ^ k : ℕ) : ℤ) := by
              rw [hM_eq, hmk, Nat.cast_pow]
            exact_mod_cast this
          have hm1 : 1 ≤ m := by
            by_contra hm0
            have hm0' : m = 0 := by omega
            rw [hm0', zero_pow (by omega)] at hM_mk
            omega
          rw [hM_mk]
          exact pow_isPowerful_of_pos hm1 hk
      have hdiff : (M : ℤ) - (Nat.factorial n : ℤ) = A := by omega
      have hdiff_real : ((M : ℝ) - (Nat.factorial n : ℝ)) = (A : ℝ) := by
        exact_mod_cast hdiff
      have hgapM :
          (QStar - 1 / 6) * Real.log (Nat.factorial n : ℝ) - tameLoss (Nat.factorial n) - 20 ≤
            Real.log (|(M : ℤ) - (Nat.factorial n : ℤ)| : ℝ) +
              QStar * Real.log (simplePrimeProd M : ℝ) := by
        have h1 := hgap hn hpos
        simpa [Int.cast_abs, hdiff_real] using h1
      have hchain := power_scale_gap_chain n M hn hM_pow (hT hn) (hnotpow hn) hgapM
      have hlt_abs : (Nat.factorial n : ℝ) ^ ((1 : ℝ) / 10000) < (|A| : ℝ) := by
        have hlt := lt_of_lt_of_le hchain.1 hchain.2
        simpa [Int.cast_abs, hdiff_real] using hlt
      have hlog_lt : Real.log ((Nat.factorial n : ℝ) ^ ((1 : ℝ) / 10000)) < Real.log (|A| : ℝ) :=
        Real.log_lt_log (Real.rpow_pos_of_pos hfac_pos _) hlt_abs
      rw [Real.log_rpow hfac_pos] at hlog_lt
      linarith
    · push Not at hpos
      have hle_abs : (Nat.factorial n : ℝ) ≤ (|A| : ℝ) := by
        have : (Nat.factorial n : ℤ) ≤ |A| := by
          have : (Nat.factorial n : ℤ) ≤ -A := by omega
          exact le_trans this (neg_le_abs A)
        exact_mod_cast this
      have hlog_le : Real.log (Nat.factorial n : ℝ) ≤ Real.log (|A| : ℝ) :=
        Real.log_le_log hfac_pos hle_abs
      linarith

private lemma small_shift_log_cutoff (A : ℤ) (hA1 : 1 ≤ |A|) (hA10 : |A| ≤ 10) :
    1000 * Real.log (|A| : ℝ) < (100000000 : ℝ) := by
  have h1 : (1 : ℝ) ≤ (|A| : ℝ) := by exact_mod_cast hA1
  have h10 : (|A| : ℝ) ≤ 10 := by exact_mod_cast hA10
  have hlog : Real.log (|A| : ℝ) ≤ (|A| : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith

/-- **Target 9 (Theorem 1.4(2) Eqs. (1.9)–(1.10) and small-shift cutoff — Standalone Implications):**
1. Power-scale gap chain (Eq. 1.9): for `n ≥ 10^8` and powerful `M`, given `T(n) < 0.7416 n`,
   `¬ IsPowerful n!`, and Eq. (6.1) at `(n!, M - n!)`, we have the chain
   `(n!)^{1/10000} < (n!)^{Q* - 1/6} exp(-T(n) - 20) ≤ |M - n!|`;
2. Uniform logarithmic cutoff (Eq. 1.10): under the same hypotheses, whenever `A ≠ 0` and either
   `IsPowerful |n! + A|` or `n! + A = m^k` (`m ≥ 0, k ≥ 2`), `(n : ℝ) < max 10^8 (1000 log |A|)`;
3. Small-shift cutoff: `1 ≤ |A| ≤ 10 → 1000 log |A| < 10^8`. -/
public theorem target9_power_scale_gap_and_log_cutoff :
    (∀ (n M : ℕ), 100000000 ≤ n → IsPowerful M →
      tameLoss (Nat.factorial n) < 0.7416 * (n : ℝ) →
      ¬ IsPowerful (Nat.factorial n) →
      ((QStar - 1 / 6) * Real.log (Nat.factorial n : ℝ) - tameLoss (Nat.factorial n) - 20 ≤
        Real.log (|(M : ℤ) - (Nat.factorial n : ℤ)| : ℝ) +
          QStar * Real.log (simplePrimeProd M : ℝ)) →
      (Nat.factorial n : ℝ) ^ ((1 : ℝ) / 10000) <
        (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) ∧
      (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) ≤
        |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)|) ∧
    (∀ (n : ℕ) (A : ℤ), A ≠ 0 →
      (100000000 ≤ n → tameLoss (Nat.factorial n) < 0.7416 * (n : ℝ)) →
      (100000000 ≤ n → ¬ IsPowerful (Nat.factorial n)) →
      (100000000 ≤ n → 0 < (Nat.factorial n : ℤ) + A →
        (QStar - 1 / 6) * Real.log (Nat.factorial n : ℝ) - tameLoss (Nat.factorial n) - 20 ≤
          Real.log (|A| : ℝ) +
            QStar * Real.log (simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + A)) : ℝ)) →
      (IsPowerful (Int.natAbs ((Nat.factorial n : ℤ) + A)) ∨
        ∃ m k : ℕ, 2 ≤ k ∧ (Nat.factorial n : ℤ) + A = (m : ℤ) ^ k) →
      (n : ℝ) < max (100000000 : ℝ) (1000 * Real.log (|A| : ℝ))) ∧
    (∀ A : ℤ, 1 ≤ |A| → |A| ≤ 10 → 1000 * Real.log (|A| : ℝ) < (100000000 : ℝ)) :=
  ⟨power_scale_gap_chain, uniform_log_cutoff, small_shift_log_cutoff⟩

end BrocardFactorial
