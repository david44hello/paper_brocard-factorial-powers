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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Consistency Witnesses for Parameterized Predicates in `Core.lean`

Mechanically verifies that the three parameterized predicates in `Core.lean` are non-vacuously
inhabited (strictly `[propext, Classical.choice, Quot.sound]`):
1. `witness_bklnw_bounds : BKLNWBounds (fun x => x)` (identity function);
2. `witness_spectral_cover_bounds : SpectralCoverBounds (fun M => Real.log (M : ℝ)) (fun X => Real.log (X : ℝ))`
   (`log / log` sample);
3. `witness_finite_sweep_35 : FiniteSweepWitnesses 35 35 35 35` (concrete kernel-verified
   modular prime witnesses across all `20` shifts `1 ≤ |A| ≤ 10` and all `16` odd primes
   `3 ≤ ℓ ≤ 59` for both signs `±1` at `n = 35`).

Note: these small-range / synthetic instances witness consistency of the three `Core.lean`
predicates only — none establishes `[BKLNW21]`, `EMWExternalInput`, `[OAI26emw]`, or the full
`10^8` sweep.
-/

namespace BrocardFactorial

open scoped BigOperators

/-! ### 1. Consistency Witness for `BKLNWBounds` -/

/-- The identity function `x ↦ x` satisfies the parameterized `BKLNWBounds` predicate. -/
public theorem witness_bklnw_bounds : BKLNWBounds (fun x => x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; linarith
  · intro x hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    have hpos : 0 < 1.2323 / Real.log x := div_pos (by norm_num) hlog
    nlinarith
  · intro x hx
    have hx1 : 1 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hpos : 0 < 0.010236 / Real.log x := div_pos (by norm_num) hlog
    nlinarith

/-! ### 2. Consistency Witness for `SpectralCoverBounds` -/

private lemma QStar_pos_lt_one : 0 < QStar ∧ QStar < 1 := by
  unfold QStar J2Star RStar bStar
  have hsq : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  have hsq_pos : 0 < Real.sqrt (5 / 8) := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt1 : Real.sqrt (5 / 8) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb_pos : 0 < 1 + Real.sqrt (5 / 8) := by linarith
  have hR_pos : 0 < 8 * (1 + Real.sqrt (5 / 8)) / 3 - 1 / (1 + Real.sqrt (5 / 8)) := by
    have h1 : 1 / (1 + Real.sqrt (5 / 8)) < 1 := (div_lt_one hb_pos).mpr (by linarith)
    linarith
  have hJ_pos : 0 < 2 - 2 / (1 + Real.sqrt (5 / 8)) := by
    have h1 : 2 / (1 + Real.sqrt (5 / 8)) < 2 := by
      rw [div_lt_iff₀ hb_pos]; linarith
    linarith
  have hJ_lt_R : 2 - 2 / (1 + Real.sqrt (5 / 8)) <
      8 * (1 + Real.sqrt (5 / 8)) / 3 - 1 / (1 + Real.sqrt (5 / 8)) := by
    have h1 : 1 / (1 + Real.sqrt (5 / 8)) < 1 := (div_lt_one hb_pos).mpr (by linarith)
    have h2 : 0 < 1 / (1 + Real.sqrt (5 / 8)) := by positivity
    have h3 : 2 / (1 + Real.sqrt (5 / 8)) = 2 * (1 / (1 + Real.sqrt (5 / 8))) := by ring
    linarith
  exact ⟨div_pos hJ_pos hR_pos, (div_lt_one hR_pos).mpr hJ_lt_R⟩

private lemma QThree_lt_one : QThree < 1 := by
  unfold QThree J3Three RThree
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h89_lt1 : Real.sqrt (8 / 9) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hR_pos : 0 < 7 / Real.sqrt 3 := by positivity
  rw [div_lt_one hR_pos]
  have hnum : 4 / Real.sqrt 3 * Real.sqrt (8 / 9) < 4 / Real.sqrt 3 := by
    have : 0 < 4 / Real.sqrt 3 := by positivity
    nlinarith
  have hstep : 4 / Real.sqrt 3 - 2 / Real.sqrt 3 < 7 / Real.sqrt 3 := by
    have : 0 < 5 / Real.sqrt 3 := by positivity
    have hdiff : 7 / Real.sqrt 3 - (4 / Real.sqrt 3 - 2 / Real.sqrt 3) = 5 / Real.sqrt 3 := by ring
    linarith
  linarith

/-- `(log M, log X)` satisfies the parameterized `SpectralCoverBounds` predicate. -/
public theorem witness_spectral_cover_bounds :
    SpectralCoverBounds (fun M => Real.log (M : ℝ)) (fun X => Real.log (X : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn σ _
    have hnn : 0 ≤ Real.log (Nat.factorial n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
    simp only [sub_self, mul_zero]
    linarith
  · intro n hn σ hσ _
    have hfact_ge : 2 ≤ Nat.factorial n := by
      have h2 : Nat.factorial 2 ≤ Nat.factorial n := Nat.factorial_le (by omega)
      simpa using h2
    have hN_le : (Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ) ≤ 2 * (Nat.factorial n : ℝ) := by
      rcases hσ with rfl | rfl
      · have h1 : Int.toNat ((Nat.factorial n : ℤ) + 1) = Nat.factorial n + 1 := by omega
        rw [h1]; push_cast
        have : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
        linarith
      · have h1 : Int.toNat ((Nat.factorial n : ℤ) + -1) = Nat.factorial n - 1 := by omega
        rw [h1]
        have : Nat.factorial n - 1 ≤ 2 * Nat.factorial n := by omega
        exact_mod_cast this
    have hN_pos : (0 : ℝ) < (Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ) := by
      rcases hσ with rfl | rfl
      · have : 1 ≤ Int.toNat ((Nat.factorial n : ℤ) + 1) := by omega
        positivity
      · have : 1 ≤ Int.toNat ((Nat.factorial n : ℤ) + -1) := by omega
        positivity
    have hlog_le : Real.log (Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ) ≤
        Real.log (Nat.factorial n : ℝ) + Real.log 2 := by
      calc Real.log (Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ)
          ≤ Real.log (2 * (Nat.factorial n : ℝ)) := Real.log_le_log hN_pos hN_le
        _ = Real.log 2 + Real.log (Nat.factorial n : ℝ) :=
            Real.log_mul (by norm_num) (by positivity)
        _ = Real.log (Nat.factorial n : ℝ) + Real.log 2 := by ring
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlogN_nn : 0 ≤ Real.log (Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ) := by
      apply Real.log_nonneg
      rcases hσ with rfl | rfl
      · have : 1 ≤ Int.toNat ((Nat.factorial n : ℤ) + 1) := by omega
        exact_mod_cast this
      · have : 1 ≤ Int.toNat ((Nat.factorial n : ℤ) + -1) := by omega
        exact_mod_cast this
    have hlogF_nn : 0 ≤ Real.log (Nat.factorial n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
    have hQ3 : QThree < 1 := QThree_lt_one
    nlinarith
  · intro X A hX hlogX hA hXA hlogA
    dsimp only
    set g := Nat.gcd X A.natAbs
    set U := A.natAbs / g
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left A.natAbs (by omega)
    have hU_pos : 1 ≤ U := by
      have hAnz : 1 ≤ A.natAbs := Int.natAbs_pos.mpr hA
      have hgd : g ∣ A.natAbs := Nat.gcd_dvd_right X A.natAbs
      have : g ≤ A.natAbs := Nat.le_of_dvd hAnz hgd
      exact Nat.div_pos this hg_pos
    have hg_le_X : g ≤ X := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left X A.natAbs)
    have hlogg_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast hg_pos)
    have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hU_pos)
    have hlogg_le : Real.log (g : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hg_le_X)
    -- Since `log |A| ≤ log X / 10` and `log X ≥ 600`, `|A| ≤ X / 2`, so `X + A ≥ X / 2`
    have hA_le_half : (|A| : ℝ) ≤ (X : ℝ) / 2 := by
      have hA_pos : (0 : ℝ) < (|A| : ℝ) := by
        have : (1 : ℤ) ≤ |A| := Int.one_le_abs hA
        exact_mod_cast this
      have hexp : (|A| : ℝ) ≤ Real.exp (Real.log (X : ℝ) / 10) := by
        rw [← Real.exp_log hA_pos]; exact Real.exp_le_exp.mpr hlogA
      have hX2 : Real.exp (Real.log (X : ℝ) / 10) ≤ (X : ℝ) / 2 := by
        have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
        rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,
          Real.log_div (ne_of_gt hXpos) (by norm_num)]
        linarith [Real.log_two_lt_d9]
      exact le_trans hexp hX2
    have hXA_ge : (X : ℝ) / 2 ≤ (Int.toNat ((X : ℤ) + A) : ℝ) := by
      have hcast : (Int.toNat ((X : ℤ) + A) : ℝ) = (X : ℝ) + (A : ℝ) := by
        have h1 : ((Int.toNat ((X : ℤ) + A) : ℕ) : ℤ) = (X : ℤ) + A := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [hcast]
      have h1 := (abs_le.mp (show |(A : ℝ)| ≤ (X : ℝ) / 2 by exact_mod_cast hA_le_half)).1
      linarith
    have hlogXA_ge : Real.log (X : ℝ) - Real.log 2 ≤ Real.log (Int.toNat ((X : ℤ) + A) : ℝ) := by
      have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
      calc Real.log (X : ℝ) - Real.log 2 = Real.log ((X : ℝ) / 2) :=
            (Real.log_div (ne_of_gt hXpos) (by norm_num)).symm
        _ ≤ Real.log (Int.toNat ((X : ℤ) + A) : ℝ) := Real.log_le_log (by positivity) hXA_ge
    have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlhs_neg : Real.log (X : ℝ) - 2 * Real.log (g : ℝ) - 1 -
        Real.log (Int.toNat ((X : ℤ) + A) : ℝ) - 4 * Real.log 6 ≤ 0 := by
      linarith
    have hQpos : 0 < QStar := QStar_pos_lt_one.1
    have hlhs_le : QStar * (Real.log (X : ℝ) - 2 * Real.log (g : ℝ) - 1 -
        Real.log (Int.toNat ((X : ℤ) + A) : ℝ) - 4 * Real.log 6) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hQpos) hlhs_neg
    have hrhs_nn : 0 ≤ (Real.log (X : ℝ) - Real.log (g : ℝ)) / 6 + Real.log (X : ℝ) +
        Real.log (g : ℝ) / 12 + Real.log (U : ℝ) + 10 := by
      linarith
    exact le_trans hlhs_le hrhs_nn

/-! ### 3. Concrete Kernel-Verified Small-Range Witness for `FiniteSweepWitnesses 35 35 35 35` -/

/-- Modular factorial helper `n! mod p` computed in `ℕ` without big-integer blowup. -/
private def factMod : ℕ → ℕ → ℕ
  | 0, p => 1 % p
  | n + 1, p => ((n + 1) * factMod n p) % p

private lemma factMod_eq (n p : ℕ) : factMod n p = Nat.factorial n % p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [factMod, Nat.factorial_succ, ih, Nat.mul_mod_mod]

/-- Structurally recursive modular exponentiation `a^e mod p` (reduces cleanly in `decide`). -/
private def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, p => 1 % p
  | e + 1, p => (a * powMod a e p) % p

private lemma powMod_eq (a e p : ℕ) : powMod a e p = (a ^ e) % p := by
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [powMod, pow_succ', ih, Nat.mul_mod_mod]

private lemma int_mod_of_factMod (n p : ℕ) (A : ℤ) (_hp : 1 ≤ p) :
    ((Nat.factorial n : ℤ) + A) % (p : ℤ) = (((factMod n p : ℤ) + A) % (p : ℤ)) := by
  rw [factMod_eq n p]
  have h1 : ((Nat.factorial n % p : ℕ) : ℤ) = (Nat.factorial n : ℤ) % (p : ℤ) := by
    exact_mod_cast Int.natCast_emod (Nat.factorial n) p
  rw [h1, Int.add_emod, Int.add_emod ((Nat.factorial n : ℤ) % (p : ℤ)) A, Int.emod_emod]

private lemma isSquareModWitness_of_check (p : ℕ) (n : ℕ) (A : ℤ)
    (hp : Nat.Prime p) (hodd : Odd p)
    (hcheck : ∀ x ∈ Finset.range p, (x * x) % p ≠ Int.toNat ((((factMod n p : ℤ) + A) % (p : ℤ)))) :
    IsSquareModWitness p ((Nat.factorial n : ℤ) + A) := by
  refine ⟨hp, hodd, ?_⟩
  intro x hx
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hmod_eq : ((Nat.factorial n : ℤ) + A) % (p : ℤ) = ((factMod n p : ℤ) + A) % (p : ℤ) :=
    int_mod_of_factMod n p A hp.one_le
  rw [hmod_eq] at hx
  set r : ℕ := Int.toNat (x % (p : ℤ))
  have hr_lt : r < p := by
    have hnn : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x (ne_of_gt hp_pos)
    have hlt : x % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos x hp_pos
    omega
  have hr_eq : (r : ℤ) = x % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hp_pos))
  have hsq_mod : (x ^ 2 : ℤ) % (p : ℤ) = (((r * r) % p : ℕ) : ℤ) := by
    rw [sq, Int.mul_emod, ← hr_eq]
    norm_cast
  rw [hsq_mod] at hx
  have hB_nn : 0 ≤ ((factMod n p : ℤ) + A) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
  have hnat_eq : (r * r) % p = Int.toNat (((factMod n p : ℤ) + A) % (p : ℤ)) := by
    have h1 : (((r * r) % p : ℕ) : ℤ) = ((Int.toNat (((factMod n p : ℤ) + A) % (p : ℤ)) : ℕ) : ℤ) := by
      rw [hx, Int.toNat_of_nonneg hB_nn]
    exact_mod_cast h1
  exact hcheck r (Finset.mem_range.mpr hr_lt) hnat_eq

private lemma isOddPowerModWitness_of_check (p ℓ n : ℕ) (σ : ℤ)
    (hp : Nat.Prime p) (hodd : Odd p) (hℓ : 1 ≤ ℓ) (hdvd : ℓ ∣ (p - 1))
    (hr : Int.toNat (((factMod n p : ℤ) + σ) % (p : ℤ)) ≠ 0)
    (hpow : powMod (Int.toNat (((factMod n p : ℤ) + σ) % (p : ℤ))) ((p - 1) / ℓ) p ≠ 1) :
    IsOddPowerModWitness p ℓ ((Nat.factorial n : ℤ) + σ) := by
  refine ⟨hp, hodd, hℓ, hdvd, ?_, ?_⟩
  · rw [int_mod_of_factMod n p σ hp.one_le]
    intro h0
    apply hr
    rw [h0]; rfl
  · have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hmod_eq : ((Nat.factorial n : ℤ) + σ) % (p : ℤ) = ((factMod n p : ℤ) + σ) % (p : ℤ) :=
      int_mod_of_factMod n p σ hp.one_le
    set r : ℕ := Int.toNat (((factMod n p : ℤ) + σ) % (p : ℤ))
    have hr_cast : (r : ℤ) = ((Nat.factorial n : ℤ) + σ) % (p : ℤ) := by
      rw [hmod_eq]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp_pos))
    have hpow_z : (((Nat.factorial n : ℤ) + σ) ^ ((p - 1) / ℓ)) % (p : ℤ) =
        ((powMod r ((p - 1) / ℓ) p : ℕ) : ℤ) := by
      have hpow_mod : ∀ (a : ℤ) (e : ℕ), (a ^ e) % (p : ℤ) = ((a % (p : ℤ)) ^ e) % (p : ℤ) := by
        intro a e
        induction e with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ, Int.mul_emod, ih, Int.mul_emod ((a % (p : ℤ)) ^ k), Int.emod_emod]
      rw [powMod_eq, hpow_mod, ← hr_cast]
      norm_cast
    rw [hpow_z]
    intro h1
    apply hpow
    exact_mod_cast h1

/-- Concrete kernel-verified witness for `FiniteSweepWitnesses 35 35 35 35` (all 20 shifts and all
16 odd primes `3 ≤ ℓ ≤ 59`, both signs `±1`, strictly standard axioms). -/
public theorem witness_finite_sweep_35 : FiniteSweepWitnesses 35 35 35 35 := by
  constructor
  · intro A hA1 hA2 n hn1 hn2
    have hn : n = 35 := by omega
    subst hn
    have hA_bd := abs_le.mp hA2
    have hA_nz : A ≠ 0 := by intro h0; subst h0; simp at hA1
    have hcases : A = -10 ∨ A = -9 ∨ A = -8 ∨ A = -7 ∨ A = -6 ∨ A = -5 ∨ A = -4 ∨
        A = -3 ∨ A = -2 ∨ A = -1 ∨ A = 1 ∨ A = 2 ∨ A = 3 ∨ A = 4 ∨ A = 5 ∨
        A = 6 ∨ A = 7 ∨ A = 8 ∨ A = 9 ∨ A = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨41, isSquareModWitness_of_check 41 35 (-10) (by decide) (by decide) (by decide)⟩
    · exact ⟨37, isSquareModWitness_of_check 37 35 (-9) (by decide) (by decide) (by decide)⟩
    · exact ⟨41, isSquareModWitness_of_check 41 35 (-8) (by decide) (by decide) (by decide)⟩
    · exact ⟨37, isSquareModWitness_of_check 37 35 (-7) (by decide) (by decide) (by decide)⟩
    · exact ⟨37, isSquareModWitness_of_check 37 35 (-6) (by decide) (by decide) (by decide)⟩
    · exact ⟨41, isSquareModWitness_of_check 41 35 (-5) (by decide) (by decide) (by decide)⟩
    · exact ⟨43, isSquareModWitness_of_check 43 35 (-4) (by decide) (by decide) (by decide)⟩
    · exact ⟨37, isSquareModWitness_of_check 37 35 (-3) (by decide) (by decide) (by decide)⟩
    · exact ⟨43, isSquareModWitness_of_check 43 35 (-2) (by decide) (by decide) (by decide)⟩
    · exact ⟨41, isSquareModWitness_of_check 41 35 (-1) (by decide) (by decide) (by decide)⟩
    · exact ⟨37, isSquareModWitness_of_check 37 35 1 (by decide) (by decide) (by decide)⟩
    · exact ⟨41, isSquareModWitness_of_check 41 35 2 (by decide) (by decide) (by decide)⟩
    · exact ⟨41, isSquareModWitness_of_check 41 35 3 (by decide) (by decide) (by decide)⟩
    · exact ⟨37, isSquareModWitness_of_check 37 35 4 (by decide) (by decide) (by decide)⟩
    · exact ⟨37, isSquareModWitness_of_check 37 35 5 (by decide) (by decide) (by decide)⟩
    · exact ⟨43, isSquareModWitness_of_check 43 35 6 (by decide) (by decide) (by decide)⟩
    · exact ⟨37, isSquareModWitness_of_check 37 35 7 (by decide) (by decide) (by decide)⟩
    · exact ⟨41, isSquareModWitness_of_check 41 35 8 (by decide) (by decide) (by decide)⟩
    · exact ⟨43, isSquareModWitness_of_check 43 35 9 (by decide) (by decide) (by decide)⟩
    · exact ⟨43, isSquareModWitness_of_check 43 35 10 (by decide) (by decide) (by decide)⟩
  · intro σ hσ ℓ hℓp hℓ1 hℓ2 n hn1 hn2
    have hn : n = 35 := by omega
    subst hn
    have hℓ_cases : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 11 ∨ ℓ = 13 ∨ ℓ = 17 ∨ ℓ = 19 ∨ ℓ = 23 ∨
        ℓ = 29 ∨ ℓ = 31 ∨ ℓ = 37 ∨ ℓ = 41 ∨ ℓ = 43 ∨ ℓ = 47 ∨ ℓ = 53 ∨ ℓ = 59 := by
      interval_cases ℓ <;> first | exact absurd hℓp (by decide) | simp
    rcases hσ with rfl | rfl
    · rcases hℓ_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨37, isOddPowerModWitness_of_check 37 3 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨41, isOddPowerModWitness_of_check 41 5 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨43, isOddPowerModWitness_of_check 43 7 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨67, isOddPowerModWitness_of_check 67 11 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨53, isOddPowerModWitness_of_check 53 13 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨103, isOddPowerModWitness_of_check 103 17 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨191, isOddPowerModWitness_of_check 191 19 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨47, isOddPowerModWitness_of_check 47 23 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨59, isOddPowerModWitness_of_check 59 29 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨311, isOddPowerModWitness_of_check 311 31 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨149, isOddPowerModWitness_of_check 149 37 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨83, isOddPowerModWitness_of_check 83 41 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨173, isOddPowerModWitness_of_check 173 43 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨283, isOddPowerModWitness_of_check 283 47 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨107, isOddPowerModWitness_of_check 107 53 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨709, isOddPowerModWitness_of_check 709 59 35 1 (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
    · rcases hℓ_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨43, isOddPowerModWitness_of_check 43 3 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨41, isOddPowerModWitness_of_check 41 5 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨43, isOddPowerModWitness_of_check 43 7 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨67, isOddPowerModWitness_of_check 67 11 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨53, isOddPowerModWitness_of_check 53 13 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨103, isOddPowerModWitness_of_check 103 17 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨191, isOddPowerModWitness_of_check 191 19 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨47, isOddPowerModWitness_of_check 47 23 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨59, isOddPowerModWitness_of_check 59 29 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨311, isOddPowerModWitness_of_check 311 31 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨149, isOddPowerModWitness_of_check 149 37 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨83, isOddPowerModWitness_of_check 83 41 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨173, isOddPowerModWitness_of_check 173 43 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨283, isOddPowerModWitness_of_check 283 47 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨107, isOddPowerModWitness_of_check 107 53 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩
      · exact ⟨709, isOddPowerModWitness_of_check 709 59 35 (-1) (by norm_num) (by decide) (by omega) (by decide) (by decide) (by decide)⟩

end BrocardFactorial
