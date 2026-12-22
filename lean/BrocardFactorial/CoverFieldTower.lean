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
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Field Tower `ℚ ⊆ F = ℚ(√3) ⊆ K = ℚ(ζ₁₂) ⊆ E = K(z)`

Formalizes the algebraic number-field tower of Section 2 and Proposition 6.1 Step 1:
- `F_field = ℚ(√3)` (`[F : ℚ] = 2`), `K_over_F = F(ζ₁₂) = F(i)` (`[K : F] = 2`, `[K : ℚ] = 4`),
  and `E_cover D U σ = K(z₀)` where `z₀^{12} = -σ U / D`;
- `E_cover D U σ` is finite, Galois over `ℚ`, `F`, and `K`, totally imaginary, and satisfies
  `2 ≤ [E : F] ≤ 24` with `Even [E : F]`;
- Transport of `D * z₀^{12} = D - N` and `ζ₁₂^{12} = 1` along every `p`-adic embedding
  `ι : E_cover D U σ →+* ℂ_[p]` (connecting directly to `LocalJetAndDefects.cover_local_data`);
- Exact degree `[E : K] = 12`, `[E : F] = 24` whenever `U = 1` and `D` admits a simple prime
  `p > 3` with `v_p(D) = 1` (Lemma 2.1(1)).
-/

@[expose] public section

namespace BrocardFactorial

noncomputable section

open scoped BigOperators
open Polynomial

/-! ### 1. Base Tower `F = ℚ(√3)`, `K = F(ζ₁₂)`, and `E = K(z₀)` -/

/-- The quadratic base field `F = ℚ(√3)` inside `ℂ`. -/
def F_field : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {((Real.sqrt 3 : ℝ) : ℂ)}

/-- The cyclotomic field `K = ℚ(ζ₁₂) = F(i)` viewed over `F = ℚ(√3)` inside `ℂ`. -/
def K_over_F : IntermediateField F_field ℂ :=
  IntermediateField.adjoin F_field {zeta12}

/-- Concrete complex root `z₀` of `z^{12} = -σ U / D` (`σ ∈ {1, -1}`, `D, U ≥ 1`). -/
def coverRoot (D U : ℕ) (σ : ℤ) : ℂ :=
  if σ = 1 then
    Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
      ((((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 12) : ℝ) : ℂ)
  else
    ((((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 12) : ℝ) : ℂ)

/-- The cover field `E = K(z₀)` viewed over `K = ℚ(ζ₁₂)` inside `ℂ`. -/
def E_cover (D U : ℕ) (σ : ℤ) : IntermediateField K_over_F ℂ :=
  IntermediateField.adjoin K_over_F {coverRoot D U σ}

/-- Splitting polynomial `(X^{12} + σ U / D)(X^{12} - 1) ∈ ℚ[X]`. -/
def coverPoly (D U : ℕ) (σ : ℤ) : Polynomial ℚ :=
  (X ^ 12 + C ((σ : ℚ) * (U : ℚ) / (D : ℚ))) * (X ^ 12 - 1)

theorem zeta12_eq_sqrt3_I :
    zeta12 = (((Real.sqrt 3 : ℝ) : ℂ) + Complex.I) / 2 := by
  have hexp : zeta12 = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
    unfold zeta12; congr 1; push_cast; ring
  rw [hexp, Complex.exp_mul_I]
  have hcos : Complex.cos ((Real.pi / 6 : ℝ) : ℂ) = (((Real.sqrt 3 : ℝ) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_six]
  have hsin : Complex.sin ((Real.pi / 6 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_six]
  rw [hcos, hsin]
  push_cast
  ring

theorem zeta12_inv_eq_sqrt3_I :
    zeta12⁻¹ = (((Real.sqrt 3 : ℝ) : ℂ) - Complex.I) / 2 := by
  have hsq : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hmul : zeta12 * ((((Real.sqrt 3 : ℝ) : ℂ) - Complex.I) / 2) = 1 := by
    rw [zeta12_eq_sqrt3_I]
    linear_combination (1 / 4 : ℂ) * hsq - (1 / 4 : ℂ) * Complex.I_sq
  exact (eq_inv_of_mul_eq_one_right hmul).symm

theorem zeta12_pow_twelve_eq_one : zeta12 ^ 12 = 1 := by
  have hexp : zeta12 = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
    unfold zeta12; congr 1; push_cast; ring
  rw [hexp, ← Complex.exp_nat_mul]
  have h : ((12 : ℕ) : ℂ) * (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

theorem zeta12_pow_six_eq_neg_one : zeta12 ^ 6 = -1 := by
  have hexp : zeta12 = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
    unfold zeta12; congr 1; push_cast; ring
  rw [hexp, ← Complex.exp_nat_mul]
  have h : ((6 : ℕ) : ℂ) * (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [h]
  exact Complex.exp_pi_mul_I

theorem zeta12_pow_three_eq_I : zeta12 ^ 3 = Complex.I := by
  have hexp : zeta12 = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
    unfold zeta12; congr 1; push_cast; ring
  rw [hexp, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) / 2 * Complex.I := by push_cast; ring
  rw [h]
  exact Complex.exp_pi_div_two_mul_I

theorem zeta12_pow_inj_lt12 {a b : ℕ} (ha : a < 12) (hb : b < 12)
    (h : zeta12 ^ a = zeta12 ^ b) : a = b := by
  have hexp : zeta12 = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
    unfold zeta12; congr 1; push_cast; ring
  rw [hexp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨k, hk⟩
  rw [Complex.ofReal_div] at hk
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hsc : (((a : ℝ) / 6 : ℝ) : ℂ) * ((Real.pi : ℂ) * Complex.I) =
      (((b : ℝ) / 6 + 2 * (k : ℝ) : ℝ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast at hk ⊢
    linear_combination hk
  have hreal : (a : ℝ) / 6 = (b : ℝ) / 6 + 2 * (k : ℝ) :=
    Complex.ofReal_injective (mul_right_cancel₀ hpiI hsc)
  have hint : (a : ℤ) = (b : ℤ) + 12 * k := by
    have : ((a : ℤ) : ℝ) = ((b : ℤ) + 12 * k : ℤ) := by push_cast; linarith
    exact_mod_cast this
  omega

theorem coverRoot_pow_twelve {D U : ℕ} {σ : ℤ} (hD : 1 ≤ D) (hU : 1 ≤ U)
    (hσ : σ = 1 ∨ σ = -1) :
    (coverRoot D U σ) ^ 12 = -(σ : ℂ) * (U : ℂ) / (D : ℂ) := by
  have hUD_pos : (0 : ℝ) < (U : ℝ) / (D : ℝ) := by positivity
  have hrpow12 : (((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 12)) ^ 12 = (U : ℝ) / (D : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hUD_pos)]
    norm_num
  rcases hσ with rfl | rfl
  · unfold coverRoot
    simp only [↓reduceIte, mul_pow, ← Complex.exp_nat_mul]
    have harg : ((12 : ℕ) : ℂ) * (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_mul_I, ← Complex.ofReal_pow, hrpow12]
    push_cast; ring
  · unfold coverRoot
    have hne : (-1 : ℤ) ≠ 1 := by decide
    simp only [hne, ↓reduceIte, ← Complex.ofReal_pow, hrpow12]
    push_cast; ring

theorem coverRoot_norm {D U : ℕ} {σ : ℤ} (hD : 1 ≤ D) (hU : 1 ≤ U) :
    ‖coverRoot D U σ‖ = ((D : ℝ) / (U : ℝ)) ^ (-(1 : ℝ) / 12) := by
  have hUD_pos : (0 : ℝ) < (U : ℝ) / (D : ℝ) := by positivity
  have hDU_pos : (0 : ℝ) < (D : ℝ) / (U : ℝ) := by positivity
  have hrpow_eq : ((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 12) =
      ((D : ℝ) / (U : ℝ)) ^ (-(1 : ℝ) / 12) := by
    rw [show (U : ℝ) / (D : ℝ) = ((D : ℝ) / (U : ℝ))⁻¹ by field_simp,
      Real.inv_rpow (le_of_lt hDU_pos), ← Real.rpow_neg (le_of_lt hDU_pos)]
    congr 1; ring
  have hrpow_nn : 0 ≤ ((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 12) :=
    Real.rpow_nonneg (le_of_lt hUD_pos) _
  unfold coverRoot
  split_ifs
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_of_nonneg hrpow_nn, hrpow_eq]
  · rw [Complex.norm_of_nonneg hrpow_nn, hrpow_eq]

theorem coverRoot_ne_zero {D U : ℕ} {σ : ℤ} (hD : 1 ≤ D) (hU : 1 ≤ U) :
    coverRoot D U σ ≠ 0 := by
  intro h
  have hn := coverRoot_norm (σ := σ) hD hU
  rw [h, norm_zero] at hn
  have hpos : (0 : ℝ) < ((D : ℝ) / (U : ℝ)) ^ (-(1 : ℝ) / 12) :=
    Real.rpow_pos_of_pos (by positivity) _
  linarith

theorem sqrt3_mem_F : ((Real.sqrt 3 : ℝ) : ℂ) ∈ F_field :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

theorem zeta12_mem_K : zeta12 ∈ K_over_F :=
  IntermediateField.subset_adjoin F_field _ (Set.mem_singleton _)

theorem I_mem_K : Complex.I ∈ K_over_F := by
  rw [← zeta12_pow_three_eq_I]
  exact pow_mem zeta12_mem_K 3

theorem zeta12_mem_E_cover (D U : ℕ) (σ : ℤ) : zeta12 ∈ E_cover D U σ :=
  IntermediateField.algebraMap_mem (E_cover D U σ) ⟨zeta12, zeta12_mem_K⟩

theorem coverRoot_mem_E_cover (D U : ℕ) (σ : ℤ) : coverRoot D U σ ∈ E_cover D U σ :=
  IntermediateField.subset_adjoin K_over_F _ (Set.mem_singleton _)

theorem I_mem_E_cover (D U : ℕ) (σ : ℤ) : Complex.I ∈ E_cover D U σ :=
  IntermediateField.algebraMap_mem (E_cover D U σ) ⟨Complex.I, I_mem_K⟩

/-! ### 2. Base Degrees `[F : ℚ] = 2`, `[K : F] = 2`, `[K : ℚ] = 4` -/

private lemma monic_deg2_irreducible {R : Type*} [Field R] {p : Polynomial R}
    (hmon : p.Monic) (hdeg : p.natDegree = 2) (hno : ∀ x : R, p.eval x ≠ 0) :
    Irreducible p := by
  refine ⟨fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmon.ne_zero hab
  have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmon.ne_zero hab
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
    have hc0 : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero])
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  · by_cases hb : b.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
      have hc0 : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero])
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have hlc : a.coeff 1 ≠ 0 := by rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
      let r : R := -(a.coeff 0) / a.coeff 1
      have har : a.eval r = 0 := by
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : a.natDegree ≤ 1),
          eval_add, eval_mul, eval_C, eval_X, eval_C]
        dsimp only [r]
        field_simp [hlc]
        ring
      exact hno r (by rw [hab, eval_mul, har, zero_mul])

private lemma sqrt3_not_mem_rat : ¬ ∃ q : ℚ, (q : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by
  rintro ⟨q, hq⟩
  have hqR : (q : ℝ) = Real.sqrt 3 := Complex.ofReal_injective (by simpa using hq)
  have hsq : (q : ℝ) ^ 2 = 3 := by rw [hqR, Real.sq_sqrt (by norm_num)]
  have hq2 : q ^ 2 = 3 := by exact_mod_cast hsq
  have hnum : (q.num : ℤ) ^ 2 = 3 * (q.den : ℤ) ^ 2 := by
    have h := congrArg (fun x : ℚ => x * (q.den : ℚ) ^ 2) hq2
    have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have : (q * (q.den : ℚ)) ^ 2 = 3 * (q.den : ℚ) ^ 2 := by linear_combination h
    rw [hmul] at this
    exact_mod_cast this
  have hnat : q.num.natAbs ^ 2 = 3 * q.den ^ 2 := by
    have : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((3 * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hnum
    exact_mod_cast this
  have h3p : Nat.Prime 3 := Nat.prime_three
  have hv := congrArg (fun n : ℕ => n.factorization 3) hnat
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (by norm_num) (pow_ne_zero 2 q.den_nz), Finsupp.add_apply,
    Nat.Prime.factorization h3p, Finsupp.single_eq_same,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv
  omega

theorem F_field_mem_real {x : ℂ} (hx : x ∈ F_field) : star x = x := by
  let S : Subfield ℂ :=
    { carrier := {z : ℂ | star z = z}
      mul_mem' := fun {a b} ha hb => by
        change star (a * b) = a * b
        rw [star_mul, mul_comm, ha, hb]
      one_mem' := by change star (1 : ℂ) = 1; exact star_one ℂ
      add_mem' := fun {a b} ha hb => by
        change star (a + b) = a + b
        rw [star_add, ha, hb]
      zero_mem' := by change star (0 : ℂ) = 0; exact star_zero ℂ
      neg_mem' := fun {a} ha => by
        change star (-a) = -a
        rw [star_neg, ha]
      inv_mem' := fun {a} ha => by
        change star a⁻¹ = a⁻¹
        rw [star_inv₀, ha] }
  have hle : F_field.toSubfield ≤ S := by
    rw [F_field, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    intro z hz
    rcases hz with ⟨q, rfl⟩ | hz
    · change star (q : ℂ) = (q : ℂ)
      exact map_ratCast (starRingEnd ℂ) q
    · simp only [Set.mem_singleton_iff] at hz
      subst hz
      change star ((Real.sqrt 3 : ℝ) : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ)
      exact Complex.conj_ofReal _
  exact hle hx

theorem F_field_finrank : Module.finrank ℚ F_field = 2 := by
  have hmon : (X ^ 2 - C (3 : ℚ)).Monic := monic_X_pow_sub_C 3 (by norm_num)
  have hroot : Polynomial.aeval ((Real.sqrt 3 : ℝ) : ℂ) (X ^ 2 - C (3 : ℚ)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    have hsq : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [hsq]
    norm_num
  have h_int : IsIntegral ℚ ((Real.sqrt 3 : ℝ) : ℂ) := ⟨X ^ 2 - C 3, hmon, hroot⟩
  have hirr : Irreducible (X ^ 2 - C (3 : ℚ)) := by
    refine monic_deg2_irreducible hmon Polynomial.natDegree_X_pow_sub_C ?_
    intro q hq
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq
    apply sqrt3_not_mem_rat
    have hqR : (q : ℝ) ^ 2 = 3 := by exact_mod_cast hq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hqR, Real.sq_sqrt (by norm_num)] :
        (q : ℝ) ^ 2 = Real.sqrt 3 ^ 2) with h | h
    · exact ⟨q, by exact_mod_cast h⟩
    · exact ⟨-q, by push_cast; exact_mod_cast (by linarith : -(q : ℝ) = Real.sqrt 3)⟩
  have hmin : minpoly ℚ ((Real.sqrt 3 : ℝ) : ℂ) = X ^ 2 - C 3 :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  rw [F_field, IntermediateField.adjoin.finrank h_int, hmin, Polynomial.natDegree_X_pow_sub_C]

private lemma K_over_F_eq_adjoin_I :
    K_over_F = IntermediateField.adjoin F_field ({Complex.I} : Set ℂ) := by
  apply le_antisymm
  · rw [K_over_F, IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst hz
    rw [zeta12_eq_sqrt3_I]
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ∈ IntermediateField.adjoin F_field ({Complex.I} : Set ℂ) :=
      IntermediateField.algebraMap_mem _ (⟨((Real.sqrt 3 : ℝ) : ℂ), sqrt3_mem_F⟩ : F_field)
    have hI : Complex.I ∈ IntermediateField.adjoin F_field ({Complex.I} : Set ℂ) :=
      IntermediateField.subset_adjoin F_field _ (Set.mem_singleton _)
    exact div_mem (add_mem hsq3 hI) (ofNat_mem _ 2)
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst hz
    exact I_mem_K

theorem K_over_F_finrank :
    Module.finrank F_field K_over_F = 2 ∧ Module.finrank ℚ K_over_F = 4 := by
  have hmon : (X ^ 2 + (1 : Polynomial F_field)).Monic := by
    simpa [sub_neg_eq_add] using (monic_X_pow_sub_C (-1 : F_field) (by norm_num))
  have hroot : Polynomial.aeval Complex.I (X ^ 2 + (1 : Polynomial F_field)) = 0 := by
    simp [Complex.I_sq]
  have hdeg : (X ^ 2 + (1 : Polynomial F_field)).natDegree = 2 := by
    simp
  have hirr : Irreducible (X ^ 2 + (1 : Polynomial F_field)) := by
    refine monic_deg2_irreducible hmon hdeg ?_
    intro x hx
    rw [eval_add, eval_pow, eval_X, eval_one] at hx
    have hxC : (x : ℂ) ^ 2 + 1 = 0 := by
      have := congrArg (algebraMap F_field ℂ) hx
      simpa using this
    have hreal : star (x : ℂ) = (x : ℂ) := F_field_mem_real x.prop
    have him : (x : ℂ).im = 0 := by
      have := congrArg Complex.im hreal
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hre : ((x : ℂ).re) ^ 2 + 1 = 0 := by
      have h1 := congrArg Complex.re hxC
      simp [sq, him] at h1
      linarith
    nlinarith [sq_nonneg (x : ℂ).re]
  have hmin : minpoly F_field Complex.I = X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  have h_int : IsIntegral F_field Complex.I := ⟨X ^ 2 + 1, hmon, hroot⟩
  have hKF : Module.finrank F_field K_over_F = 2 := by
    rw [K_over_F_eq_adjoin_I, IntermediateField.adjoin.finrank h_int, hmin, hdeg]
  have hKQ : Module.finrank ℚ K_over_F = 4 := by
    have ht := Module.finrank_mul_finrank ℚ F_field K_over_F
    rw [F_field_finrank, hKF] at ht
    omega
  exact ⟨hKF, hKQ⟩

/-! ### 3. Splitting Field, Galois Property, Totally Imaginary, and General Bounds `2 ≤ [E : F] ≤ 24` -/

private lemma X_pow_sub_eq_prod_linear {R : Type*} [Field R] [DecidableEq R]
    {ζ c : R} {n : ℕ} (hn : n ≠ 0) (hζn : ζ ^ n = 1)
    (hinj : Set.InjOn (fun j : ℕ => ζ ^ j * c) (Finset.range n : Set ℕ)) :
    (X ^ n - C (c ^ n) : Polynomial R) = ∏ j ∈ Finset.range n, (X - C (ζ ^ j * c)) := by
  let S := (Finset.range n).image (fun j : ℕ => ζ ^ j * c)
  have hcard : S.card = n := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hprod_eq : ∏ j ∈ Finset.range n, (X - C (ζ ^ j * c)) = ∏ r ∈ S, (X - C r) :=
    (Finset.prod_image (f := fun r => X - C r) hinj).symm
  rw [hprod_eq]
  have hdvd : (∏ r ∈ S, (X - C r)) ∣ (X ^ n - C (c ^ n)) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro r₁ _ r₂ _ hne; exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne
    · intro r hr
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C]
      rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      rw [mul_pow, ← pow_mul, mul_comm j n, pow_mul, hζn, one_pow, one_mul, sub_self]
  have hmon1 : (X ^ n - C (c ^ n)).Monic := monic_X_pow_sub_C _ hn
  have hmon2 : (∏ r ∈ S, (X - C r)).Monic := monic_prod_of_monic _ _ (fun r _ => monic_X_sub_C r)
  have hdeg1 : (X ^ n - C (c ^ n)).natDegree = n := natDegree_X_pow_sub_C
  have hdeg2 : (∏ r ∈ S, (X - C r)).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => monic_X_sub_C r)]
    simp [hcard]
  have hle : (X ^ n - C (c ^ n)).natDegree ≤ (∏ r ∈ S, (X - C r)).natDegree := by omega
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd hle

private lemma splits_finset_prod_X_sub_C {R : Type*} [Field R] {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (X - C (f i))).Splits := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C (f a)) ih

private lemma E_cover_isSplittingField (D U : ℕ) (σ : ℤ) (hD : 1 ≤ D) (hU : 1 ≤ U)
    (hσ : σ = 1 ∨ σ = -1) :
    Polynomial.IsSplittingField ℚ (E_cover D U σ) (coverPoly D U σ) := by
  classical
  let zE : E_cover D U σ := ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩
  let ζE : E_cover D U σ := ⟨zeta12, zeta12_mem_E_cover D U σ⟩
  have hζ12 : ζE ^ 12 = 1 := Subtype.ext (by simpa [ζE] using zeta12_pow_twelve_eq_one)
  have hz12 : zE ^ 12 = algebraMap ℚ (E_cover D U σ) (-(σ : ℚ) * (U : ℚ) / (D : ℚ)) := by
    apply Subtype.ext
    simpa [zE, Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_intCast, Rat.cast_natCast] using
      coverRoot_pow_twelve hD hU hσ
  have hroots_prod : ∀ (c : E_cover D U σ),
      (X ^ 12 - C (c ^ 12) : Polynomial (E_cover D U σ)) =
        ∏ j ∈ Finset.range 12, (X - C (ζE ^ j * c)) := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp [Finset.prod_const]
    · refine X_pow_sub_eq_prod_linear (by decide : 12 ≠ 0) hζ12 ?_
      intro a ha b hb hab
      have habC : zeta12 ^ a * (c : ℂ) = zeta12 ^ b * (c : ℂ) := congrArg Subtype.val hab
      have hcC : (c : ℂ) ≠ 0 := fun h => hc (Subtype.ext h)
      exact zeta12_pow_inj_lt12 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
        (mul_right_cancel₀ hcC habC)
  have hmap : (coverPoly D U σ).map (algebraMap ℚ (E_cover D U σ)) =
      (∏ j ∈ Finset.range 12, (X - C (ζE ^ j * zE))) *
      (∏ j ∈ Finset.range 12, (X - C (ζE ^ j * 1))) := by
    unfold coverPoly
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    have h1 : (X ^ 12 + C (algebraMap ℚ (E_cover D U σ) ((σ : ℚ) * (U : ℚ) / (D : ℚ)))) =
        X ^ 12 - C (zE ^ 12) := by
      rw [hz12]
      have hneg : -(algebraMap ℚ (E_cover D U σ) (-(σ : ℚ) * (U : ℚ) / (D : ℚ))) =
          algebraMap ℚ (E_cover D U σ) ((σ : ℚ) * (U : ℚ) / (D : ℚ)) := by
        rw [← map_neg]; congr 1; ring
      rw [← hneg, map_neg, ← sub_eq_add_neg]
    have h2 : (X ^ 12 - 1 : Polynomial (E_cover D U σ)) = X ^ 12 - C ((1 : E_cover D U σ) ^ 12) := by
      simp
    rw [h1, h2, hroots_prod zE, hroots_prod 1]
  have hsplits : ((coverPoly D U σ).map (algebraMap ℚ (E_cover D U σ))).Splits := by
    rw [hmap]
    exact Polynomial.Splits.mul
      (splits_finset_prod_X_sub_C _ _) (splits_finset_prod_X_sub_C _ _)
  have hP_ne : coverPoly D U σ ≠ 0 := by
    unfold coverPoly
    exact mul_ne_zero
      (by simpa [sub_neg_eq_add] using (monic_X_pow_sub_C
        (-((σ : ℚ) * (U : ℚ) / (D : ℚ))) (by norm_num)).ne_zero)
      (monic_X_pow_sub_C (1 : ℚ) (by norm_num)).ne_zero
  have hadj : Algebra.adjoin ℚ ((coverPoly D U σ).rootSet (E_cover D U σ)) = ⊤ := by
    have halg : ∀ x ∈ (coverPoly D U σ).rootSet (E_cover D U σ), IsAlgebraic ℚ x := by
      intro x hx
      exact ⟨coverPoly D U σ, hP_ne, (Polynomial.mem_rootSet_of_ne hP_ne).mp hx⟩
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    have htop : IntermediateField.adjoin ℚ ((coverPoly D U σ).rootSet (E_cover D U σ)) = ⊤ := by
      rw [eq_top_iff]
      have hζ_root : ζE ∈ (coverPoly D U σ).rootSet (E_cover D U σ) := by
        rw [Polynomial.mem_rootSet_of_ne hP_ne]
        simp [coverPoly, hζ12]
      have hz_root : zE ∈ (coverPoly D U σ).rootSet (E_cover D U σ) := by
        rw [Polynomial.mem_rootSet_of_ne hP_ne]
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap, eval_mul]
        have hmem : 0 ∈ Finset.range 12 := by decide
        have h0 : (∏ j ∈ Finset.range 12, (X - C (ζE ^ j * zE))).eval zE = 0 := by
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hmem (by simp)
        rw [h0, zero_mul]
      let L : IntermediateField ℚ (E_cover D U σ) :=
        IntermediateField.adjoin ℚ ((coverPoly D U σ).rootSet (E_cover D U σ))
      have hζ_L : ζE ∈ L := IntermediateField.subset_adjoin ℚ _ hζ_root
      have hz_L : zE ∈ L := IntermediateField.subset_adjoin ℚ _ hz_root
      have hsq3_E : ((Real.sqrt 3 : ℝ) : ℂ) ∈ E_cover D U σ :=
        IntermediateField.algebraMap_mem (E_cover D U σ)
          ⟨((Real.sqrt 3 : ℝ) : ℂ), IntermediateField.algebraMap_mem K_over_F
            ⟨((Real.sqrt 3 : ℝ) : ℂ), sqrt3_mem_F⟩⟩
      have hsq3_L : (⟨((Real.sqrt 3 : ℝ) : ℂ), hsq3_E⟩ : E_cover D U σ) ∈ L := by
        have hinv : ζE⁻¹ = ζE ^ 11 :=
          (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', hζ12])).symm
        have hsum : (⟨((Real.sqrt 3 : ℝ) : ℂ), hsq3_E⟩ : E_cover D U σ) = ζE + ζE ^ 11 := by
          apply Subtype.ext
          have : zeta12 ^ 11 = zeta12⁻¹ := by
            have := congrArg Subtype.val hinv
            simpa [ζE] using this.symm
          change ((Real.sqrt 3 : ℝ) : ℂ) = zeta12 + zeta12 ^ 11
          rw [this, zeta12_inv_eq_sqrt3_I, zeta12_eq_sqrt3_I]
          ring
        rw [hsum]
        exact add_mem hζ_L (pow_mem hζ_L 11)
      let S : Subfield ℂ :=
        { carrier := {w : ℂ | ∃ hw : w ∈ E_cover D U σ, (⟨w, hw⟩ : E_cover D U σ) ∈ L}
          mul_mem' := fun {_ _} ⟨h1, m1⟩ ⟨h2, m2⟩ => ⟨mul_mem h1 h2, mul_mem m1 m2⟩
          one_mem' := ⟨one_mem _, one_mem L⟩
          add_mem' := fun {_ _} ⟨h1, m1⟩ ⟨h2, m2⟩ => ⟨add_mem h1 h2, add_mem m1 m2⟩
          zero_mem' := ⟨zero_mem _, zero_mem L⟩
          neg_mem' := fun {_} ⟨h1, m1⟩ => ⟨neg_mem h1, neg_mem m1⟩
          inv_mem' := fun {_} ⟨h1, m1⟩ => ⟨inv_mem h1, inv_mem m1⟩ }
      have hF_le_S : F_field.toSubfield ≤ S := by
        rw [F_field, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        intro w hw
        rcases hw with ⟨q, rfl⟩ | hw
        · exact ⟨IntermediateField.algebraMap_mem (E_cover D U σ)
            (⟨(q : ℂ), IntermediateField.algebraMap_mem K_over_F
              (⟨(q : ℂ), algebraMap_mem F_field q⟩ : F_field)⟩ : K_over_F), L.algebraMap_mem q⟩
        · simp only [Set.mem_singleton_iff] at hw
          subst hw
          exact ⟨hsq3_E, hsq3_L⟩
      have hK_le_S : K_over_F.toSubfield ≤ S := by
        rw [K_over_F, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        intro w hw
        rcases hw with ⟨f, rfl⟩ | hw
        · exact hF_le_S f.prop
        · simp only [Set.mem_singleton_iff] at hw
          subst hw
          exact ⟨zeta12_mem_E_cover D U σ, hζ_L⟩
      have hE_le_S : (E_cover D U σ).toSubfield ≤ S := by
        rw [E_cover, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        intro w hw
        rcases hw with ⟨k, rfl⟩ | hw
        · exact hK_le_S k.prop
        · simp only [Set.mem_singleton_iff] at hw
          subst hw
          exact ⟨coverRoot_mem_E_cover D U σ, hz_L⟩
      intro x _
      rcases hE_le_S x.prop with ⟨_, hxL⟩
      exact hxL
    rw [htop]
    rfl
  exact ⟨hsplits, hadj⟩

theorem E_cover_galois_and_totally_imaginary (D U : ℕ) (σ : ℤ)
    (hD : 1 ≤ D) (hU : 1 ≤ U) (hσ : σ = 1 ∨ σ = -1) :
    FiniteDimensional ℚ (E_cover D U σ) ∧
    FiniteDimensional F_field (E_cover D U σ) ∧
    FiniteDimensional K_over_F (E_cover D U σ) ∧
    IsGalois ℚ (E_cover D U σ) ∧
    IsGalois F_field (E_cover D U σ) ∧
    IsGalois K_over_F (E_cover D U σ) ∧
    (∀ φ : E_cover D U σ →+* ℂ, ¬ Set.range φ ⊆ Set.range Complex.ofReal) ∧
    (2 ≤ Module.finrank F_field (E_cover D U σ) ∧
      Module.finrank F_field (E_cover D U σ) ≤ 24 ∧
      Even (Module.finrank F_field (E_cover D U σ))) := by
  have _ : Polynomial.IsSplittingField ℚ (E_cover D U σ) (coverPoly D U σ) :=
    E_cover_isSplittingField D U σ hD hU hσ
  have hfdQ : FiniteDimensional ℚ (E_cover D U σ) :=
    Polynomial.IsSplittingField.finiteDimensional (E_cover D U σ) (coverPoly D U σ)
  have hfdF : FiniteDimensional F_field (E_cover D U σ) :=
    FiniteDimensional.right ℚ F_field (E_cover D U σ)
  have hfdK : FiniteDimensional K_over_F (E_cover D U σ) :=
    FiniteDimensional.right F_field K_over_F (E_cover D U σ)
  have hnormQ : Normal ℚ (E_cover D U σ) :=
    Normal.of_isSplittingField (coverPoly D U σ)
  have hgalQ : IsGalois ℚ (E_cover D U σ) := ⟨⟩
  have hgalF : IsGalois F_field (E_cover D U σ) :=
    IsGalois.tower_top_of_isGalois ℚ F_field (E_cover D U σ)
  have hgalK : IsGalois K_over_F (E_cover D U σ) :=
    IsGalois.tower_top_of_isGalois F_field K_over_F (E_cover D U σ)
  have hti : ∀ φ : E_cover D U σ →+* ℂ, ¬ Set.range φ ⊆ Set.range Complex.ofReal := by
    intro φ hsub
    let iE : E_cover D U σ := ⟨Complex.I, I_mem_E_cover D U σ⟩
    have hi2 : iE ^ 2 = -1 := Subtype.ext (by simp [iE])
    rcases hsub ⟨iE, rfl⟩ with ⟨r, hr⟩
    have hsq : ((r : ℂ)) ^ 2 = -1 := by
      rw [hr, ← map_pow, hi2, map_neg, map_one]
    have hsqR : r ^ 2 = -1 := by exact_mod_cast hsq
    nlinarith [sq_nonneg r]
  have hz_int : IsIntegral K_over_F (coverRoot D U σ) := by
    refine ⟨X ^ 12 + C (algebraMap ℚ K_over_F ((σ : ℚ) * (U : ℚ) / (D : ℚ))),
      by simpa [sub_neg_eq_add] using (monic_X_pow_sub_C
        (-algebraMap ℚ K_over_F ((σ : ℚ) * (U : ℚ) / (D : ℚ))) (by norm_num)), ?_⟩
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
    have h12 := coverRoot_pow_twelve hD hU hσ
    have hcast : (algebraMap K_over_F ℂ) (algebraMap ℚ K_over_F ((σ : ℚ) * (U : ℚ) / (D : ℚ))) =
        (σ : ℂ) * (U : ℂ) / (D : ℂ) := by
      change (((σ : ℚ) * (U : ℚ) / (D : ℚ) : ℚ) : ℂ) = _
      push_cast; ring
    rw [h12, hcast]
    ring
  have hfin_KE_le : Module.finrank K_over_F (E_cover D U σ) ≤ 12 := by
    rw [E_cover, IntermediateField.adjoin.finrank hz_int]
    have hdvd : minpoly K_over_F (coverRoot D U σ) ∣
        (X ^ 12 + C (algebraMap ℚ K_over_F ((σ : ℚ) * (U : ℚ) / (D : ℚ)))) := by
      refine minpoly.dvd K_over_F (coverRoot D U σ) ?_
      rw [map_add, map_pow, aeval_X, aeval_C]
      have h12 := coverRoot_pow_twelve hD hU hσ
      have hcast : (algebraMap K_over_F ℂ) (algebraMap ℚ K_over_F ((σ : ℚ) * (U : ℚ) / (D : ℚ))) =
          (σ : ℂ) * (U : ℂ) / (D : ℂ) := by
        change (((σ : ℚ) * (U : ℚ) / (D : ℚ) : ℚ) : ℂ) = _
        push_cast; ring
      rw [h12, hcast]
      ring
    have hne : (X ^ 12 + C (algebraMap ℚ K_over_F ((σ : ℚ) * (U : ℚ) / (D : ℚ)))) ≠ 0 := by
      simpa [sub_neg_eq_add] using (monic_X_pow_sub_C
        (-algebraMap ℚ K_over_F ((σ : ℚ) * (U : ℚ) / (D : ℚ))) (by norm_num)).ne_zero
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hdeg12 : (X ^ 12 + C (algebraMap ℚ K_over_F ((σ : ℚ) * (U : ℚ) / (D : ℚ)))).natDegree = 12 := by
      simp
    omega
  have hfin_KE_pos : 1 ≤ Module.finrank K_over_F (E_cover D U σ) := by
    have : 0 < Module.finrank K_over_F (E_cover D U σ) := Module.finrank_pos
    omega
  have hmul : Module.finrank F_field (E_cover D U σ) =
      2 * Module.finrank K_over_F (E_cover D U σ) := by
    have ht := Module.finrank_mul_finrank F_field K_over_F (E_cover D U σ)
    rw [K_over_F_finrank.1] at ht
    omega
  refine ⟨hfdQ, hfdF, hfdK, hgalQ, hgalF, hgalK, hti, by omega, by omega,
    ⟨Module.finrank K_over_F (E_cover D U σ), by omega⟩⟩

/-! ### 4. Direct `p`-Adic Embedding Bridge to `LocalJetAndDefects` -/

/-- Transport of the cover equation `D * z₀^{12} = D - N` along any ring embedding `E →+* ℂ_[p]`
(supplying the `Z p` membership required by `LocalJetAndDefects.cover_local_data`). -/
theorem coverRoot_padic_embedding {D U N : ℕ} {σ : ℤ} (hD : 1 ≤ D) (hU : 1 ≤ U)
    (he : (σ = 1 ∧ N = D + U) ∨ (σ = -1 ∧ N + U = D))
    (p : ℕ) [Fact p.Prime] (ι : E_cover D U σ →+* ℂ_[p]) :
    (D : ℂ_[p]) * (ι ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩) ^ 12 =
      (D : ℂ_[p]) - (N : ℂ_[p]) := by
  have hσ : σ = 1 ∨ σ = -1 := by rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hE : (D : E_cover D U σ) * (⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩ : E_cover D U σ) ^ 12 =
      (D : E_cover D U σ) - (N : E_cover D U σ) := by
    apply Subtype.ext
    change (D : ℂ) * (coverRoot D U σ) ^ 12 = (D : ℂ) - (N : ℂ)
    rw [coverRoot_pow_twelve hD hU hσ]
    have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, hNU⟩
    · field_simp [hDC]; push_cast; ring
    · have hNU_C : (N : ℂ) + (U : ℂ) = (D : ℂ) := by exact_mod_cast hNU
      rw [show -(↑(-1 : ℤ) : ℂ) * (U : ℂ) / (D : ℂ) = (U : ℂ) / (D : ℂ) by push_cast; ring,
        mul_div_cancel₀ _ hDC]
      linear_combination hNU_C
  have h := congrArg ι hE
  simpa only [map_mul, map_pow, map_sub, map_natCast] using h

/-- Image of the global 12th root `ζ₁₂ ∈ K ⊆ E` under any `p`-adic embedding `ι : E →+* ℂ_[p]`
has exact order 12 and generates all 12th roots of unity in `ℂ_[p]`. -/
theorem zeta12_padic_embedding {D U : ℕ} {σ : ℤ}
    (p : ℕ) [Fact p.Prime] (ι : E_cover D U σ →+* ℂ_[p]) :
    let ζp : ℂ_[p] := ι ⟨zeta12, zeta12_mem_E_cover D U σ⟩
    ζp ^ 12 = 1 ∧ ζp ^ 6 = -1 ∧
    ∀ t : ℂ_[p], t ^ 12 = 1 → ∃ j : Fin 12, t = ζp ^ j.val := by
  classical
  let ζE : E_cover D U σ := ⟨zeta12, zeta12_mem_E_cover D U σ⟩
  let ζp : ℂ_[p] := ι ζE
  have hζ12E : ζE ^ 12 = 1 := Subtype.ext (by simpa [ζE] using zeta12_pow_twelve_eq_one)
  have hζ6E : ζE ^ 6 = -1 := Subtype.ext (by simpa [ζE] using zeta12_pow_six_eq_neg_one)
  have h12 : ζp ^ 12 = 1 := by simpa [ζp, map_pow] using congrArg ι hζ12E
  have h6 : ζp ^ 6 = -1 := by simpa [ζp, map_pow] using congrArg ι hζ6E
  refine ⟨h12, h6, ?_⟩
  intro t ht
  have hinj : Set.InjOn (fun j : ℕ => ζp ^ j) (Finset.range 12 : Set ℕ) := by
    intro a ha b hb hab
    have hE : ζE ^ a = ζE ^ b := ι.injective (by simpa [ζp, map_pow] using hab)
    have hC : zeta12 ^ a = zeta12 ^ b := congrArg Subtype.val hE
    exact zeta12_pow_inj_lt12 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hC
  have hX12 : (X ^ 12 - 1 : Polynomial ℂ_[p]) = ∏ j ∈ Finset.range 12, (X - C (ζp ^ j * 1)) := by
    have h1 : (X ^ 12 - 1 : Polynomial ℂ_[p]) = X ^ 12 - C ((1 : ℂ_[p]) ^ 12) := by simp
    rw [h1]
    refine X_pow_sub_eq_prod_linear (by decide : 12 ≠ 0) h12 ?_
    intro a ha b hb hab
    simpa [mul_one] using hinj ha hb (by simpa [mul_one] using hab)
  have heval : (∏ j ∈ Finset.range 12, (X - C (ζp ^ j * 1))).eval t = 0 := by
    rw [← hX12, eval_sub, eval_pow, eval_X, eval_one, ht, sub_self]
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
  rcases heval with ⟨j, hj, hj0⟩
  simp only [eval_sub, eval_X, eval_C, mul_one, sub_eq_zero] at hj0
  exact ⟨⟨j, Finset.mem_range.mp hj⟩, hj0⟩

/-! ### 5. Exact Degree `[E : K] = 12`, `[E : F] = 24` from a Simple Prime `p > 3` (Lemma 2.1(1)) -/

private lemma mul_K_basis (a1 b1 c1 d1 a2 b2 c2 d2 : ℚ) :
    ((a1 : ℂ) + (b1 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
      (c1 : ℂ) * Complex.I + (d1 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) *
    ((a2 : ℂ) + (b2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
      (c2 : ℂ) * Complex.I + (d2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) =
    ((a1 * a2 + 3 * b1 * b2 - c1 * c2 - 3 * d1 * d2 : ℚ) : ℂ) +
    ((a1 * b2 + b1 * a2 - c1 * d2 - d1 * c2 : ℚ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
    ((a1 * c2 + 3 * b1 * d2 + c1 * a2 + 3 * d1 * b2 : ℚ) : ℂ) * Complex.I +
    ((a1 * d2 + b1 * c2 + c1 * b2 + d1 * a2 : ℚ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
  have hsq3 : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  ring_nf
  rw [hsq3, hI2]
  ring

private lemma K_over_F_basis_decomp (x : ℂ) (hx : x ∈ K_over_F) :
    ∃ a b c d : ℚ,
      x = (a : ℂ) + (b : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
          (c : ℂ) * Complex.I + (d : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
  let S : Subfield ℂ :=
    { carrier := {z : ℂ | ∃ a b c d : ℚ,
        z = (a : ℂ) + (b : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
            (c : ℂ) * Complex.I + (d : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I}
      zero_mem' := ⟨0, 0, 0, 0, by simp⟩
      one_mem' := ⟨1, 0, 0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a1, b1, c1, d1, rfl⟩ ⟨a2, b2, c2, d2, rfl⟩
        exact ⟨a1 + a2, b1 + b2, c1 + c2, d1 + d2, by push_cast; ring⟩
      neg_mem' := by
        rintro _ ⟨a, b, c, d, rfl⟩
        exact ⟨-a, -b, -c, -d, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨a1, b1, c1, d1, rfl⟩ ⟨a2, b2, c2, d2, rfl⟩
        exact ⟨_, _, _, _, mul_K_basis a1 b1 c1 d1 a2 b2 c2 d2⟩
      inv_mem' := by
        rintro z ⟨a, b, c, d, rfl⟩
        by_cases h0 : (a : ℂ) + (b : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
            (c : ℂ) * Complex.I + (d : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I = 0
        · rw [h0, inv_zero]; exact ⟨0, 0, 0, 0, by simp⟩
        · let u : ℚ := a ^ 2 + 3 * b ^ 2 + c ^ 2 + 3 * d ^ 2
          let v : ℚ := 2 * (a * b + c * d)
          let N : ℚ := u ^ 2 - 3 * v ^ 2
          have hN_ne : N ≠ 0 := by
            intro hN0
            have hu_ne : u ≠ 0 ∨ v ≠ 0 := by
              by_contra hboth
              push Not at hboth
              have : a ^ 2 + 3 * b ^ 2 + c ^ 2 + 3 * d ^ 2 = 0 := hboth.1
              have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
              have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
              have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
              have hd0 : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
              apply h0; simp [ha0, hb0, hc0, hd0]
            have hv_ne : v ≠ 0 := by
              intro hv0
              have hu0 : u = 0 := by
                have : u ^ 2 - 3 * 0 ^ 2 = 0 := by simpa [N, hv0] using hN0
                nlinarith
              rcases hu_ne with h | h <;> contradiction
            apply sqrt3_not_mem_rat
            have hq2 : (u / v) ^ 2 = 3 := by
              field_simp [hv_ne]
              linarith [show u ^ 2 - 3 * v ^ 2 = 0 from hN0]
            have hqR : ((u / v : ℚ) : ℝ) ^ 2 = 3 := by exact_mod_cast hq2
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hqR, Real.sq_sqrt (by norm_num)] :
                ((u / v : ℚ) : ℝ) ^ 2 = Real.sqrt 3 ^ 2) with h | h
            · exact ⟨u / v, by exact_mod_cast h⟩
            · exact ⟨-(u / v), by push_cast; exact_mod_cast (by linarith : -((u / v : ℚ) : ℝ) = Real.sqrt 3)⟩
          let a' : ℚ := (a * u - 3 * b * v) / N
          let b' : ℚ := (b * u - a * v) / N
          let c' : ℚ := (-c * u + 3 * d * v) / N
          let d' : ℚ := (-d * u + c * v) / N
          refine ⟨a', b', c', d', ?_⟩
          refine (eq_inv_of_mul_eq_one_right ?_).symm
          rw [mul_K_basis]
          have h1 : a * a' + 3 * b * b' - c * c' - 3 * d * d' = 1 := by
            dsimp only [a', b', c', d']; field_simp [hN_ne]; dsimp only [N, u, v]; ring
          have h2 : a * b' + b * a' - c * d' - d * c' = 0 := by
            dsimp only [a', b', c', d']; field_simp [hN_ne]; dsimp only [u, v]; ring
          have h3 : a * c' + 3 * b * d' + c * a' + 3 * d * b' = 0 := by
            dsimp only [a', b', c', d']; field_simp [hN_ne]; dsimp only [u, v]; ring
          have h4 : a * d' + b * c' + c * b' + d * a' = 0 := by
            dsimp only [a', b', c', d']; field_simp [hN_ne]; dsimp only [u, v]; ring
          rw [h1, h2, h3, h4]
          simp }
  have hF_le : F_field.toSubfield ≤ S := by
    rw [F_field, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    intro z hz
    rcases hz with ⟨q, rfl⟩ | hz
    · exact ⟨q, 0, 0, 0, by simp⟩
    · simp only [Set.mem_singleton_iff] at hz; subst hz; exact ⟨0, 1, 0, 0, by simp⟩
  have hK_le : K_over_F.toSubfield ≤ S := by
    rw [K_over_F, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    intro z hz
    rcases hw : hz with ⟨f, rfl⟩ | hz
    · exact hF_le f.prop
    · simp only [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨0, 1 / 2, 1 / 2, 0, by rw [zeta12_eq_sqrt3_I]; push_cast; ring⟩
  exact hK_le hx

private lemma K_basis_linear_indep {a b c d : ℚ}
    (h : (a : ℂ) + (b : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
         (c : ℂ) * Complex.I + (d : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one] at hre him
  have hab : a = 0 ∧ b = 0 := by
    by_cases hb : b = 0
    · rw [hb, Rat.cast_zero, zero_mul, add_zero] at hre
      exact ⟨by exact_mod_cast hre, hb⟩
    · exfalso
      apply sqrt3_not_mem_rat
      refine ⟨-a / b, ?_⟩
      have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      have hsq : ((-a / b : ℚ) : ℝ) = Real.sqrt 3 := by
        push_cast; field_simp [hbR]; linarith
      exact_mod_cast hsq
  have hcd : c = 0 ∧ d = 0 := by
    by_cases hd : d = 0
    · rw [hd, Rat.cast_zero, zero_mul, add_zero] at him
      exact ⟨by exact_mod_cast him, hd⟩
    · exfalso
      apply sqrt3_not_mem_rat
      refine ⟨-c / d, ?_⟩
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
      have hsq : ((-c / d : ℚ) : ℝ) = Real.sqrt 3 := by
        push_cast; field_simp [hdR]; linarith
      exact_mod_cast hsq
  exact ⟨hab.1, hab.2, hcd.1, hcd.2⟩

private lemma K_norm_rat_of_pow {x : ℂ} (hx : x ∈ K_over_F) {k : ℕ} {q : ℚ}
    (hpow : x ^ k = (q : ℂ)) :
    ∃ r : ℚ, r ^ k = q ^ 4 := by
  rcases K_over_F_basis_decomp x hx with ⟨a, b, c, d, rfl⟩
  let e1 : ℂ := (a : ℂ) + (b : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
      (c : ℂ) * Complex.I + (d : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I
  let e2 : ℂ := (a : ℂ) + (b : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) -
      (c : ℂ) * Complex.I - (d : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I
  let e3 : ℂ := (a : ℂ) - (b : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
      (c : ℂ) * Complex.I - (d : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I
  let e4 : ℂ := (a : ℂ) - (b : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) -
      (c : ℂ) * Complex.I + (d : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I
  let r : ℚ := (a ^ 2 + 3 * b ^ 2 + c ^ 2 + 3 * d ^ 2) ^ 2 - 3 * (2 * (a * b + c * d)) ^ 2
  have hsq3 : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hprod : e1 * e2 * e3 * e4 = (r : ℂ) := by
    have h12 : e1 * e2 = ((a ^ 2 + 3 * b ^ 2 + c ^ 2 + 3 * d ^ 2 : ℚ) : ℂ) +
        ((2 * (a * b + c * d) : ℚ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) := by
      dsimp only [e1, e2]; push_cast; ring_nf; rw [hsq3, hI2]; ring
    have h34 : e3 * e4 = ((a ^ 2 + 3 * b ^ 2 + c ^ 2 + 3 * d ^ 2 : ℚ) : ℂ) -
        ((2 * (a * b + c * d) : ℚ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) := by
      dsimp only [e3, e4]; push_cast; ring_nf; rw [hsq3, hI2]; ring
    calc e1 * e2 * e3 * e4 = (e1 * e2) * (e3 * e4) := by ring
      _ = _ := by rw [h12, h34]; dsimp only [r]; push_cast; ring_nf; rw [hsq3]; ring
  have he2_pow : e2 ^ k = (q : ℂ) := by
    have hconj : star e1 = e2 := by
      dsimp only [e1, e2]
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ratCast]
      ring
    rw [← hconj, ← star_pow]
    have hpow' : e1 ^ k = (q : ℂ) := hpow
    rw [hpow']
    exact map_ratCast (starRingEnd ℂ) q
  have he3_pow : e3 ^ k = (q : ℂ) := by
    have hrec : ∀ m : ℕ, ∃ A B C D : ℚ,
        e1 ^ m = (A : ℂ) + (B : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
          (C : ℂ) * Complex.I + (D : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I ∧
        e3 ^ m = (A : ℂ) - (B : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
          (C : ℂ) * Complex.I - (D : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
      intro m
      induction m with
      | zero => exact ⟨1, 0, 0, 0, by simp, by simp⟩
      | succ m ih =>
        rcases ih with ⟨A, B, C, D, h1, h3⟩
        refine ⟨A * a + 3 * B * b - C * c - 3 * D * d,
          A * b + B * a - C * d - D * c,
          A * c + 3 * B * d + C * a + 3 * D * b,
          A * d + B * c + C * b + D * a, ?_, ?_⟩
        · rw [pow_succ, h1]; exact mul_K_basis A B C D a b c d
        · rw [pow_succ, h3]
          dsimp only [e3]
          push_cast; ring_nf; rw [hsq3, hI2]; ring
    rcases hrec k with ⟨A, B, C, D, h1, h3⟩
    have hdiff : ((A - q : ℚ) : ℂ) + (B : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
        (C : ℂ) * Complex.I + (D : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; linear_combination h1.symm.trans hpow
    obtain ⟨hAq, hB, hC, hD⟩ := K_basis_linear_indep hdiff
    have hA : A = q := sub_eq_zero.mp hAq
    rw [h3, hA, hB, hC, hD]; simp
  have he4_pow : e4 ^ k = (q : ℂ) := by
    have hconj : star e3 = e4 := by
      dsimp only [e3, e4]
      simp only [Complex.star_def, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
        map_ratCast]
      ring
    rw [← hconj, ← star_pow, he3_pow]
    exact map_ratCast (starRingEnd ℂ) q
  refine ⟨r, ?_⟩
  have hC : (r : ℂ) ^ k = (q : ℂ) ^ 4 := by
    rw [← hprod, mul_pow, mul_pow, mul_pow, show e1 ^ k = (q : ℂ) from hpow,
      he2_pow, he3_pow, he4_pow]
    ring
  exact_mod_cast hC

private lemma no_sqrt_simple_prime_in_K {D p : ℕ} {σ : ℤ}
    (hp : Nat.Prime p) (hp3 : 3 < p) (hvp : D.factorization p = 1) (hσ : σ = 1 ∨ σ = -1)
    {w : ℂ} (hw : w ∈ K_over_F) : w ^ 2 ≠ -(σ : ℂ) * (D : ℂ) := by
  intro hsq
  have _ : Fact p.Prime := ⟨hp⟩
  have hD_ne : D ≠ 0 := by
    intro h0; rw [h0, Nat.factorization_zero, Finsupp.zero_apply] at hvp; omega
  have hp_not3 : ¬ (p ∣ 3) := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have hvp3 : padicValRat p (3 : ℚ) = 0 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hp_not3]
    rfl
  have hvpD : padicValRat p (D : ℚ) = 1 := by
    rw [padicValRat.of_nat, ← Nat.factorization_def D hp, hvp]; rfl
  rcases K_over_F_basis_decomp w hw with ⟨a, b, c, d, rfl⟩
  have hsq_exp :
      ((a : ℂ) + (b : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
        (c : ℂ) * Complex.I + (d : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) ^ 2 =
      ((a ^ 2 + 3 * b ^ 2 - c ^ 2 - 3 * d ^ 2 : ℚ) : ℂ) +
      ((2 * (a * b - c * d) : ℚ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
      ((2 * (a * c + 3 * b * d) : ℚ) : ℂ) * Complex.I +
      ((2 * (a * d + b * c) : ℚ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    rw [sq, mul_K_basis]
    congr 1; congr 1; congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
    · congr 1; congr 1; push_cast; ring
  have hexp :
      ((a ^ 2 + 3 * b ^ 2 - c ^ 2 - 3 * d ^ 2 + (σ : ℚ) * (D : ℚ) : ℚ) : ℂ) +
      ((2 * (a * b - c * d) : ℚ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) +
      ((2 * (a * c + 3 * b * d) : ℚ) : ℂ) * Complex.I +
      ((2 * (a * d + b * c) : ℚ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I = 0 := by
    have hcomb := hsq_exp.symm.trans hsq
    push_cast at hcomb ⊢
    linear_combination hcomb
  obtain ⟨h1, h2, h3, h4⟩ := K_basis_linear_indep hexp
  have heven_rat : ∀ (k : ℚ) (q : ℚ), (k = 1 ∨ k = -1 ∨ k = 3 ∨ k = -3) →
      k * q ^ 2 = -(σ : ℚ) * (D : ℚ) → False := by
    intro k q hk heq
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, zero_pow (by norm_num), mul_zero] at heq
      have hDs : -(σ : ℚ) * (D : ℚ) ≠ 0 :=
        mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (by exact_mod_cast hD_ne)
      exact hDs heq.symm
    have hk_ne : k ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl <;> norm_num
    have hvpk : padicValRat p k = 0 := by
      rcases hk with rfl | rfl | rfl | rfl
      · exact padicValRat.one
      · rw [padicValRat.neg]; exact padicValRat.one
      · exact hvp3
      · rw [padicValRat.neg]; exact hvp3
    have hvp_lhs : padicValRat p (k * q ^ 2) = 2 * padicValRat p q := by
      rw [padicValRat.mul hk_ne (pow_ne_zero 2 hq_ne), hvpk, zero_add, padicValRat.pow q]
      push_cast; ring
    have hvp_rhs : padicValRat p (-(σ : ℚ) * (D : ℚ)) = 1 := by
      rcases hσ with rfl | rfl
      · simpa [padicValRat.neg] using hvpD
      · simpa using hvpD
    rw [heq] at hvp_lhs
    omega
  by_cases hd0 : d = 0
  · subst hd0
    have hab : a * b = 0 := by linarith
    have hac : a * c = 0 := by linarith
    have hbc : b * c = 0 := by linarith
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · exact heven_rat (-1) c (Or.inr (Or.inl rfl)) (by nlinarith)
      · have hc0 : c = 0 := (mul_eq_zero.mp hbc).resolve_left hb0
        exact heven_rat 3 b (Or.inr (Or.inr (Or.inl rfl))) (by nlinarith)
    · have hb0 : b = 0 := (mul_eq_zero.mp hab).resolve_left ha0
      have hc0 : c = 0 := (mul_eq_zero.mp hac).resolve_left ha0
      exact heven_rat 1 a (Or.inl rfl) (by nlinarith)
  · have h_ac : (a ^ 2 + c ^ 2) * d = 0 := by
      linear_combination (a / 2) * h4 - (c / 2) * h2
    have ha2c2 : a ^ 2 + c ^ 2 = 0 := (mul_eq_zero.mp h_ac).resolve_right hd0
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have hb0 : b = 0 := by
      have : b * d = 0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_right hd0
    exact heven_rat (-3) d (Or.inr (Or.inr (Or.inr rfl))) (by nlinarith)

theorem E_cover_finrank_eq_24_of_simple_prime (D p : ℕ) (σ : ℤ)
    (hD : 1 ≤ D) (hp : Nat.Prime p) (hp3 : 3 < p) (hvp : D.factorization p = 1)
    (hσ : σ = 1 ∨ σ = -1) :
    Module.finrank K_over_F (E_cover D 1 σ) = 12 ∧
    Module.finrank F_field (E_cover D 1 σ) = 24 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hD_ne : D ≠ 0 := by omega
  let z0 : ℂ := coverRoot D 1 σ
  let u0 : ℂ := z0⁻¹
  have hz0_ne : z0 ≠ 0 := coverRoot_ne_zero hD le_rfl
  have hu0_ne : u0 ≠ 0 := inv_ne_zero hz0_ne
  have hu0_12 : u0 ^ 12 = -(σ : ℂ) * (D : ℂ) := by
    dsimp only [u0, z0]
    rw [inv_pow, coverRoot_pow_twelve hD le_rfl hσ]
    have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD_ne
    rcases hσ with rfl | rfl <;> field_simp [hDC] <;> ring
  have hE_eq_u : E_cover D 1 σ = IntermediateField.adjoin K_over_F ({u0} : Set ℂ) := by
    apply le_antisymm
    · rw [E_cover, IntermediateField.adjoin_le_iff]
      intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw
      have : coverRoot D 1 σ = u0⁻¹ := (inv_inv z0).symm
      rw [this]
      exact inv_mem (IntermediateField.subset_adjoin K_over_F _ (Set.mem_singleton _))
    · rw [IntermediateField.adjoin_le_iff]
      intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw
      exact inv_mem (coverRoot_mem_E_cover D 1 σ)
  have hu_int : IsIntegral K_over_F u0 := by
    refine ⟨X ^ 12 + C (algebraMap ℚ K_over_F ((σ : ℚ) * (D : ℚ))),
      by simpa [sub_neg_eq_add] using (monic_X_pow_sub_C
        (-algebraMap ℚ K_over_F ((σ : ℚ) * (D : ℚ))) (by norm_num)), ?_⟩
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
    have hcast : (algebraMap K_over_F ℂ) (algebraMap ℚ K_over_F ((σ : ℚ) * (D : ℚ))) =
        (σ : ℂ) * (D : ℂ) := by
      change (((σ : ℚ) * (D : ℚ) : ℚ) : ℂ) = _; push_cast; ring
    rw [hu0_12, hcast]; ring
  let f : Polynomial K_over_F := minpoly K_over_F u0
  let d : ℕ := f.natDegree
  have hd_pos : 1 ≤ d := by
    have : 0 < f.natDegree := minpoly.natDegree_pos hu_int
    omega
  have hf_dvd : f ∣ (X ^ 12 + C (algebraMap ℚ K_over_F ((σ : ℚ) * (D : ℚ)))) := by
    refine minpoly.dvd K_over_F u0 ?_
    rw [map_add, map_pow, aeval_X, aeval_C]
    have hcast : (algebraMap K_over_F ℂ) (algebraMap ℚ K_over_F ((σ : ℚ) * (D : ℚ))) =
        (σ : ℂ) * (D : ℂ) := by
      change (((σ : ℚ) * (D : ℚ) : ℚ) : ℂ) = _; push_cast; ring
    rw [hu0_12, hcast]; ring
  have hf_map_dvd : f.map (algebraMap K_over_F ℂ) ∣ (X ^ 12 - C (u0 ^ 12)) := by
    have h1 := Polynomial.map_dvd (algebraMap K_over_F ℂ) hf_dvd
    have heq : (X ^ 12 + C (algebraMap ℚ K_over_F ((σ : ℚ) * (D : ℚ)))).map (algebraMap K_over_F ℂ) =
        X ^ 12 - C (u0 ^ 12) := by
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hu0_12]
      have hcast : (algebraMap K_over_F ℂ) (algebraMap ℚ K_over_F ((σ : ℚ) * (D : ℚ))) =
          (σ : ℂ) * (D : ℂ) := by
        change (((σ : ℚ) * (D : ℚ) : ℚ) : ℂ) = _; push_cast; ring
      rw [hcast, show -(σ : ℂ) * (D : ℂ) = -((σ : ℂ) * (D : ℂ)) by ring, map_neg, sub_neg_eq_add]
    rwa [heq] at h1
  have hX12_prod : (X ^ 12 - C (u0 ^ 12) : Polynomial ℂ) =
      ∏ j ∈ Finset.range 12, (X - C (zeta12 ^ j * u0)) := by
    refine X_pow_sub_eq_prod_linear (by decide : 12 ≠ 0) zeta12_pow_twelve_eq_one ?_
    intro a ha b hb hab
    exact zeta12_pow_inj_lt12 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
      (mul_right_cancel₀ hu0_ne hab)
  have hX12_splits : (X ^ 12 - C (u0 ^ 12) : Polynomial ℂ).Splits := by
    rw [hX12_prod]
    exact splits_finset_prod_X_sub_C _ _
  have hf_splits : (f.map (algebraMap K_over_F ℂ)).Splits :=
    Polynomial.Splits.of_dvd hX12_splits (monic_X_pow_sub_C (u0 ^ 12) (by norm_num)).ne_zero hf_map_dvd
  have hf_mon : (f.map (algebraMap K_over_F ℂ)).Monic := (minpoly.monic hu_int).map _
  have hf_prod : f.map (algebraMap K_over_F ℂ) =
      ((f.map (algebraMap K_over_F ℂ)).roots.map (fun r => X - C r)).prod := by
    simpa [hf_mon.leadingCoeff] using hf_splits.eq_prod_roots
  have hf_roots_card : (f.map (algebraMap K_over_F ℂ)).roots.card = d := by
    have hdeg := hf_splits.natDegree_eq_card_roots
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K_over_F ℂ).injective] at hdeg
    exact hdeg.symm
  have hu0d_mem : u0 ^ d ∈ K_over_F := by
    have heval0 : ((f.eval 0 : K_over_F) : ℂ) =
        ((f.map (algebraMap K_over_F ℂ)).roots.map (fun r => -r)).prod := by
      have h1 : ((f.eval 0 : K_over_F) : ℂ) = (f.map (algebraMap K_over_F ℂ)).eval 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.coeff_map]
        rfl
      rw [h1, hf_prod, Polynomial.eval_multiset_prod]
      simp
    have hroot_ratio : ∀ r ∈ (f.map (algebraMap K_over_F ℂ)).roots, (-r / u0) ∈ K_over_F := by
      intro r hr
      have hisr : (f.map (algebraMap K_over_F ℂ)).IsRoot r :=
        (Polynomial.mem_roots hf_mon.ne_zero).mp hr
      have hisr12 : (X ^ 12 - C (u0 ^ 12) : Polynomial ℂ).IsRoot r := by
        rcases hf_map_dvd with ⟨g, hg⟩
        rw [Polynomial.IsRoot.def, hg, eval_mul, hisr.eq_zero, zero_mul]
      rw [hX12_prod, Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hisr12
      rcases hisr12 with ⟨j, _, hj⟩
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
      have hdiv : -r / u0 = -(zeta12 ^ j) := by rw [hj]; field_simp [hu0_ne]
      rw [hdiv]
      exact neg_mem (pow_mem zeta12_mem_K j)
    have hprod_in_K : ((f.map (algebraMap K_over_F ℂ)).roots.map (fun r => -r / u0)).prod ∈ K_over_F := by
      refine K_over_F.toSubfield.multiset_prod_mem _ ?_
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
      exact hroot_ratio r hr
    have hprod_ne : ((f.map (algebraMap K_over_F ℂ)).roots.map (fun r => -r / u0)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero ?_
      intro h0
      rcases Multiset.mem_map.mp h0 with ⟨r, hr, hr0⟩
      have hisr : (f.map (algebraMap K_over_F ℂ)).IsRoot r :=
        (Polynomial.mem_roots hf_mon.ne_zero).mp hr
      have hisr12 : (X ^ 12 - C (u0 ^ 12) : Polynomial ℂ).IsRoot r := by
        rcases hf_map_dvd with ⟨g, hg⟩
        rw [Polynomial.IsRoot.def, hg, eval_mul, hisr.eq_zero, zero_mul]
      have hr0' : r = 0 := neg_eq_zero.mp ((div_eq_zero_iff.mp hr0).resolve_right hu0_ne)
      rw [hr0', Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C,
        zero_pow (by norm_num), zero_sub, neg_eq_zero] at hisr12
      exact pow_ne_zero 12 hu0_ne hisr12
    have hrel : ((f.eval 0 : K_over_F) : ℂ) =
        ((f.map (algebraMap K_over_F ℂ)).roots.map (fun r => -r / u0)).prod * u0 ^ d := by
      rw [heval0, ← hf_roots_card]
      have hmul : ((f.map (algebraMap K_over_F ℂ)).roots.map (fun r => -r / u0)).prod *
          ((f.map (algebraMap K_over_F ℂ)).roots.map (fun _ => u0)).prod =
          ((f.map (algebraMap K_over_F ℂ)).roots.map (fun r => -r)).prod := by
        clear hprod_in_K hprod_ne hroot_ratio
        induction (f.map (algebraMap K_over_F ℂ)).roots using Multiset.induction_on with
        | empty => simp
        | cons r s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          calc (-r / u0 * (s.map (fun r => -r / u0)).prod) * (u0 * (s.map (fun _ => u0)).prod)
              = (-r / u0 * u0) * ((s.map (fun r => -r / u0)).prod * (s.map (fun _ => u0)).prod) := by ring
            _ = -r * (s.map (fun r => -r)).prod := by rw [div_mul_cancel₀ _ hu0_ne, ih]
      simpa [Multiset.map_const', Multiset.prod_replicate] using hmul.symm
    have hdiv_eq : u0 ^ d = ((f.eval 0 : K_over_F) : ℂ) /
        ((f.map (algebraMap K_over_F ℂ)).roots.map (fun r => -r / u0)).prod := by
      rw [hrel, mul_div_cancel_left₀ _ hprod_ne]
    rw [hdiv_eq]
    exact div_mem (f.eval 0).prop hprod_in_K
  have hd_dvd_12 : d ∣ 12 := by
    let g := Nat.gcd d 12
    have hu0g : u0 ^ g ∈ K_over_F := by
      have hbez : (g : ℤ) = (d : ℤ) * Nat.gcdA d 12 + (12 : ℤ) * Nat.gcdB d 12 :=
        Nat.gcd_eq_gcd_ab d 12
      have hpow : u0 ^ (g : ℤ) = (u0 ^ d) ^ (Nat.gcdA d 12) * (u0 ^ 12) ^ (Nat.gcdB d 12) := by
        rw [hbez, zpow_add₀ hu0_ne, zpow_mul, zpow_mul, zpow_natCast]
        norm_cast
      have hu12K : u0 ^ 12 ∈ K_over_F := by
        rw [hu0_12]
        have : -(σ : ℂ) * (D : ℂ) = (((-(σ : ℚ) * (D : ℚ) : ℚ) : ℂ)) := by push_cast; ring
        rw [this]
        exact IntermediateField.algebraMap_mem K_over_F ⟨_, algebraMap_mem F_field _⟩
      rw [← zpow_natCast, hpow]
      exact mul_mem (zpow_mem hu0d_mem _) (zpow_mem hu12K _)
    let cK : K_over_F := ⟨u0 ^ g, hu0g⟩
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (by norm_num)
    have hdvd_g : f ∣ (X ^ g - C cK) := by
      refine minpoly.dvd K_over_F u0 ?_
      rw [map_sub, map_pow, aeval_X, aeval_C]
      change u0 ^ g - u0 ^ g = 0
      ring
    have hne_g : (X ^ g - C cK : Polynomial K_over_F) ≠ 0 :=
      (monic_X_pow_sub_C cK (by omega)).ne_zero
    have hd_le_g : d ≤ g := by
      have hle := Polynomial.natDegree_le_of_dvd hdvd_g hne_g
      rwa [Polynomial.natDegree_X_pow_sub_C] at hle
    have hg_le_d : g ≤ d := Nat.gcd_le_left 12 (by omega)
    have hdg : d = g := le_antisymm hd_le_g hg_le_d
    rw [hdg]
    exact Nat.gcd_dvd_right d 12
  have h12d_dvd_4 : (12 / d) ∣ 4 := by
    have hpow : (u0 ^ d) ^ (12 / d) = (((-(σ : ℚ) * (D : ℚ) : ℚ) : ℂ)) := by
      rw [← pow_mul, Nat.mul_div_cancel' hd_dvd_12, hu0_12]
      push_cast; ring
    obtain ⟨r, hr⟩ := K_norm_rat_of_pow hu0d_mem hpow
    have hr_ne : r ≠ 0 := by
      intro hr0
      have h12d_pos : 0 < 12 / d := Nat.div_pos (Nat.le_of_dvd (by norm_num) hd_dvd_12) (by omega)
      rw [hr0, zero_pow (by omega)] at hr
      have hD_q : (-(σ : ℚ) * (D : ℚ)) ^ 4 ≠ 0 :=
        pow_ne_zero 4 (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (by exact_mod_cast hD_ne))
      exact hD_q hr.symm
    have hvp_r : ((12 / d : ℕ) : ℤ) * padicValRat p r = 4 := by
      have h1 := congrArg (padicValRat p) hr
      rw [padicValRat.pow r, padicValRat.pow (-(σ : ℚ) * (D : ℚ))] at h1
      have hvpD : padicValRat p (-(σ : ℚ) * (D : ℚ)) = 1 := by
        have hD1 : padicValRat p (D : ℚ) = 1 := by
          rw [padicValRat.of_nat, ← Nat.factorization_def D hp, hvp]; rfl
        rcases hσ with rfl | rfl
        · simpa [padicValRat.neg] using hD1
        · simpa using hD1
      rw [hvpD] at h1
      simpa using h1
    have hdvdZ : ((12 / d : ℕ) : ℤ) ∣ (4 : ℤ) := ⟨padicValRat p r, hvp_r.symm⟩
    exact_mod_cast hdvdZ
  have hd_eq_12 : d = 12 := by
    by_contra hne12
    have hd_dvd_6 : d ∣ 6 := by
      have hd_le12 : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd_dvd_12
      interval_cases d <;>
        first
        | exact absurd hd_dvd_12 (by decide)
        | exact absurd h12d_dvd_4 (by decide)
        | exact absurd hne12 (by decide)
        | decide
    have hu06_mem : u0 ^ 6 ∈ K_over_F := by
      have : u0 ^ 6 = (u0 ^ d) ^ (6 / d) := by rw [← pow_mul, Nat.mul_div_cancel' hd_dvd_6]
      rw [this]
      exact pow_mem hu0d_mem _
    have hu06_sq : (u0 ^ 6) ^ 2 = -(σ : ℂ) * (D : ℂ) := by rw [← pow_mul]; exact hu0_12
    exact no_sqrt_simple_prime_in_K hp hp3 hvp hσ hu06_mem hu06_sq
  have hfr_KE : Module.finrank K_over_F (E_cover D 1 σ) = 12 := by
    rw [hE_eq_u, IntermediateField.adjoin.finrank hu_int]
    exact hd_eq_12
  have hfr_FE : Module.finrank F_field (E_cover D 1 σ) = 24 := by
    have ht := Module.finrank_mul_finrank F_field K_over_F (E_cover D 1 σ)
    rw [K_over_F_finrank.1, hfr_KE] at ht
    omega
  exact ⟨hfr_KE, hfr_FE⟩

/-! ### 6. Cover Field Existence Export (`exists_cover_galois_field`) -/

/-- Exact Galois cover field existence theorem exported to `DeriveSpectralCoverBounds`
and `EMWExternalInput`: constructs `E = ℚ(ζ₁₂, z)` with `2 ≤ k ≤ 24`, `[E : ℚ] = 2k`,
`IsPrimitiveRoot ζ 12`, `D z^{12} + σ U = 0`, uniform archimedean norm `(D/U)^{-1/12}` across all
complex embeddings, and uniform `p`-adic equation transport across all `p`-adic embeddings. -/
theorem exists_cover_galois_field
    (D U : ℕ) (hU : 0 < U) (hDU : U < D) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : FiniteDimensional ℚ E) (_ : IsGalois ℚ E)
      (ζ z : E) (k : ℕ),
      IsPrimitiveRoot ζ 12 ∧
      2 ≤ k ∧ k ≤ 24 ∧
      Module.finrank ℚ E = 2 * k ∧
      z ≠ 0 ∧
      (D : E) * z ^ 12 + (σ : E) * (U : E) = 0 ∧
      (∀ ι : E →+* ℂ, ‖ι z‖ = ((D : ℝ) / (U : ℝ)) ^ (-(1 : ℝ) / 12)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (ι : E →+* ℂ_[p]),
        (D : ℂ_[p]) * (ι z) ^ 12 = -((σ : ℂ_[p]) * (U : ℂ_[p]))) := by
  have hD : 1 ≤ D := by omega
  have hU1 : 1 ≤ U := by omega
  have hgal := E_cover_galois_and_totally_imaginary D U σ hD hU1 hσ
  have hfdQ : FiniteDimensional ℚ (E_cover D U σ) := hgal.1
  have hgalQ : IsGalois ℚ (E_cover D U σ) := hgal.2.2.2.1
  let ζE : E_cover D U σ := ⟨zeta12, zeta12_mem_E_cover D U σ⟩
  let zE : E_cover D U σ := ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩
  let k : ℕ := Module.finrank F_field (E_cover D U σ)
  have hprim : IsPrimitiveRoot ζE 12 := by
    refine ⟨Subtype.ext (by simpa [ζE] using zeta12_pow_twelve_eq_one), ?_⟩
    intro l hl
    have hlC : zeta12 ^ l = 1 := congrArg Subtype.val hl
    have hmod : zeta12 ^ (l % 12) = zeta12 ^ 0 := by
      have hdiv : l = 12 * (l / 12) + l % 12 := (Nat.div_add_mod l 12).symm
      rw [hdiv, pow_add, pow_mul, zeta12_pow_twelve_eq_one, one_pow, one_mul] at hlC
      simpa using hlC
    have hm0 : l % 12 = 0 := zeta12_pow_inj_lt12 (Nat.mod_lt l (by norm_num)) (by norm_num) hmod
    exact Nat.dvd_of_mod_eq_zero hm0
  have hfrQ : Module.finrank ℚ (E_cover D U σ) = 2 * k := by
    have ht := Module.finrank_mul_finrank ℚ F_field (E_cover D U σ)
    rw [F_field_finrank] at ht
    exact ht.symm
  have hz_ne : zE ≠ 0 := fun h => coverRoot_ne_zero hD hU1 (congrArg Subtype.val h)
  have heqE : (D : E_cover D U σ) * zE ^ 12 + (σ : E_cover D U σ) * (U : E_cover D U σ) = 0 := by
    apply Subtype.ext
    change (D : ℂ) * (coverRoot D U σ) ^ 12 + (σ : ℂ) * (U : ℂ) = 0
    rw [coverRoot_pow_twelve hD hU1 hσ]
    have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
    field_simp [hDC]
    ring
  have hCnorm : ∀ ι : E_cover D U σ →+* ℂ, ‖ι zE‖ = ((D : ℝ) / (U : ℝ)) ^ (-(1 : ℝ) / 12) := by
    intro ι
    have h1 := congrArg ι heqE
    simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, map_zero] at h1
    have h2 : (D : ℂ) * (ι zE) ^ 12 = -((σ : ℂ) * (U : ℂ)) := eq_neg_of_add_eq_zero_left h1
    have h3 := congrArg norm h2
    rw [norm_mul, norm_pow, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h3
    have hσ1 : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [hσ1, one_mul] at h3
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    have hDU_pos : (0 : ℝ) < (D : ℝ) / (U : ℝ) := by positivity
    have hpow12 : ‖ι zE‖ ^ 12 = (((D : ℝ) / (U : ℝ)) ^ (-(1 : ℝ) / 12)) ^ 12 := by
      have hr : (((D : ℝ) / (U : ℝ)) ^ (-(1 : ℝ) / 12)) ^ 12 = (U : ℝ) / (D : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hDU_pos)]
        have : -(1 : ℝ) / 12 * (12 : ℕ) = -1 := by norm_num
        rw [this, Real.rpow_neg_one]
        field_simp
      rw [hr]
      field_simp [ne_of_gt hD_pos]
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (le_of_lt hDU_pos) _) (by decide : 12 ≠ 0)).mp hpow12
  have hpadic : ∀ (p : ℕ) [Fact p.Prime] (ι : E_cover D U σ →+* ℂ_[p]),
      (D : ℂ_[p]) * (ι zE) ^ 12 = -((σ : ℂ_[p]) * (U : ℂ_[p])) := by
    intro p _ ι
    have h1 := congrArg ι heqE
    simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, map_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  exact ⟨E_cover D U σ, inferInstance, inferInstance, hfdQ, hgalQ, ζE, zE, k,
    hprim, hgal.2.2.2.2.2.2.2.1, hgal.2.2.2.2.2.2.2.2.1, hfrQ, hz_ne, heqE, hCnorm, hpadic⟩

end
end BrocardFactorial
