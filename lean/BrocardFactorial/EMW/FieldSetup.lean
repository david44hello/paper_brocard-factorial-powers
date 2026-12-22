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
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic

/-!
# Field Tower Setup for `ℚ ⊆ F = ℚ(ζ + ζ⁻¹) ⊆ K = ℚ(ζ) ⊆ E`

Establishes basic structural facts about the subfields `subF E ζ` and `subK E ζ` inside an
arbitrary finite Galois extension `E / ℚ` containing a primitive `12`-th root of unity `ζ`:
- `[subF E ζ : ℚ] = 2`, `[subK E ζ : subF E ζ] = 2`, `[E : subF E ζ] = k`;
- `subF E ζ` is a `NumberField` with absolute discriminant `|discr (subF E ζ)| = 12`;
- Every element of `traceRing ζ` is integral over `ℤ` and lies in `subF E ζ`;
- Existence of an automorphism `τ₀ ∈ Gal(E / subF E ζ)` sending `ζ ↦ ζ⁻¹`.
-/

@[expose] public section

namespace BrocardFactorial
namespace EMW

noncomputable section

open scoped NumberField
open Polynomial

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {ζ : E}

private lemma monic_deg2_irreducible {R : Type*} [Field R] {p : Polynomial R}
    (hmon : p.Monic) (hdeg : p.natDegree = 2) (hno : ∀ x : R, p.eval x ≠ 0) :
    Irreducible p := by
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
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

private lemma rat_sq_ne_three (q : ℚ) : q ^ 2 ≠ 3 := by
  intro hq2
  have hnum : (q.num : ℤ) ^ 2 = 3 * (q.den : ℤ) ^ 2 := by
    have h := congrArg (fun x : ℚ => x * (q.den : ℚ) ^ 2) hq2
    have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have : (q * (q.den : ℚ)) ^ 2 = 3 * (q.den : ℚ) ^ 2 := by linear_combination h
    rw [hmul] at this
    exact_mod_cast this
  have hnat : q.num.natAbs ^ 2 = 3 * q.den ^ 2 := by
    have : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((3 * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; exact hnum
    exact_mod_cast this
  have hv := congrArg (fun n : ℕ => n.factorization 3) hnat
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (by norm_num) (pow_ne_zero 2 q.den_nz), Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv
  omega

private lemma monic_quad {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (X ^ 2 - C b * X + C c : Polynomial R).Monic := by
  have h1 : (X ^ 2 - C b * X : Polynomial R).Monic := by
    refine (monic_X_pow 2).sub_of_left ?_
    calc (C b * X).degree ≤ (C b).degree + X.degree := degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
      _ < (X ^ 2 : Polynomial R).degree := by
          rw [degree_X_pow]; norm_num
  refine h1.add_of_left ?_
  have hdeg1 : (X ^ 2 - C b * X : Polynomial R).degree = 2 := by
    rw [degree_sub_eq_left_of_degree_lt]
    · exact degree_X_pow 2
    · calc (C b * X).degree ≤ (C b).degree + X.degree := degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
        _ < (X ^ 2 : Polynomial R).degree := by rw [degree_X_pow]; norm_num
  rw [hdeg1]
  exact lt_of_le_of_lt degree_C_le (by norm_num)

omit [IsGalois ℚ E] in
private lemma minpoly_trace (hζ : IsPrimitiveRoot ζ 12) :
    minpoly ℚ (ζ + ζ⁻¹) = X ^ 2 - C 3 := by
  have hmon : (X ^ 2 - C (3 : ℚ)).Monic := monic_X_pow_sub_C 3 (by norm_num)
  have hroot : Polynomial.aeval (ζ + ζ⁻¹) (X ^ 2 - C (3 : ℚ)) = 0 := by
    simp [(trace_and_det hζ).1]
  have hirr : Irreducible (X ^ 2 - C (3 : ℚ)) := by
    refine monic_deg2_irreducible hmon Polynomial.natDegree_X_pow_sub_C ?_
    intro q hq
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq
    exact rat_sq_ne_three q hq
  exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm

/-- `[subF E ζ : ℚ] = 2` for any primitive `12`-th root of unity `ζ ∈ E`. -/
theorem subF_finrank (hζ : IsPrimitiveRoot ζ 12) :
    Module.finrank ℚ (subF E ζ) = 2 := by
  have hint : IsIntegral ℚ (ζ + ζ⁻¹) :=
    ⟨X ^ 2 - C 3, monic_X_pow_sub_C 3 (by norm_num), by simp [(trace_and_det hζ).1]⟩
  rw [subF, IntermediateField.adjoin.finrank hint, minpoly_trace hζ, Polynomial.natDegree_X_pow_sub_C]

/-- `[E : subF E ζ] = k` whenever `[E : ℚ] = 2 * k`. -/
theorem finrank_over_subF (hζ : IsPrimitiveRoot ζ 12) {k : ℕ}
    (hfin : Module.finrank ℚ E = 2 * k) :
    Module.finrank (subF E ζ) E = k := by
  have ht := Module.finrank_mul_finrank ℚ (subF E ζ) E
  rw [subF_finrank hζ, hfin] at ht
  omega

/-- Every element of `traceRing ζ = ℤ[ζ + ζ⁻¹]` lies in `subF E ζ` and is integral over `ℤ`. -/
theorem traceRing_mem_subF_and_integral (hζ : IsPrimitiveRoot ζ 12) {x : E}
    (hx : x ∈ traceRing ζ) :
    x ∈ subF E ζ ∧ IsIntegral ℤ x := by
  unfold traceRing at hx
  induction hx using Subring.closure_induction with
  | mem a ha =>
    obtain rfl := Set.mem_singleton_iff.mp ha
    refine ⟨IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _), ?_⟩
    exact ⟨X ^ 2 - C 3, monic_X_pow_sub_C 3 (by norm_num),
      by simpa using sub_eq_zero.mpr (trace_and_det hζ).1⟩
  | zero => exact ⟨zero_mem _, isIntegral_zero⟩
  | one => exact ⟨one_mem _, isIntegral_one⟩
  | add _ _ _ _ ha hb => exact ⟨add_mem ha.1 hb.1, ha.2.add hb.2⟩
  | neg _ _ ha => exact ⟨neg_mem ha.1, ha.2.neg⟩
  | mul _ _ _ _ ha hb => exact ⟨mul_mem ha.1 hb.1, ha.2.mul hb.2⟩

private lemma subF_basis_decomp (hζ : IsPrimitiveRoot ζ 12) (x : subF E ζ) :
    ∃ a b : ℚ, x = (a : subF E ζ) + (b : subF E ζ) *
      ⟨ζ + ζ⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ := by
  let wF : subF E ζ := ⟨ζ + ζ⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  let S : Subfield E :=
    { carrier := {y : E | ∃ a b : ℚ, y = (a : E) + (b : E) * (ζ + ζ⁻¹)}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
      neg_mem' := by
        rintro _ ⟨a, b, rfl⟩
        exact ⟨-a, -b, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ + 3 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
        have hsq : (ζ + ζ⁻¹) ^ 2 = 3 := (trace_and_det hζ).1
        push_cast
        linear_combination (b₁ : E) * (b₂ : E) * hsq
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        by_cases h0 : (a : E) + (b : E) * (ζ + ζ⁻¹) = 0
        · rw [h0, inv_zero]; exact ⟨0, 0, by simp⟩
        · have hd_ne : a ^ 2 - 3 * b ^ 2 ≠ 0 := by
            intro hd
            by_cases hb0 : b = 0
            · have ha0 : a = 0 := by nlinarith
              apply h0; simp [ha0, hb0]
            · apply rat_sq_ne_three (a / b)
              field_simp [hb0]
              linarith
          refine ⟨a / (a ^ 2 - 3 * b ^ 2), -b / (a ^ 2 - 3 * b ^ 2), ?_⟩
          refine (eq_inv_of_mul_eq_one_right ?_).symm
          have hsq : (ζ + ζ⁻¹) ^ 2 = 3 := (trace_and_det hζ).1
          have hdE : ((a ^ 2 - 3 * b ^ 2 : ℚ) : E) ≠ 0 := by exact_mod_cast hd_ne
          have hnum : ((a : E) + (b : E) * (ζ + ζ⁻¹)) * ((a : E) - (b : E) * (ζ + ζ⁻¹)) =
              ((a ^ 2 - 3 * b ^ 2 : ℚ) : E) := by
            push_cast
            linear_combination -((b : E) ^ 2) * hsq
          have hrhs : ((a / (a ^ 2 - 3 * b ^ 2) : ℚ) : E) +
              ((-b / (a ^ 2 - 3 * b ^ 2) : ℚ) : E) * (ζ + ζ⁻¹) =
              ((a : E) - (b : E) * (ζ + ζ⁻¹)) / ((a ^ 2 - 3 * b ^ 2 : ℚ) : E) := by
            push_cast; ring
          rw [hrhs, ← mul_div_assoc, hnum, div_self hdE] }
  have hle : (subF E ζ).toSubfield ≤ S := by
    rw [subF, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    intro y hy
    rcases hy with ⟨q, rfl⟩ | hy
    · exact ⟨q, 0, by simp⟩
    · simp only [Set.mem_singleton_iff] at hy; subst hy
      exact ⟨0, 1, by simp⟩
  obtain ⟨a, b, hab⟩ := hle x.prop
  exact ⟨a, b, Subtype.ext (by simpa [wF] using hab)⟩

private lemma subF_basis_linindep (hζ : IsPrimitiveRoot ζ 12) {a b : ℚ}
    (h : (a : subF E ζ) + (b : subF E ζ) *
      ⟨ζ + ζ⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ = 0) :
    a = 0 ∧ b = 0 := by
  have hE : (a : E) + (b : E) * (ζ + ζ⁻¹) = 0 := congrArg Subtype.val h
  by_cases hb : b = 0
  · rw [hb, Rat.cast_zero, zero_mul, add_zero] at hE
    exact ⟨by exact_mod_cast hE, hb⟩
  · exfalso
    have hbE : (b : E) ≠ 0 := by exact_mod_cast hb
    have hw : ζ + ζ⁻¹ = ((-a / b : ℚ) : E) := by
      apply mul_left_cancel₀ hbE
      push_cast
      rw [mul_div_cancel₀ _ hbE]
      linear_combination hE
    have hsq : (((-a / b : ℚ) ^ 2 : ℚ) : E) = (3 : E) := by
      rw [Rat.cast_pow, ← hw, (trace_and_det hζ).1]
    exact rat_sq_ne_three (-a / b) (by exact_mod_cast hsq)

private lemma subF_real_hom (hζ : IsPrimitiveRoot ζ 12) :
    ∃ φ : subF E ζ →+* ℝ,
      φ ⟨ζ + ζ⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ = Real.sqrt 3 := by
  have hint : IsIntegral ℚ (ζ + ζ⁻¹) :=
    ⟨X ^ 2 - C 3, monic_X_pow_sub_C 3 (by norm_num), by simp [(trace_and_det hζ).1]⟩
  let pb := IntermediateField.adjoin.powerBasis hint
  have hmin_pb : minpoly ℚ pb.gen = X ^ 2 - C 3 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_eq]
    change minpoly ℚ (ζ + ζ⁻¹) = X ^ 2 - C 3
    exact minpoly_trace hζ
  have hroot : Polynomial.aeval (Real.sqrt 3) (minpoly ℚ pb.gen) = 0 := by
    rw [hmin_pb]
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let φ : subF E ζ →ₐ[ℚ] ℝ := pb.lift (Real.sqrt 3) hroot
  refine ⟨φ.toRingHom, ?_⟩
  exact pb.lift_gen (Real.sqrt 3) hroot

/-- The absolute discriminant of `subF E ζ ≅ ℚ(√3)` equals `12`, so `2 D_F = log 12`. -/
theorem abs_discr_subF (hζ : IsPrimitiveRoot ζ 12) :
    |(NumberField.discr (subF E ζ) : ℝ)| = 12 := by
  let F := subF E ζ
  let wF : F := ⟨ζ + ζ⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hwF2 : wF ^ 2 = 3 := Subtype.ext (by change (ζ + ζ⁻¹) ^ 2 = 3; exact (trace_and_det hζ).1)
  have hwF_int : IsIntegral ℤ wF :=
    ⟨X ^ 2 - C 3, monic_X_pow_sub_C 3 (by norm_num), by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C]
      simp [hwF2]⟩
  let wO : 𝓞 F := ⟨wF, hwF_int⟩
  have hmem_int : ∀ x : 𝓞 F, ∃ m n : ℤ, (x : F) = (m : F) + (n : F) * wF := by
    intro x
    obtain ⟨a, b, hx⟩ := subF_basis_decomp hζ (x : F)
    by_cases hb : b = 0
    · rw [hb, Rat.cast_zero, zero_mul, add_zero] at hx
      have hmin_a : minpoly ℚ (x : F) = X - C a := by
        have hmon : (X - C a : Polynomial ℚ).Monic := monic_X_sub_C a
        have hirr : Irreducible (X - C a : Polynomial ℚ) := irreducible_X_sub_C a
        have hrt : Polynomial.aeval (x : F) (X - C a) = 0 := by simp [hx]
        exact (minpoly.eq_of_irreducible_of_monic hirr hrt hmon).symm
      have hmin_int : (X - C a : Polynomial ℚ) = (minpoly ℤ (x : F)).map (algebraMap ℤ ℚ) := by
        rw [← hmin_a]; exact minpoly.isIntegrallyClosed_eq_field_fractions' ℚ x.prop
      let m : ℤ := -(minpoly ℤ (x : F)).coeff 0
      have hm_eq : (m : ℚ) = a := by
        have hc0 := congrArg (fun f => f.coeff 0) hmin_int
        rw [Polynomial.coeff_map] at hc0
        simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at hc0
        dsimp only [m]; push_cast
        linarith [show ((minpoly ℤ (x : F)).coeff 0 : ℚ) = -a from hc0.symm]
      refine ⟨m, 0, ?_⟩
      rw [hx, ← hm_eq]
      simp
    · let p : Polynomial ℚ := X ^ 2 - C (2 * a) * X + C (a ^ 2 - 3 * b ^ 2)
      have hp_mon : p.Monic := monic_quad (2 * a) (a ^ 2 - 3 * b ^ 2)
      have hp_deg : p.natDegree = 2 := by dsimp only [p]; compute_degree!
      have hp_root : Polynomial.aeval (x : F) p = 0 := by
        dsimp only [p]
        rw [hx]
        simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
        push_cast
        change ((a : F) + (b : F) * wF) ^ 2 - (2 * (a : F)) * ((a : F) + (b : F) * wF) +
            ((a : F) ^ 2 - 3 * (b : F) ^ 2) = 0
        linear_combination ((b : F) ^ 2) * hwF2
      have hp_irr : Irreducible p := by
        refine monic_deg2_irreducible hp_mon hp_deg ?_
        intro q hq
        dsimp only [p] at hq
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hq
        apply rat_sq_ne_three ((q - a) / b)
        field_simp [hb]
        linarith
      have hmin : minpoly ℚ (x : F) = p :=
        (minpoly.eq_of_irreducible_of_monic hp_irr hp_root hp_mon).symm
      have hmin_int : p = (minpoly ℤ (x : F)).map (algebraMap ℤ ℚ) := by
        rw [← hmin]; exact minpoly.isIntegrallyClosed_eq_field_fractions' ℚ x.prop
      let m : ℤ := -(minpoly ℤ (x : F)).coeff 1
      let k : ℤ := (minpoly ℤ (x : F)).coeff 0
      have hm_eq : (m : ℚ) = 2 * a := by
        have hc1 := congrArg (fun f => f.coeff 1) hmin_int
        rw [Polynomial.coeff_map] at hc1
        have hp1 : p.coeff 1 = -(2 * a) := by
          dsimp only [p]
          simp only [coeff_add, coeff_sub, coeff_mul_X, coeff_X_pow, coeff_C]
          norm_num
        rw [hp1] at hc1
        dsimp only [m]; push_cast
        linarith [show ((minpoly ℤ (x : F)).coeff 1 : ℚ) = -(2 * a) from hc1.symm]
      have hk_eq : (k : ℚ) = a ^ 2 - 3 * b ^ 2 := by
        have hc0 := congrArg (fun f => f.coeff 0) hmin_int
        rw [Polynomial.coeff_map] at hc0
        have hp0 : p.coeff 0 = a ^ 2 - 3 * b ^ 2 := by
          dsimp only [p]
          simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C]
          norm_num
        rw [hp0] at hc0
        exact hc0.symm
      have h2b_sq : 3 * (2 * b) ^ 2 = ((m ^ 2 - 4 * k : ℤ) : ℚ) := by
        push_cast
        rw [hm_eq, hk_eq]
        ring
      have h2b_den1 : (2 * b).den = 1 := by
        set r := 2 * b
        have hnum : 3 * (r.num : ℤ) ^ 2 = (m ^ 2 - 4 * k) * (r.den : ℤ) ^ 2 := by
          have h := congrArg (fun y : ℚ => y * (r.den : ℚ) ^ 2) h2b_sq
          have hmul : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
          have : 3 * (r * (r.den : ℚ)) ^ 2 = ((m ^ 2 - 4 * k : ℤ) : ℚ) * (r.den : ℚ) ^ 2 := by
            linear_combination h
          rw [hmul] at this
          exact_mod_cast this
        have hdvd_int : (r.den : ℤ) ^ 2 ∣ 3 * (r.num : ℤ) ^ 2 := ⟨m ^ 2 - 4 * k, by linarith⟩
        have hdvd_nat : r.den ^ 2 ∣ 3 * r.num.natAbs ^ 2 := by
          have : ((r.den ^ 2 : ℕ) : ℤ) ∣ ((3 * r.num.natAbs ^ 2 : ℕ) : ℤ) := by
            push_cast; rw [sq_abs]; exact hdvd_int
          exact_mod_cast this
        have hcop : Nat.Coprime (r.den ^ 2) (r.num.natAbs ^ 2) := (r.reduced.symm).pow 2 2
        have hdvd3 : r.den ^ 2 ∣ 3 := hcop.dvd_of_dvd_mul_right hdvd_nat
        have hle3 : r.den ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) hdvd3
        have hpos : 0 < r.den := r.pos
        nlinarith
      let n : ℤ := (2 * b).num
      have hn_eq : (n : ℚ) = 2 * b := by
        have := Rat.mul_den_eq_num (2 * b)
        rw [h2b_den1, Nat.cast_one, mul_one] at this
        exact this.symm
      have hmod4 : m ^ 2 - 3 * n ^ 2 = 4 * k := by
        have : ((m ^ 2 - 3 * n ^ 2 : ℤ) : ℚ) = ((4 * k : ℤ) : ℚ) := by
          push_cast; rw [hm_eq, hn_eq]; linarith
        exact_mod_cast this
      have hmn_even : m % 2 = 0 ∧ n % 2 = 0 := by
        have hm01 : m % 2 = 0 ∨ m % 2 = 1 := by omega
        have hn01 : n % 2 = 0 ∨ n % 2 = 1 := by omega
        have hm_dec : m = 2 * (m / 2) + m % 2 := by omega
        have hn_dec : n = 2 * (n / 2) + n % 2 := by omega
        rcases hm01 with h1 | h1 <;> rcases hn01 with h2 | h2
        · exact ⟨h1, h2⟩
        · exfalso
          have : (2 * (m / 2)) ^ 2 - 3 * (2 * (n / 2) + 1) ^ 2 =
              4 * ((m / 2) ^ 2 - 3 * (n / 2) ^ 2 - 3 * (n / 2) - 1) + 1 := by ring
          have hm' : m = 2 * (m / 2) := by omega
          have hn' : n = 2 * (n / 2) + 1 := by omega
          rw [hm', hn'] at hmod4
          omega
        · exfalso
          have : (2 * (m / 2) + 1) ^ 2 - 3 * (2 * (n / 2)) ^ 2 =
              4 * ((m / 2) ^ 2 + (m / 2) - 3 * (n / 2) ^ 2) + 1 := by ring
          have hm' : m = 2 * (m / 2) + 1 := by omega
          have hn' : n = 2 * (n / 2) := by omega
          rw [hm', hn'] at hmod4
          omega
        · exfalso
          have : (2 * (m / 2) + 1) ^ 2 - 3 * (2 * (n / 2) + 1) ^ 2 =
              4 * ((m / 2) ^ 2 + (m / 2) - 3 * (n / 2) ^ 2 - 3 * (n / 2) - 1) + 2 := by ring
          have hm' : m = 2 * (m / 2) + 1 := by omega
          have hn' : n = 2 * (n / 2) + 1 := by omega
          rw [hm', hn'] at hmod4
          omega
      refine ⟨m / 2, n / 2, ?_⟩
      have ha_eq : a = ((m / 2 : ℤ) : ℚ) := by
        have hm2 : (m : ℚ) = 2 * ((m / 2 : ℤ) : ℚ) := by
          exact_mod_cast (show m = 2 * (m / 2) by omega)
        linarith
      have hb_eq : b = ((n / 2 : ℤ) : ℚ) := by
        have hn2 : (n : ℚ) = 2 * ((n / 2 : ℤ) : ℚ) := by
          exact_mod_cast (show n = 2 * (n / 2) by omega)
        linarith
      rw [hx, ha_eq, hb_eq]
      change (((m / 2 : ℤ) : ℚ) : F) + (((n / 2 : ℤ) : ℚ) : F) * wF = _
      push_cast; rfl
  -- Construct `bO : Module.Basis (Fin 2) ℤ (𝓞 F)` via linear equivalence with `Fin 2 → ℤ`
  let f_lin : (Fin 2 → ℤ) →ₗ[ℤ] 𝓞 F :=
    { toFun := fun v => v 0 • (1 : 𝓞 F) + v 1 • wO
      map_add' := fun u v => by simp [add_smul]; abel
      map_smul' := fun r v => by simp [smul_add, mul_smul] }
  have hval_lin : ∀ v : Fin 2 → ℤ,
      ((f_lin v : 𝓞 F) : F) = ((v 0 : ℤ) : F) + ((v 1 : ℤ) : F) * wF := by
    intro v
    change algebraMap (𝓞 F) F (v 0 • (1 : 𝓞 F) + v 1 • wO) = _
    rw [map_add, map_zsmul, map_zsmul, map_one, zsmul_eq_mul, zsmul_eq_mul, mul_one]
    rfl
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] 𝓞 F :=
    LinearEquiv.ofBijective f_lin
      ⟨by
        intro u v huv
        have hval' : ((u 0 : ℤ) : F) + ((u 1 : ℤ) : F) * wF =
            ((v 0 : ℤ) : F) + ((v 1 : ℤ) : F) * wF := by
          rw [← hval_lin u, ← hval_lin v, huv]
        have hF : (((u 0 - v 0 : ℤ) : ℚ) : F) + (((u 1 - v 1 : ℤ) : ℚ) : F) * wF = 0 := by
          push_cast; linear_combination hval'
        have hlin := subF_basis_linindep hζ hF
        ext i
        fin_cases i
        · have : u 0 - v 0 = 0 := by exact_mod_cast hlin.1
          change u 0 = v 0; omega
        · have : u 1 - v 1 = 0 := by exact_mod_cast hlin.2
          change u 1 = v 1; omega,
       by
        intro x
        obtain ⟨m, n, hmn⟩ := hmem_int x
        refine ⟨![m, n], Subtype.ext ?_⟩
        change ((f_lin ![m, n] : 𝓞 F) : F) = (x : F)
        rw [hval_lin, hmn]
        simp⟩
  let bO : Module.Basis (Fin 2) ℤ (𝓞 F) := Module.Basis.ofEquivFun e.symm
  have hbO_eq : ∀ i : Fin 2, bO i = e (Pi.single i 1) := by
    intro i
    apply e.symm.injective
    have h1 : e.symm (bO i) = bO.equivFun (bO i) := rfl
    rw [h1, LinearEquiv.symm_apply_apply]
    ext j
    rw [bO.equivFun_self]
    simp [Pi.single_apply, eq_comm]
  have hbO0 : bO 0 = 1 := by
    rw [hbO_eq 0]
    change f_lin (Pi.single 0 1) = 1
    simp [f_lin]
  have hbO1 : bO 1 = wO := by
    rw [hbO_eq 1]
    change f_lin (Pi.single 1 1) = wO
    simp [f_lin]
  have htr1 : Algebra.trace ℤ (𝓞 F) (1 : 𝓞 F) = 2 := by
    rw [Algebra.trace_eq_matrix_trace bO]
    have h0 : (Algebra.leftMulMatrix bO (1 : 𝓞 F)) 0 0 = 1 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, one_mul, bO.repr_self]; simp
    have h1 : (Algebra.leftMulMatrix bO (1 : 𝓞 F)) 1 1 = 1 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, one_mul, bO.repr_self]; simp
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, h0, h1]
    norm_num
  have hwO2 : wO * wO = (3 : ℤ) • (1 : 𝓞 F) := by
    apply Subtype.ext
    change algebraMap (𝓞 F) F (wO * wO) = algebraMap (𝓞 F) F ((3 : ℤ) • (1 : 𝓞 F))
    rw [map_mul, map_zsmul, map_one, zsmul_eq_mul, mul_one]
    change wF * wF = ((3 : ℤ) : F)
    rw [← sq, hwF2]
    norm_num
  have htrw : Algebra.trace ℤ (𝓞 F) wO = 0 := by
    rw [Algebra.trace_eq_matrix_trace bO]
    have h0 : (Algebra.leftMulMatrix bO wO) 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hbO0, mul_one, ← hbO1, bO.repr_self]
      simp
    have h1 : (Algebra.leftMulMatrix bO wO) 1 1 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hbO1, hwO2, map_zsmul, ← hbO0, bO.repr_self]
      simp
    simp [Matrix.trace, Fin.sum_univ_two, h0, h1]
  have htrw2 : Algebra.trace ℤ (𝓞 F) (wO * wO) = 6 := by
    rw [hwO2, map_zsmul, htr1]
    norm_num
  have hdiscr : NumberField.discr F = 12 := by
    rw [← NumberField.discr_eq_discr F bO, Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hbO0, hbO1,
      one_mul, mul_one, htr1, htrw, htrw2]
    norm_num
  change |(NumberField.discr F : ℝ)| = 12
  rw [hdiscr]
  norm_num

/-- Existence of an automorphism `τ₀ ∈ Gal(E / subF E ζ)` sending `ζ` to `ζ⁻¹`. -/
theorem exists_aut_conj_zeta (hζ : IsPrimitiveRoot ζ 12) :
    ∃ τ₀ : E ≃ₐ[subF E ζ] E, τ₀ ζ = ζ⁻¹ := by
  let F := subF E ζ
  let wF : F := ⟨ζ + ζ⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by decide)
  have hζ_not_F : ζ ∉ F := by
    intro hmem
    obtain ⟨φ, _⟩ := subF_real_hom (E := E) hζ
    let dF : F := ⟨ζ⁻¹ - ζ, sub_mem (inv_mem hmem) hmem⟩
    have hd2 : dF ^ 2 = -1 := Subtype.ext (by simpa [dF] using (trace_and_det hζ).2)
    have hR : (φ dF) ^ 2 = -1 := by
      rw [← map_pow, hd2, map_neg, map_one]
    nlinarith [sq_nonneg (φ dF)]
  let q : Polynomial F := X ^ 2 - C wF * X + C 1
  have hq_mon : q.Monic := monic_quad wF 1
  have hq_deg : q.natDegree = 2 := by dsimp only [q]; compute_degree!
  have hq_root1 : Polynomial.aeval ζ q = 0 := by
    dsimp only [q]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C]
    change ζ ^ 2 - (ζ + ζ⁻¹) * ζ + 1 = 0
    linear_combination -(mul_inv_cancel₀ hζ_ne)
  have hq_root2 : Polynomial.aeval ζ⁻¹ q = 0 := by
    dsimp only [q]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C]
    change (ζ⁻¹) ^ 2 - (ζ + ζ⁻¹) * ζ⁻¹ + 1 = 0
    linear_combination -(mul_inv_cancel₀ hζ_ne)
  have hq_irr : Irreducible q := by
    refine monic_deg2_irreducible hq_mon hq_deg ?_
    intro r hr
    have hrE : (r : E) ^ 2 - (ζ + ζ⁻¹) * (r : E) + 1 = 0 := by
      have := congrArg (algebraMap F E) hr
      simpa [q, wF] using this
    have hfac : ((r : E) - ζ) * ((r : E) - ζ⁻¹) = 0 := by
      linear_combination hrE + (mul_inv_cancel₀ hζ_ne)
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hζ_not_F (sub_eq_zero.mp h1 ▸ r.prop)
    · have hinv_mem : ζ⁻¹ ∈ F := sub_eq_zero.mp h2 ▸ r.prop
      exact hζ_not_F (inv_inv ζ ▸ inv_mem hinv_mem)
  have hmin1 : minpoly F ζ = q := (minpoly.eq_of_irreducible_of_monic hq_irr hq_root1 hq_mon).symm
  have hmin2 : minpoly F ζ⁻¹ = q := (minpoly.eq_of_irreducible_of_monic hq_irr hq_root2 hq_mon).symm
  have hint1 : IsIntegral F ζ := ⟨q, hq_mon, hq_root1⟩
  have hint2 : IsIntegral F ζ⁻¹ := ⟨q, hq_mon, hq_root2⟩
  let pb1 := IntermediateField.adjoin.powerBasis hint1
  let pb2 := IntermediateField.adjoin.powerBasis hint2
  have hmin_pb : minpoly F pb1.gen = minpoly F pb2.gen := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_eq, IntermediateField.minpoly_eq]
    change minpoly F ζ = minpoly F ζ⁻¹
    rw [hmin1, hmin2]
  let σ : IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F] IntermediateField.adjoin F ({ζ⁻¹} : Set E) :=
    pb1.equivOfMinpoly pb2 hmin_pb
  have : Normal F E := (IsGalois.tower_top_of_isGalois ℚ F E).to_normal
  let τ₀ : E ≃ₐ[F] E := σ.liftNormal E
  refine ⟨τ₀, ?_⟩
  have hcomm := σ.liftNormal_commutes E pb1.gen
  have hσ_gen : σ pb1.gen = pb2.gen := pb1.equivOfMinpoly_gen pb2 hmin_pb
  rw [hσ_gen] at hcomm
  exact hcomm

end
end EMW
end BrocardFactorial
