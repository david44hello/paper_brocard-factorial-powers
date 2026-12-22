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

public import BrocardFactorial.CoverFieldTower
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Conjugate Split Ratios, Rank 2, Frame Error `2 / M`, and Split Height

Formalizes Lemma 2.1(3), Proposition 2.2(1)–(2), and Proposition 6.1 Step 1 (Eqs. 6.3–6.4)
over the concrete cover tower `F_field ⊆ K_over_F ⊆ E_cover D U σ`:
- Coset dichotomy on `Gal(E/F)`: `τ(ζ₁₂) = ζ₁₂` (`|t_τ| = M⁻¹`) vs `τ(ζ₁₂) = ζ₁₂⁻¹` (`|t_τ| = M`)
  with exact equal coset sizes `k / 2` where `M = (D/U)^{1/12} > 1`;
- Row-action identity for `L(z₀) = (z₀ + 1, ζ₁₂ z₀ + ζ₁₂⁻¹)` and rank-2 conjugate matrix (`det ≠ 0`);
- General `2 × 2` Hermitian frame matrix for arbitrary `2 ≤ k ≤ 24`: exact diagonal entries `= 1`
  and off-diagonal error `≤ 2 / M`;
- Exact `k = 24` injectivity of split ratios and vanishing off-diagonal entry (`H_fr = I₂`, `ε = 0`);
- Exact coprime split-height identity `h_sp([L(z₀)]) = (log D) / 12 + (1/2) log(1 + M⁻²)`
  for arbitrary coprime `1 ≤ U < D`.
-/

@[expose] public section

namespace BrocardFactorial

noncomputable section

open scoped BigOperators
open Polynomial

/-- The split ratio `t_τ` of the conjugate `τ([L(z₀)])` under `τ ∈ Gal(E/F)`. -/
def splitRatioOfAut {D U : ℕ} {σ : ℤ} (τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ) : ℂ :=
  if (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12 then
    (τ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val
  else
    ((τ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val)⁻¹

/-- Conjugate action on the row vector `L(z₀) = (z₀ + 1, ζ₁₂ z₀ + ζ₁₂⁻¹)` over `E`. -/
def conjRowL {D U : ℕ} {σ : ℤ} (τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ) : ℂ × ℂ :=
  ((τ ⟨coverRoot D U σ + 1, add_mem (coverRoot_mem_E_cover D U σ) (one_mem _)⟩).val,
   (τ ⟨zeta12 * coverRoot D U σ + zeta12⁻¹,
      add_mem (mul_mem (zeta12_mem_E_cover D U σ) (coverRoot_mem_E_cover D U σ))
        (inv_mem (zeta12_mem_E_cover D U σ))⟩).val)

private lemma aut_zeta12_cases {D U : ℕ} {σ : ℤ}
    (τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ) :
    (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12 ∨
    (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12⁻¹ := by
  let iE : E_cover D U σ := ⟨Complex.I, I_mem_E_cover D U σ⟩
  let s3F : F_field := ⟨((Real.sqrt 3 : ℝ) : ℂ), sqrt3_mem_F⟩
  let s3E : E_cover D U σ := algebraMap F_field (E_cover D U σ) s3F
  have hs3_fix : (τ s3E).val = ((Real.sqrt 3 : ℝ) : ℂ) := by
    have h := τ.commutes s3F
    exact congrArg Subtype.val h
  have hi2 : (τ iE).val ^ 2 = -1 := by
    have h1 : iE ^ 2 = -1 := Subtype.ext (by simp [iE])
    have h2 := congrArg (fun x => (τ x).val) h1
    simpa [map_pow, map_neg, map_one] using h2
  have hi_cases : (τ iE).val = Complex.I ∨ (τ iE).val = -Complex.I := by
    have : ((τ iE).val - Complex.I) * ((τ iE).val + Complex.I) = 0 := by
      linear_combination hi2 - Complex.I_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hζ_eq : (⟨zeta12, zeta12_mem_E_cover D U σ⟩ : E_cover D U σ) = (s3E + iE) / 2 :=
    Subtype.ext (by change zeta12 = (((Real.sqrt 3 : ℝ) : ℂ) + Complex.I) / 2; exact zeta12_eq_sqrt3_I)
  have hτζ : (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = ((τ s3E).val + (τ iE).val) / 2 := by
    rw [hζ_eq, map_div₀, map_add, map_ofNat]
    rfl
  rw [hτζ, hs3_fix]
  rcases hi_cases with h | h
  · left; rw [h, zeta12_eq_sqrt3_I]
  · right; rw [h, zeta12_inv_eq_sqrt3_I]; ring

private lemma aut_coverRoot_pow12 {D U : ℕ} {σ : ℤ} (hD : 1 ≤ D) (hU : 1 ≤ U)
    (hσ : σ = 1 ∨ σ = -1) (τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ) :
    ((τ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val) ^ 12 = (coverRoot D U σ) ^ 12 := by
  let zE : E_cover D U σ := ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩
  have hz12 : zE ^ 12 = algebraMap ℚ (E_cover D U σ) (-(σ : ℚ) * (U : ℚ) / (D : ℚ)) := by
    apply Subtype.ext
    simpa [zE, Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_intCast, Rat.cast_natCast] using
      coverRoot_pow_twelve hD hU hσ
  have h1 := congrArg (fun x => (τ x).val) hz12
  have h2 : (τ (algebraMap ℚ (E_cover D U σ) (-(σ : ℚ) * (U : ℚ) / (D : ℚ)))).val =
      -(σ : ℂ) * (U : ℂ) / (D : ℂ) := by
    have hf : algebraMap ℚ (E_cover D U σ) (-(σ : ℚ) * (U : ℚ) / (D : ℚ)) =
        algebraMap F_field (E_cover D U σ) (algebraMap ℚ F_field (-(σ : ℚ) * (U : ℚ) / (D : ℚ))) := rfl
    rw [hf, τ.commutes]
    change (((-(σ : ℚ) * (U : ℚ) / (D : ℚ) : ℚ) : ℂ)) = -(σ : ℂ) * (U : ℂ) / (D : ℂ)
    push_cast; ring
  rw [coverRoot_pow_twelve hD hU hσ]
  simpa [map_pow, h2] using h1

private lemma aut_coverRoot_norm {D U : ℕ} {σ : ℤ} (hD : 1 ≤ D) (hU : 1 ≤ U)
    (hσ : σ = 1 ∨ σ = -1) (τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ) :
    ‖(τ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val‖ = ((D : ℝ) / (U : ℝ)) ^ (-(1 : ℝ) / 12) := by
  have hpow := congrArg norm (aut_coverRoot_pow12 hD hU hσ τ)
  rw [norm_pow, norm_pow, coverRoot_norm hD hU] at hpow
  have hDU_pos : (0 : ℝ) < (D : ℝ) / (U : ℝ) := by positivity
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (le_of_lt hDU_pos) _) (by decide : 12 ≠ 0)).mp hpow

private lemma aut_exists_conj {D U : ℕ} {σ : ℤ} (_hD : 1 ≤ D) (_hU : 1 ≤ U) (_hσ : σ = 1 ∨ σ = -1) :
    ∃ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
      (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12⁻¹ := by
  have hconj_E : ∀ w : ℂ, w ∈ E_cover D U σ → star w ∈ E_cover D U σ := by
    let S : Subfield ℂ :=
      { carrier := {w : ℂ | star w ∈ E_cover D U σ}
        mul_mem' := fun {a b} ha hb => by
          change star (a * b) ∈ E_cover D U σ
          rw [star_mul, mul_comm]; exact mul_mem ha hb
        one_mem' := by change star (1 : ℂ) ∈ E_cover D U σ; rw [star_one]; exact one_mem _
        add_mem' := fun {a b} ha hb => by
          change star (a + b) ∈ E_cover D U σ
          rw [star_add]; exact add_mem ha hb
        zero_mem' := by change star (0 : ℂ) ∈ E_cover D U σ; rw [star_zero]; exact zero_mem _
        neg_mem' := fun {a} ha => by
          change star (-a) ∈ E_cover D U σ
          rw [star_neg]; exact neg_mem ha
        inv_mem' := fun {a} ha => by
          change star a⁻¹ ∈ E_cover D U σ
          rw [star_inv₀]; exact inv_mem ha }
    have hK_le : K_over_F.toSubfield ≤ S := by
      rw [K_over_F, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      intro w hw
      rcases hw with ⟨f, rfl⟩ | hw
      · change star (f : ℂ) ∈ E_cover D U σ
        rw [F_field_mem_real f.prop]
        exact IntermediateField.algebraMap_mem (E_cover D U σ)
          ⟨(f : ℂ), IntermediateField.algebraMap_mem K_over_F f⟩
      · simp only [Set.mem_singleton_iff] at hw
        subst hw
        change star zeta12 ∈ E_cover D U σ
        have hst : star zeta12 = zeta12⁻¹ := by
          rw [zeta12_inv_eq_sqrt3_I, zeta12_eq_sqrt3_I]
          simp only [Complex.star_def, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
          ring
        rw [hst]
        exact inv_mem (zeta12_mem_E_cover D U σ)
    have hE_le : (E_cover D U σ).toSubfield ≤ S := by
      rw [E_cover, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      intro w hw
      rcases hw with ⟨k, rfl⟩ | hw
      · exact hK_le k.prop
      · simp only [Set.mem_singleton_iff] at hw
        subst hw
        change star (coverRoot D U σ) ∈ E_cover D U σ
        unfold coverRoot
        split_ifs with h1
        · rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
          have hconj_exp : Complex.exp ((starRingEnd ℂ) (((Real.pi / 12 : ℝ) : ℂ) * Complex.I)) =
              zeta12⁻¹ * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) := by
            have hexp : zeta12 = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
              unfold zeta12; congr 1; push_cast; ring
            rw [map_mul, Complex.conj_ofReal, Complex.conj_I, hexp, ← Complex.exp_neg,
              ← Complex.exp_add]
            congr 1; push_cast; ring
          rw [hconj_exp]
          have hrearr : ((((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 12) : ℝ) : ℂ) *
              (zeta12⁻¹ * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I)) =
              zeta12⁻¹ * (Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
                ((((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 12) : ℝ) : ℂ)) := by ring
          rw [hrearr]
          have hcr : Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
              ((((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 12) : ℝ) : ℂ) = coverRoot D U σ := by
            unfold coverRoot; simp [h1]
          rw [hcr]
          exact mul_mem (inv_mem (zeta12_mem_E_cover D U σ)) (coverRoot_mem_E_cover D U σ)
        · rw [Complex.star_def, Complex.conj_ofReal]
          have hcr : ((((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 12) : ℝ) : ℂ) = coverRoot D U σ := by
            unfold coverRoot; simp [h1]
          rw [hcr]
          exact coverRoot_mem_E_cover D U σ
    exact fun w hw => hE_le hw
  let τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ :=
    { toFun := fun x => ⟨star x.val, hconj_E x.val x.prop⟩
      invFun := fun x => ⟨star x.val, hconj_E x.val x.prop⟩
      left_inv := fun x => Subtype.ext (star_star x.val)
      right_inv := fun x => Subtype.ext (star_star x.val)
      map_mul' := fun x y => Subtype.ext (by simp [star_mul, mul_comm])
      map_add' := fun x y => Subtype.ext (star_add x.val y.val)
      commutes' := fun f => Subtype.ext (F_field_mem_real f.prop) }
  refine ⟨τ, ?_⟩
  change star zeta12 = zeta12⁻¹
  rw [zeta12_inv_eq_sqrt3_I, zeta12_eq_sqrt3_I]
  simp only [Complex.star_def, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private lemma aut_eq_of_eq_on_gens {D U : ℕ} {σ : ℤ}
    (τ₁ τ₂ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ)
    (hζ : (τ₁ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val =
          (τ₂ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val)
    (hz : (τ₁ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val =
          (τ₂ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val) :
    τ₁ = τ₂ := by
  let EqS : Subfield ℂ :=
    { carrier := {w : ℂ | ∃ hw : w ∈ E_cover D U σ, τ₁ ⟨w, hw⟩ = τ₂ ⟨w, hw⟩}
      mul_mem' := fun {_ _} ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨mul_mem h1 h2, by
        have : (⟨_, mul_mem h1 h2⟩ : E_cover D U σ) = ⟨_, h1⟩ * ⟨_, h2⟩ := rfl
        rw [this, map_mul, map_mul, e1, e2]⟩
      one_mem' := ⟨one_mem _, by rw [show (⟨1, one_mem _⟩ : E_cover D U σ) = 1 from rfl, map_one, map_one]⟩
      add_mem' := fun {_ _} ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨add_mem h1 h2, by
        have : (⟨_, add_mem h1 h2⟩ : E_cover D U σ) = ⟨_, h1⟩ + ⟨_, h2⟩ := rfl
        rw [this, map_add, map_add, e1, e2]⟩
      zero_mem' := ⟨zero_mem _, by rw [show (⟨0, zero_mem _⟩ : E_cover D U σ) = 0 from rfl, map_zero, map_zero]⟩
      neg_mem' := fun {_} ⟨h1, e1⟩ => ⟨neg_mem h1, by
        have : (⟨_, neg_mem h1⟩ : E_cover D U σ) = -⟨_, h1⟩ := rfl
        rw [this, map_neg, map_neg, e1]⟩
      inv_mem' := fun {_} ⟨h1, e1⟩ => ⟨inv_mem h1, by
        have : (⟨_, inv_mem h1⟩ : E_cover D U σ) = ⟨_, h1⟩⁻¹ := rfl
        rw [this, map_inv₀, map_inv₀, e1]⟩ }
  have hK_le_EqS : K_over_F.toSubfield ≤ EqS := by
    rw [K_over_F, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    intro w hw
    rcases hw with ⟨f, rfl⟩ | hw
    · refine ⟨IntermediateField.algebraMap_mem (E_cover D U σ)
        (⟨(f : ℂ), IntermediateField.algebraMap_mem K_over_F f⟩ : K_over_F), ?_⟩
      change τ₁ (algebraMap F_field (E_cover D U σ) f) = τ₂ (algebraMap F_field (E_cover D U σ) f)
      rw [τ₁.commutes, τ₂.commutes]
    · simp only [Set.mem_singleton_iff] at hw; subst hw
      exact ⟨zeta12_mem_E_cover D U σ, Subtype.ext hζ⟩
  have hE_le_EqS : (E_cover D U σ).toSubfield ≤ EqS := by
    rw [E_cover, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    intro w hw
    rcases hw with ⟨k, rfl⟩ | hw
    · exact hK_le_EqS k.prop
    · simp only [Set.mem_singleton_iff] at hw; subst hw
      exact ⟨coverRoot_mem_E_cover D U σ, Subtype.ext hz⟩
  ext x
  exact congrArg Subtype.val (hE_le_EqS x.prop).2

private lemma sum_zeta12_range12 : ∑ j ∈ Finset.range 12, zeta12 ^ j = 0 := by
  have hne : zeta12 - 1 ≠ 0 := by
    intro h
    have hz1 : zeta12 = 1 := sub_eq_zero.mp h
    have h6 := zeta12_pow_six_eq_neg_one
    rw [hz1, one_pow] at h6; norm_num at h6
  have hgeom : (∑ j ∈ Finset.range 12, zeta12 ^ j) * (zeta12 - 1) = zeta12 ^ 12 - 1 :=
    geom_sum_mul zeta12 12
  rw [zeta12_pow_twelve_eq_one, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right hne

private lemma complex_pow12_mem_roots {c w : ℂ} (hc : c ≠ 0) (hw : w ^ 12 = c ^ 12) :
    let _ := Classical.decEq ℂ
    w ∈ (Finset.range 12).image (fun j => zeta12 ^ j * c) := by
  classical
  have hX : ∀ (n : ℕ), n ≠ 0 → zeta12 ^ n = 1 →
      Set.InjOn (fun j : ℕ => zeta12 ^ j * c) (Finset.range n : Set ℕ) →
      (X ^ n - C (c ^ n) : Polynomial ℂ) = ∏ j ∈ Finset.range n, (X - C (zeta12 ^ j * c)) := by
    intro n hn hzn hinj12
    let S := (Finset.range n).image (fun j : ℕ => zeta12 ^ j * c)
    have hcard : S.card = n := by rw [Finset.card_image_of_injOn hinj12, Finset.card_range]
    have hprod_eq : ∏ j ∈ Finset.range n, (X - C (zeta12 ^ j * c)) = ∏ r ∈ S, (X - C r) :=
      (Finset.prod_image (f := fun r => X - C r) hinj12).symm
    rw [hprod_eq]
    have hdvd : (∏ r ∈ S, (X - C r)) ∣ (X ^ n - C (c ^ n)) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro r₁ _ r₂ _ hne; exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne
      · intro r hr
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C]
        rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
        rw [mul_pow, ← pow_mul, mul_comm j n, pow_mul, hzn, one_pow, one_mul, sub_self]
    have hmon1 : (X ^ n - C (c ^ n)).Monic := monic_X_pow_sub_C _ hn
    have hmon2 : (∏ r ∈ S, (X - C r)).Monic := monic_prod_of_monic _ _ (fun r _ => monic_X_sub_C r)
    have hdeg1 : (X ^ n - C (c ^ n)).natDegree = n := natDegree_X_pow_sub_C
    have hdeg2 : (∏ r ∈ S, (X - C r)).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => monic_X_sub_C r)]; simp [hcard]
    have hle : (X ^ n - C (c ^ n)).natDegree ≤ (∏ r ∈ S, (X - C r)).natDegree := by omega
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd hle
  have hX12' := hX 12 (by decide) zeta12_pow_twelve_eq_one (fun a ha b hb hab =>
    zeta12_pow_inj_lt12 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) (mul_right_cancel₀ hc hab))
  have heval : (∏ j ∈ Finset.range 12, (X - C (zeta12 ^ j * c))).eval w = 0 := by
    rw [← hX12', eval_sub, eval_pow, eval_X, eval_C, hw, sub_self]
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
  rcases heval with ⟨j, hj, hj0⟩
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj0
  exact Finset.mem_image.mpr ⟨j, hj, hj0.symm⟩

private lemma sum_coset_pow12_eq_zero {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ℂ) (c : ℂ) (hc : c ≠ 0) (hinj : Function.Injective f) (hScard : S.card = 12)
    (hSpow : ∀ x ∈ S, (f x) ^ 12 = c ^ 12) :
    ∑ x ∈ S, f x = 0 := by
  classical
  let T := (Finset.range 12).image (fun j => zeta12 ^ j * c)
  have hinj12 : Set.InjOn (fun j : ℕ => zeta12 ^ j * c) (Finset.range 12 : Set ℕ) := by
    intro a ha b hb hab
    exact zeta12_pow_inj_lt12 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
      (mul_right_cancel₀ hc hab)
  have hTcard : T.card = 12 := by rw [Finset.card_image_of_injOn hinj12, Finset.card_range]
  have himg_sub : S.image f ⊆ T := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
    exact complex_pow12_mem_roots hc (hSpow x hx)
  have himg_card : (S.image f).card = 12 := by
    rw [Finset.card_image_of_injective S hinj, hScard]
  have himg_eq : S.image f = T := Finset.eq_of_subset_of_card_le himg_sub (by omega)
  calc ∑ x ∈ S, f x
      = ∑ w ∈ S.image f, w := (Finset.sum_image (f := id) (fun _ _ _ _ h => hinj h)).symm
    _ = ∑ w ∈ T, w := by rw [himg_eq]
    _ = ∑ j ∈ Finset.range 12, zeta12 ^ j * c := Finset.sum_image (f := id) hinj12
    _ = (∑ j ∈ Finset.range 12, zeta12 ^ j) * c := (Finset.sum_mul _ _ _).symm
    _ = 0 := by rw [sum_zeta12_range12, zero_mul]

private lemma hermitian_frame_of_cosets {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] (f : α → ℂ) {M : ℝ} (hM : 0 < M)
    (hcard : (Finset.univ.filter p).card = (Finset.univ.filter (fun x => ¬ p x)).card)
    (hSp_pos : 0 < (Finset.univ.filter p).card)
    (hn1 : ∀ x, p x → ‖f x‖ = M⁻¹) (hn2 : ∀ x, ¬ p x → ‖f x‖ = M) :
    let k := Fintype.card α
    ((2 : ℂ) / (k : ℂ)) * ∑ x : α, (((‖f x‖ ^ 2 / (‖f x‖ ^ 2 + 1) : ℝ) : ℂ)) = 1 ∧
    ((2 : ℂ) / (k : ℂ)) * ∑ x : α, (((1 / (‖f x‖ ^ 2 + 1) : ℝ) : ℂ)) = 1 ∧
    ‖((2 : ℂ) / (k : ℂ)) * ∑ x : α, f x / (((‖f x‖ ^ 2 + 1 : ℝ) : ℂ))‖ ≤ 2 / M := by
  dsimp only
  set Splus := Finset.univ.filter p
  set Sminus := Finset.univ.filter (fun x => ¬ p x)
  set k := Fintype.card α
  have hsum_card : Splus.card + Sminus.card = k := by
    simpa [Splus, Sminus, k] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) p
  have hk_eq : k = 2 * Splus.card := by omega
  have hk_pos : 0 < k := by omega
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hM2_pos : 0 < M ^ 2 + 1 := by positivity
  have hMi2_pos : 0 < (M⁻¹) ^ 2 + 1 := by positivity
  have hSp_neC : (Splus.card : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hSp_pos)
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
    have hs1 : ∑ x ∈ Splus, (((‖f x‖ ^ 2 / (‖f x‖ ^ 2 + 1) : ℝ) : ℂ)) =
        (Splus.card : ℂ) * ((((M⁻¹) ^ 2 / ((M⁻¹) ^ 2 + 1) : ℝ) : ℂ)) := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [hn1 x (Finset.mem_filter.mp hx).2]),
        Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ x ∈ Sminus, (((‖f x‖ ^ 2 / (‖f x‖ ^ 2 + 1) : ℝ) : ℂ)) =
        (Splus.card : ℂ) * (((M ^ 2 / (M ^ 2 + 1) : ℝ) : ℂ)) := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [hn2 x (Finset.mem_filter.mp hx).2]),
        Finset.sum_const, nsmul_eq_mul, ← hcard]
    change ((2 : ℂ) / (k : ℂ)) * ((∑ x ∈ Splus, _) + (∑ x ∈ Sminus, _)) = 1
    rw [hs1, hs2, ← mul_add, ← Complex.ofReal_add]
    have halg : (M⁻¹) ^ 2 / ((M⁻¹) ^ 2 + 1) + M ^ 2 / (M ^ 2 + 1) = 1 := by
      field_simp [hM_ne, ne_of_gt hM2_pos, ne_of_gt hMi2_pos]; ring
    rw [halg, Complex.ofReal_one, mul_one, hk_eq]
    push_cast; field_simp [hSp_neC]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
    have hs1 : ∑ x ∈ Splus, (((1 / (‖f x‖ ^ 2 + 1) : ℝ) : ℂ)) =
        (Splus.card : ℂ) * (((1 / ((M⁻¹) ^ 2 + 1) : ℝ) : ℂ)) := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [hn1 x (Finset.mem_filter.mp hx).2]),
        Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ x ∈ Sminus, (((1 / (‖f x‖ ^ 2 + 1) : ℝ) : ℂ)) =
        (Splus.card : ℂ) * (((1 / (M ^ 2 + 1) : ℝ) : ℂ)) := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [hn2 x (Finset.mem_filter.mp hx).2]),
        Finset.sum_const, nsmul_eq_mul, ← hcard]
    change ((2 : ℂ) / (k : ℂ)) * ((∑ x ∈ Splus, _) + (∑ x ∈ Sminus, _)) = 1
    rw [hs1, hs2, ← mul_add, ← Complex.ofReal_add]
    have halg : 1 / ((M⁻¹) ^ 2 + 1) + 1 / (M ^ 2 + 1) = 1 := by
      field_simp [hM_ne, ne_of_gt hM2_pos, ne_of_gt hMi2_pos]; ring
    rw [halg, Complex.ofReal_one, mul_one, hk_eq]
    push_cast; field_simp [hSp_neC]
  · rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_natCast]
    have hterm : ∀ x : α, ‖f x / (((‖f x‖ ^ 2 + 1 : ℝ) : ℂ))‖ ≤ M⁻¹ := by
      intro x
      rw [norm_div, Complex.norm_of_nonneg (by positivity)]
      by_cases hx : p x
      · rw [hn1 x hx]; exact div_le_self (by positivity) (by nlinarith)
      · rw [hn2 x hx, div_le_iff₀ hM2_pos]
        have h1 : M⁻¹ * (M ^ 2 + 1) = M + M⁻¹ := by field_simp [hM_ne]
        rw [h1]; linarith [inv_pos.mpr hM]
    have hsum_le : ‖∑ x : α, f x / (((‖f x‖ ^ 2 + 1 : ℝ) : ℂ))‖ ≤ (k : ℝ) * M⁻¹ := by
      calc ‖∑ x, f x / (((‖f x‖ ^ 2 + 1 : ℝ) : ℂ))‖
          ≤ ∑ x : α, ‖f x / (((‖f x‖ ^ 2 + 1 : ℝ) : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ _x : α, M⁻¹ := Finset.sum_le_sum (fun x _ => hterm x)
        _ = (k : ℝ) * M⁻¹ := by simp [k]
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    calc (2 / (k : ℝ)) * ‖∑ x, f x / (((‖f x‖ ^ 2 + 1 : ℝ) : ℂ))‖
        ≤ (2 / (k : ℝ)) * ((k : ℝ) * M⁻¹) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 / M := by field_simp [ne_of_gt hk_posR, hM_ne]

private lemma off_diag_eq_zero_of_cosets {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] (f : α → ℂ) {M : ℝ}
    (hn1 : ∀ x, p x → ‖f x‖ = M⁻¹) (hn2 : ∀ x, ¬ p x → ‖f x‖ = M)
    (hs1 : ∑ x ∈ Finset.univ.filter p, f x = 0)
    (hs2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ p x), f x = 0) :
    ∑ x : α, f x / (((‖f x‖ ^ 2 + 1 : ℝ) : ℂ)) = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have h1 : ∑ x ∈ Finset.univ.filter p, f x / (((‖f x‖ ^ 2 + 1 : ℝ) : ℂ)) = 0 := by
    rw [Finset.sum_congr rfl (fun x hx => by rw [hn1 x (Finset.mem_filter.mp hx).2]),
      ← Finset.sum_div, hs1, zero_div]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ p x), f x / (((‖f x‖ ^ 2 + 1 : ℝ) : ℂ)) = 0 := by
    rw [Finset.sum_congr rfl (fun x hx => by rw [hn2 x (Finset.mem_filter.mp hx).2]),
      ← Finset.sum_div, hs2, zero_div]
  rw [h1, h2, add_zero]

theorem splitRatio_dichotomy_and_rank_two {D U : ℕ} {σ : ℤ}
    (hU : 1 ≤ U) (hUD : U < D) (hσ : σ = 1 ∨ σ = -1) :
    let hD : 1 ≤ D := by omega
    let M : ℝ := ((D : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 12)
    have _ : FiniteDimensional F_field (E_cover D U σ) :=
      (E_cover_galois_and_totally_imaginary D U σ hD hU hσ).2.1
    have _ : IsGalois F_field (E_cover D U σ) :=
      (E_cover_galois_and_totally_imaginary D U σ hD hU hσ).2.2.2.2.1
    let _ := Classical.decEq (E_cover D U σ ≃ₐ[F_field] E_cover D U σ)
    let k := Fintype.card (E_cover D U σ ≃ₐ[F_field] E_cover D U σ)
    (1 < M) ∧
    (∀ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
      ((τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12 ∧ ‖splitRatioOfAut τ‖ = M⁻¹) ∨
      ((τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12⁻¹ ∧ ‖splitRatioOfAut τ‖ = M)) ∧
    (∀ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
      ∃ s : ℂ, s ≠ 0 ∧
        (conjRowL τ).1 = s * (splitRatioOfAut τ + 1) ∧
        (conjRowL τ).2 = s * (zeta12 * splitRatioOfAut τ + zeta12⁻¹)) ∧
    (∃ τ₁ τ₂ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
      (conjRowL τ₁).1 * (conjRowL τ₂).2 - (conjRowL τ₁).2 * (conjRowL τ₂).1 ≠ 0) ∧
    (((2 : ℂ) / (k : ℂ)) * ∑ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
        (((‖splitRatioOfAut τ‖ ^ 2 / (‖splitRatioOfAut τ‖ ^ 2 + 1) : ℝ) : ℂ)) = 1 ∧
      ((2 : ℂ) / (k : ℂ)) * ∑ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
        (((1 / (‖splitRatioOfAut τ‖ ^ 2 + 1) : ℝ) : ℂ)) = 1 ∧
      ‖((2 : ℂ) / (k : ℂ)) * ∑ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
        splitRatioOfAut τ / (((‖splitRatioOfAut τ‖ ^ 2 + 1 : ℝ) : ℂ))‖ ≤ 2 / M) ∧
    (Module.finrank F_field (E_cover D U σ) = 24 →
      Function.Injective (splitRatioOfAut (D := D) (U := U) (σ := σ)) ∧
      ((2 : ℂ) / (k : ℂ)) * ∑ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
        splitRatioOfAut τ / (((‖splitRatioOfAut τ‖ ^ 2 + 1 : ℝ) : ℂ)) = 0) := by
  classical
  have hD : 1 ≤ D := by omega
  have hgal := E_cover_galois_and_totally_imaginary D U σ hD hU hσ
  have _ : FiniteDimensional F_field (E_cover D U σ) := hgal.2.1
  have _ : IsGalois F_field (E_cover D U σ) := hgal.2.2.2.2.1
  dsimp only
  set M : ℝ := ((D : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 12)
  set k : ℕ := Fintype.card (E_cover D U σ ≃ₐ[F_field] E_cover D U σ)
  have hDU_gt1 : (1 : ℝ) < (D : ℝ) / (U : ℝ) := by
    rw [one_lt_div (by positivity)]
    exact_mod_cast hUD
  have hDU_pos : (0 : ℝ) < (D : ℝ) / (U : ℝ) := by linarith
  have hM_gt1 : 1 < M := Real.one_lt_rpow hDU_gt1 (by norm_num)
  have hM_pos : 0 < M := by linarith
  have hM_inv : ((D : ℝ) / (U : ℝ)) ^ (-(1 : ℝ) / 12) = M⁻¹ := by
    dsimp only [M]
    rw [← Real.rpow_neg (le_of_lt hDU_pos)]
    congr 1; ring
  have hζ_ne_inv : zeta12 ≠ zeta12⁻¹ := by
    intro h
    rw [zeta12_inv_eq_sqrt3_I, zeta12_eq_sqrt3_I] at h
    have : Complex.I = 0 := by linear_combination h
    exact Complex.I_ne_zero this
  have hdic : ∀ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
      ((τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12 ∧ ‖splitRatioOfAut τ‖ = M⁻¹) ∨
      ((τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12⁻¹ ∧ ‖splitRatioOfAut τ‖ = M) := by
    intro τ
    have hz := aut_coverRoot_norm hD hU hσ τ
    rw [hM_inv] at hz
    rcases aut_zeta12_cases τ with h | h
    · left
      refine ⟨h, ?_⟩
      unfold splitRatioOfAut
      simp only [h, ↓reduceIte, hz]
    · right
      refine ⟨h, ?_⟩
      unfold splitRatioOfAut
      have hne : (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val ≠ zeta12 := by rw [h]; exact hζ_ne_inv.symm
      simp only [hne, ↓reduceIte, norm_inv, hz, inv_inv]
  have hrow : ∀ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
      ∃ s : ℂ, s ≠ 0 ∧
        (conjRowL τ).1 = s * (splitRatioOfAut τ + 1) ∧
        (conjRowL τ).2 = s * (zeta12 * splitRatioOfAut τ + zeta12⁻¹) := by
    intro τ
    have hz_ne : (τ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val ≠ 0 := by
      have hn := aut_coverRoot_norm hD hU hσ τ
      intro h0; rw [h0, norm_zero, hM_inv] at hn
      exact absurd hn (ne_of_lt (inv_pos.mpr hM_pos))
    have hrow1 : (conjRowL τ).1 = (τ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val + 1 := by
      unfold conjRowL
      have hsum : (⟨coverRoot D U σ + 1, add_mem (coverRoot_mem_E_cover D U σ) (one_mem _)⟩ : E_cover D U σ) =
          ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩ + 1 := rfl
      rw [hsum, map_add, map_one]; rfl
    have hrow2 : (conjRowL τ).2 = (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val *
        (τ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val +
        ((τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val)⁻¹ := by
      unfold conjRowL
      have hsum : (⟨zeta12 * coverRoot D U σ + zeta12⁻¹,
          add_mem (mul_mem (zeta12_mem_E_cover D U σ) (coverRoot_mem_E_cover D U σ))
            (inv_mem (zeta12_mem_E_cover D U σ))⟩ : E_cover D U σ) =
          ⟨zeta12, zeta12_mem_E_cover D U σ⟩ * ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩ +
            (⟨zeta12, zeta12_mem_E_cover D U σ⟩ : E_cover D U σ)⁻¹ := rfl
      rw [hsum, map_add, map_mul, map_inv₀]; rfl
    rcases aut_zeta12_cases τ with h | h
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · rw [hrow1]; unfold splitRatioOfAut; simp only [h, ↓reduceIte, one_mul]
      · rw [hrow2, h]; unfold splitRatioOfAut; simp only [h, ↓reduceIte, one_mul]
    · have hne : (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val ≠ zeta12 := by rw [h]; exact hζ_ne_inv.symm
      refine ⟨(τ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val, hz_ne, ?_, ?_⟩
      · rw [hrow1]; unfold splitRatioOfAut; simp only [hne, ↓reduceIte]; field_simp [hz_ne]; ring
      · rw [hrow2, h, inv_inv]; unfold splitRatioOfAut; simp only [hne, ↓reduceIte]
        field_simp [hz_ne]; ring
  obtain ⟨τconj, hτconj⟩ := aut_exists_conj hD hU hσ
  have hrank2 : ∃ τ₁ τ₂ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
      (conjRowL τ₁).1 * (conjRowL τ₂).2 - (conjRowL τ₁).2 * (conjRowL τ₂).1 ≠ 0 := by
    refine ⟨AlgEquiv.refl, τconj, ?_⟩
    obtain ⟨s1, hs1, h1a, h1b⟩ := hrow AlgEquiv.refl
    obtain ⟨s2, hs2, h2a, h2b⟩ := hrow τconj
    rw [h1a, h1b, h2a, h2b]
    have hdet_eq :
        s1 * (splitRatioOfAut (D := D) (U := U) (σ := σ) AlgEquiv.refl + 1) *
          (s2 * (zeta12 * splitRatioOfAut τconj + zeta12⁻¹)) -
        s1 * (zeta12 * splitRatioOfAut (D := D) (U := U) (σ := σ) AlgEquiv.refl + zeta12⁻¹) *
          (s2 * (splitRatioOfAut τconj + 1)) =
        s1 * s2 * (splitRatioOfAut (D := D) (U := U) (σ := σ) AlgEquiv.refl - splitRatioOfAut τconj) *
          (zeta12⁻¹ - zeta12) := by ring
    rw [hdet_eq]
    have hdetP : zeta12⁻¹ - zeta12 = -Complex.I := by
      rw [zeta12_inv_eq_sqrt3_I, zeta12_eq_sqrt3_I]; ring
    have hdiff_ne : splitRatioOfAut (D := D) (U := U) (σ := σ) AlgEquiv.refl - splitRatioOfAut τconj ≠ 0 := by
      intro h0
      have heq : splitRatioOfAut (D := D) (U := U) (σ := σ) AlgEquiv.refl = splitRatioOfAut τconj :=
        sub_eq_zero.mp h0
      have hn1 : ‖splitRatioOfAut (D := D) (U := U) (σ := σ) AlgEquiv.refl‖ = M⁻¹ := by
        rcases hdic AlgEquiv.refl with ⟨_, h⟩ | ⟨hbad, _⟩
        · exact h
        · exfalso; exact hζ_ne_inv hbad
      have hn2 : ‖splitRatioOfAut τconj‖ = M := by
        rcases hdic τconj with ⟨hbad, _⟩ | ⟨_, h⟩
        · exfalso; exact hζ_ne_inv (hbad.symm.trans hτconj)
        · exact h
      have hn_eq := congrArg norm heq
      rw [hn1, hn2] at hn_eq
      have hM_inv_lt : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM_gt1
      linarith
    rw [hdetP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 hs2) hdiff_ne) (neg_ne_zero.mpr Complex.I_ne_zero)
  let Splus : Finset (E_cover D U σ ≃ₐ[F_field] E_cover D U σ) :=
    Finset.univ.filter (fun τ => (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12)
  let Sminus : Finset (E_cover D U σ ≃ₐ[F_field] E_cover D U σ) :=
    Finset.univ.filter (fun τ => (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val ≠ zeta12)
  have hcoset_bij : Splus.card = Sminus.card := by
    refine Finset.card_bij (fun τ _ => τ.trans τconj) ?_ ?_ ?_
    · intro τ hτ
      rw [Finset.mem_filter] at hτ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change (τconj (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩)).val ≠ zeta12
      have hτ_eq : τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩ = ⟨zeta12, zeta12_mem_E_cover D U σ⟩ :=
        Subtype.ext hτ.2
      rw [hτ_eq, hτconj]
      exact hζ_ne_inv.symm
    · intro τ₁ _ τ₂ _ h
      have h1 := congrArg (fun e => e.trans τconj.symm) h
      ext x
      have hx := congrArg (fun e => e x) h1
      simpa using hx
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨τ.trans τconj.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hτ_inv : (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12⁻¹ :=
          (aut_zeta12_cases τ).resolve_left hτ.2
        have hτconj_inv : τconj ⟨zeta12, zeta12_mem_E_cover D U σ⟩ =
            ⟨zeta12⁻¹, inv_mem (zeta12_mem_E_cover D U σ)⟩ := Subtype.ext hτconj
        have hback : τconj.symm ⟨zeta12⁻¹, inv_mem (zeta12_mem_E_cover D U σ)⟩ =
            ⟨zeta12, zeta12_mem_E_cover D U σ⟩ := by
          rw [← hτconj_inv, AlgEquiv.symm_apply_apply]
        change (τconj.symm (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩)).val = zeta12
        have hτ_sub : τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩ =
            ⟨zeta12⁻¹, inv_mem (zeta12_mem_E_cover D U σ)⟩ := Subtype.ext hτ_inv
        rw [hτ_sub, hback]
      · ext x; simp
  have hcard_sum : Splus.card + Sminus.card = k := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (E_cover D U σ ≃ₐ[F_field] E_cover D U σ)))
      (p := fun τ => (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12)
    simpa [Splus, Sminus, k] using this
  have hk_eq : k = 2 * Splus.card := by omega
  have hSp_pos : 0 < Splus.card := by
    have hmem : (AlgEquiv.refl : E_cover D U σ ≃ₐ[F_field] E_cover D U σ) ∈ Splus :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hn_plus : ∀ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
      (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12 → ‖splitRatioOfAut τ‖ = M⁻¹ := by
    intro τ hτ
    rcases hdic τ with ⟨_, h⟩ | ⟨hbad, _⟩
    · exact h
    · exfalso; exact hζ_ne_inv (hτ.symm.trans hbad)
  have hn_minus : ∀ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
      (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val ≠ zeta12 → ‖splitRatioOfAut τ‖ = M := by
    intro τ hτ
    rcases hdic τ with ⟨hbad, _⟩ | ⟨_, h⟩
    · exfalso; exact hτ hbad
    · exact h
  have hframe := hermitian_frame_of_cosets
    (fun τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ =>
      (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12)
    splitRatioOfAut hM_pos hcoset_bij hSp_pos hn_plus hn_minus
  have hk24 : Module.finrank F_field (E_cover D U σ) = 24 →
      Function.Injective (splitRatioOfAut (D := D) (U := U) (σ := σ)) ∧
      ((2 : ℂ) / (k : ℂ)) * ∑ τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ,
        splitRatioOfAut τ / (((‖splitRatioOfAut τ‖ ^ 2 + 1 : ℝ) : ℂ)) = 0 := by
    intro h24
    have hk_eq24 : k = 24 := by
      dsimp only [k]
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F_field (E_cover D U σ), h24]
    have hinj : Function.Injective (splitRatioOfAut (D := D) (U := U) (σ := σ)) := by
      intro τ₁ τ₂ hEq
      have hsame_coset : (τ₁ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val =
          (τ₂ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val := by
        rcases hdic τ₁ with ⟨h1, hn1⟩ | ⟨h1, hn1⟩ <;> rcases hdic τ₂ with ⟨h2, hn2⟩ | ⟨h2, hn2⟩
        · rw [h1, h2]
        · exfalso
          have hne := congrArg norm hEq; rw [hn1, hn2] at hne
          linarith [inv_lt_one_of_one_lt₀ hM_gt1]
        · exfalso
          have hne := congrArg norm hEq; rw [hn1, hn2] at hne
          linarith [inv_lt_one_of_one_lt₀ hM_gt1]
        · rw [h1, h2]
      have hsame_z : (τ₁ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val =
          (τ₂ ⟨coverRoot D U σ, coverRoot_mem_E_cover D U σ⟩).val := by
        unfold splitRatioOfAut at hEq
        by_cases h1 : (τ₁ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12
        · have h2 : (τ₂ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12 := hsame_coset.symm.trans h1
          simp only [h1, h2, ↓reduceIte] at hEq; exact hEq
        · have h2 : (τ₂ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val ≠ zeta12 := fun hh => h1 (hsame_coset.trans hh)
          simp only [h1, h2, ↓reduceIte] at hEq; exact inv_injective hEq
      exact aut_eq_of_eq_on_gens τ₁ τ₂ hsame_coset hsame_z
    refine ⟨hinj, ?_⟩
    have hSp12 : Splus.card = 12 := by omega
    have hSm12 : Sminus.card = 12 := by omega
    have hSp0 : ∑ τ ∈ Splus, splitRatioOfAut τ = 0 := by
      refine sum_coset_pow12_eq_zero Splus splitRatioOfAut (coverRoot D U σ)
        (coverRoot_ne_zero hD hU) hinj hSp12 ?_
      intro τ hτ
      unfold splitRatioOfAut
      simp only [(Finset.mem_filter.mp hτ).2, ↓reduceIte]
      exact aut_coverRoot_pow12 hD hU hσ τ
    have hSm0 : ∑ τ ∈ Sminus, splitRatioOfAut τ = 0 := by
      refine sum_coset_pow12_eq_zero Sminus splitRatioOfAut (coverRoot D U σ)⁻¹
        (inv_ne_zero (coverRoot_ne_zero hD hU)) hinj hSm12 ?_
      intro τ hτ
      unfold splitRatioOfAut
      simp only [(Finset.mem_filter.mp hτ).2, ↓reduceIte, inv_pow]
      rw [aut_coverRoot_pow12 hD hU hσ τ]
    rw [off_diag_eq_zero_of_cosets
      (fun τ : E_cover D U σ ≃ₐ[F_field] E_cover D U σ =>
        (τ ⟨zeta12, zeta12_mem_E_cover D U σ⟩).val = zeta12)
      splitRatioOfAut hn_plus hn_minus hSp0 hSm0, mul_zero]
  exact ⟨hM_gt1, hdic, hrow, hrank2, hframe, hk24⟩

/-- Exact coprime split-height identity (Prop. 2.2(1) Eq. 2.7 and Prop. 6.1 Eq. 6.4). -/
theorem exact_split_height_coprime {D U : ℕ} (hU : 1 ≤ U) (hUD : U < D)
    (hcop : Nat.Coprime D U) :
    (∑ p ∈ (D * U).primeFactors,
        Real.log (max ((p : ℝ) ^ (((D.factorization p : ℝ) - (U.factorization p : ℝ)) / 12)) 1)) +
      (1 : ℝ) / 2 * Real.log (1 + ((D : ℝ) / (U : ℝ)) ^ (-(1 : ℝ) / 6)) =
    Real.log (D : ℝ) / 12 + (1 : ℝ) / 2 * Real.log (1 + ((D : ℝ) / (U : ℝ)) ^ (-(1 : ℝ) / 6)) := by
  have hD : 1 ≤ D := by omega
  have hD_ne : D ≠ 0 := by omega
  have hU_ne : U ≠ 0 := by omega
  suffices hsum : ∑ p ∈ (D * U).primeFactors,
      Real.log (max ((p : ℝ) ^ (((D.factorization p : ℝ) - (U.factorization p : ℝ)) / 12)) 1) =
      Real.log (D : ℝ) / 12 by
    linarith
  have hpf_union : (D * U).primeFactors = D.primeFactors ∪ U.primeFactors :=
    Nat.primeFactors_mul hD_ne hU_ne
  have hdisj : Disjoint D.primeFactors U.primeFactors :=
    Nat.Coprime.disjoint_primeFactors hcop
  rw [hpf_union, Finset.sum_union hdisj]
  have hU_zero : ∑ p ∈ U.primeFactors,
      Real.log (max ((p : ℝ) ^ (((D.factorization p : ℝ) - (U.factorization p : ℝ)) / 12)) 1) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro p hp
    have hp_not_D : p ∉ D.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hvD : D.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have hexp_np : -((U.factorization p : ℝ)) / 12 ≤ 0 := by
      have : (0 : ℝ) ≤ (U.factorization p : ℝ) := Nat.cast_nonneg _
      linarith
    have hle1 : (p : ℝ) ^ (((D.factorization p : ℝ) - (U.factorization p : ℝ)) / 12) ≤ 1 := by
      rw [hvD, Nat.cast_zero, zero_sub]
      exact Real.rpow_le_one_of_one_le_of_nonpos hp1 hexp_np
    rw [max_eq_right hle1, Real.log_one]
  have hD_sum : ∑ p ∈ D.primeFactors,
      Real.log (max ((p : ℝ) ^ (((D.factorization p : ℝ) - (U.factorization p : ℝ)) / 12)) 1) =
      Real.log (D : ℝ) / 12 := by
    have hterm : ∀ p ∈ D.primeFactors,
        Real.log (max ((p : ℝ) ^ (((D.factorization p : ℝ) - (U.factorization p : ℝ)) / 12)) 1) =
        ((D.factorization p : ℝ) * Real.log (p : ℝ)) / 12 := by
      intro p hp
      have hp_not_U : p ∉ U.primeFactors := Finset.disjoint_left.mp hdisj hp
      have hvU : U.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [hvU, Nat.cast_zero, sub_zero]
      have hge1 : 1 ≤ (p : ℝ) ^ ((D.factorization p : ℝ) / 12) :=
        Real.one_le_rpow hp1 (by positivity)
      rw [max_eq_left hge1, Real.log_rpow hp_pos]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    congr 1
    have hprod : ∏ p ∈ D.primeFactors, p ^ (D.factorization p) = D := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hD_ne
    conv_rhs => rw [← hprod]
    push_cast
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl (fun p _ => (Real.log_pow _ _).symm)
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [hD_sum, hU_zero, add_zero]

end
end BrocardFactorial
