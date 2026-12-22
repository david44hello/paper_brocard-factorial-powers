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
public import BrocardFactorial.EMW.FieldSetup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# General `Gal(E / F)` Cosets, Rank 2, and Hermitian Frame Error `2 / M`

For any finite Galois extension `E / ℚ` containing a primitive `12`-th root of unity `ζ` and
any `z ∈ Eˣ` with `‖ι z‖ = M⁻¹` (`M > 1`) across all complex embeddings `ι : E →+* ℂ`:
- Every `τ ∈ Gal(E / subF E ζ)` sends `ζ` to `ζ` or `ζ⁻¹`;
- `rank T_{L(z)} = 2` (two conjugate rows of `L(z)` have nonzero determinant, with no
  distinct-conjugate or primitive-element assumption on `z`);
- At every complex embedding `ι : E →+* ℂ`, every split ratio has modulus `M⁻¹` or `M` and
  the Hermitian frame off-diagonal entry satisfies `‖frameOffDiag ζ z ι‖ ≤ 2 / M`.
-/

@[expose] public section

namespace BrocardFactorial
namespace EMW

noncomputable section

open scoped BigOperators

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {ζ z : E}

/-- Rank-2 conjugate matrix `T_{L(z)}` from the two reciprocal-modulus cosets of `Gal(E / F)`. -/
theorem rank_two_of_uniform_arch_norm (hζ : IsPrimitiveRoot ζ 12)
    {M : ℝ} (hM : 1 < M) (hC : ∀ ι : E →+* ℂ, ‖ι z‖ = M⁻¹) :
    ∃ τ₁ τ₂ : E ≃ₐ[subF E ζ] E,
      τ₁ (z + 1) * τ₂ (ζ * z + ζ⁻¹) - τ₁ (ζ * z + ζ⁻¹) * τ₂ (z + 1) ≠ 0 := by
  obtain ⟨τ₀, hτ₀⟩ := exists_aut_conj_zeta (E := E) hζ
  refine ⟨AlgEquiv.refl, τ₀, ?_⟩
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by decide)
  have hτ₀_inv : τ₀ ζ⁻¹ = ζ := by
    rw [map_inv₀, hτ₀, inv_inv]
  have hdet :
      (AlgEquiv.refl : E ≃ₐ[subF E ζ] E) (z + 1) * τ₀ (ζ * z + ζ⁻¹) -
        (AlgEquiv.refl : E ≃ₐ[subF E ζ] E) (ζ * z + ζ⁻¹) * τ₀ (z + 1) =
      (z * τ₀ z - 1) * (ζ⁻¹ - ζ) := by
    simp only [AlgEquiv.coe_refl, id_eq, map_add, map_mul, map_one, hτ₀, hτ₀_inv]
    ring
  rw [hdet]
  have hdiff_ne : ζ⁻¹ - ζ ≠ 0 := by
    intro h0
    have hsq := (trace_and_det hζ).2
    rw [h0, zero_pow (by decide)] at hsq
    exact one_ne_zero (neg_eq_zero.mp hsq.symm)
  have hprod_ne : z * τ₀ z - 1 ≠ 0 := by
    intro h0
    have heq : z * τ₀ z = 1 := sub_eq_zero.mp h0
    let ι : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
    have hnorm := congrArg (fun x : E => ‖ι x‖) heq
    rw [map_mul, map_one, norm_mul, norm_one] at hnorm
    have h1 : ‖ι z‖ = M⁻¹ := hC ι
    have h2 : ‖ι (τ₀ z)‖ = M⁻¹ := hC (ι.comp τ₀.toRingHom)
    rw [h1, h2] at hnorm
    have hM_inv_lt : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM
    have hM_inv_nn : 0 ≤ M⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith
  exact mul_ne_zero hprod_ne hdiff_ne

/-- Uniform split-ratio moduli `M^{±1}` and Hermitian frame off-diagonal bound `≤ 2 / M`
across all complex embeddings `ι : E →+* ℂ`. -/
theorem splitRatio_moduli_and_frameOffDiag_le (hζ : IsPrimitiveRoot ζ 12)
    {M : ℝ} (hM : 1 < M) (hC : ∀ ι : E →+* ℂ, ‖ι z‖ = M⁻¹) (ι : E →+* ℂ) :
    (∀ τ : E ≃ₐ[subF E ζ] E, ‖splitRatio ζ z ι τ‖ = M⁻¹ ∨ ‖splitRatio ζ z ι τ‖ = M) ∧
    ‖frameOffDiag ζ z ι‖ ≤ 2 / M := by
  have hmod : ∀ τ : E ≃ₐ[subF E ζ] E,
      ‖splitRatio ζ z ι τ‖ = M⁻¹ ∨ ‖splitRatio ζ z ι τ‖ = M := by
    intro τ
    have hτz : ‖ι (τ z)‖ = M⁻¹ := hC (ι.comp τ.toRingHom)
    unfold splitRatio
    split_ifs
    · exact Or.inl hτz
    · rw [norm_inv, hτz, inv_inv]
      exact Or.inr rfl
  refine ⟨hmod, ?_⟩
  unfold frameOffDiag
  let := Classical.decEq (E ≃ₐ[subF E ζ] E)
  let : FiniteDimensional (subF E ζ) E := FiniteDimensional.right ℚ (subF E ζ) E
  let : Fintype (E ≃ₐ[subF E ζ] E) := Fintype.ofFinite _
  set k : ℕ := Fintype.card (E ≃ₐ[subF E ζ] E)
  have hk_pos : 0 < k := Fintype.card_pos_iff.mpr ⟨AlgEquiv.refl⟩
  have hM_pos : 0 < M := by linarith
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hterm : ∀ τ : E ≃ₐ[subF E ζ] E,
      ‖splitRatio ζ z ι τ / (((‖splitRatio ζ z ι τ‖ ^ 2 + 1 : ℝ) : ℂ))‖ ≤ M⁻¹ := by
    intro τ
    rw [norm_div, Complex.norm_of_nonneg (by positivity)]
    rcases hmod τ with h | h
    · rw [h]
      exact div_le_self (by positivity) (by nlinarith)
    · rw [h, div_le_iff₀ (by positivity)]
      have h1 : M⁻¹ * (M ^ 2 + 1) = M + M⁻¹ := by field_simp [hM_ne]
      rw [h1]
      linarith [inv_pos.mpr hM_pos]
  rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_natCast]
  have hsum_le :
      ‖∑ τ : E ≃ₐ[subF E ζ] E,
        splitRatio ζ z ι τ / (((‖splitRatio ζ z ι τ‖ ^ 2 + 1 : ℝ) : ℂ))‖ ≤ (k : ℝ) * M⁻¹ := by
    calc ‖∑ τ : E ≃ₐ[subF E ζ] E,
            splitRatio ζ z ι τ / (((‖splitRatio ζ z ι τ‖ ^ 2 + 1 : ℝ) : ℂ))‖
        ≤ ∑ τ : E ≃ₐ[subF E ζ] E,
            ‖splitRatio ζ z ι τ / (((‖splitRatio ζ z ι τ‖ ^ 2 + 1 : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _τ : E ≃ₐ[subF E ζ] E, M⁻¹ := Finset.sum_le_sum (fun τ _ => hterm τ)
      _ = (k : ℝ) * M⁻¹ := by simp [k]
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  calc (2 / (k : ℝ)) *
        ‖∑ τ : E ≃ₐ[subF E ζ] E,
          splitRatio ζ z ι τ / (((‖splitRatio ζ z ι τ‖ ^ 2 + 1 : ℝ) : ℂ))‖
      ≤ (2 / (k : ℝ)) * ((k : ℝ) * M⁻¹) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 / M := by field_simp [ne_of_gt hk_posR, hM_ne]

end
end EMW
end BrocardFactorial
