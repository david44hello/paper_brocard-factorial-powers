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
public import BrocardFactorial.EMW.PlacesAndNorms
import Mathlib.Tactic

/-!
# Split Height Evaluation `h_sp([L(z)]) = Hfin + (1/2) log(1 + M⁻²)`

Evaluates `splitHeight E ζ z` directly from `[OAI26emw, Definition 15.7]` under uniform
archimedean norm `‖ι z‖ = M⁻¹` and prime-indexed `EMWLocalData`:
- At every finite place `v`, unimodularity of `P₀` gives
  `max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)) = max (placeNorm v z) 1`;
- Summing over places above each prime `p ∈ S` using `∑_{v ∣ p} localWeight v = 1` yields
  `splitHeight E ζ z = Hfin + (1 / 2) * Real.log (1 + M ^ (-2 : ℤ))`.
-/

@[expose] public section

namespace BrocardFactorial
namespace EMW

noncomputable section

open scoped BigOperators NumberField
open IsDedekindDomain

variable {E : Type} [Field E] [NumberField E]

/-- Unimodularity of `P₀` preserves finite-place sup norms:
`max |z + 1|_v |ζ z + ζ⁻¹|_v = max |z|_v 1`. -/
theorem placeNorm_rowL_eq_max {ζ z : E} (hζ : IsPrimitiveRoot ζ 12)
    (v : HeightOneSpectrum (𝓞 E)) :
    max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)) = max (placeNorm v z) 1 := by
  let p : ℕ := primeBelow v
  have : Fact p.Prime := ⟨primeBelow_prime v⟩
  obtain ⟨ι, hι⟩ := exists_padic_embedding_inducing v p rfl
  rw [← hι (z + 1), ← hι (ζ * z + ζ⁻¹), ← hι z]
  simp only [map_add, map_mul, map_one, map_inv₀]
  have hζ12 : (ι ζ) ^ 12 = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have hζ_norm : ‖ι ζ‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 12 ≠ 0)).mp
    rw [← norm_pow, hζ12, norm_one, one_pow]
  have hζi_norm : ‖(ι ζ)⁻¹‖ = 1 := by rw [norm_inv, hζ_norm, inv_one]
  have hdet_norm : ‖(ι ζ)⁻¹ - ι ζ‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
    rw [← norm_pow, ← map_inv₀, ← map_sub, ← map_pow, (trace_and_det hζ).2,
      map_neg, map_one, norm_neg, norm_one, one_pow]
  apply le_antisymm
  · refine max_le ?_ ?_
    · calc ‖ι z + 1‖ ≤ max ‖ι z‖ ‖(1 : ℂ_[p])‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = max ‖ι z‖ 1 := by rw [norm_one]
    · calc ‖ι ζ * ι z + (ι ζ)⁻¹‖
          ≤ max ‖ι ζ * ι z‖ ‖(ι ζ)⁻¹‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = max ‖ι z‖ 1 := by rw [norm_mul, hζ_norm, one_mul, hζi_norm]
  · refine max_le ?_ ?_
    · have hid : ((ι ζ)⁻¹ - ι ζ) * ι z =
          (ι ζ)⁻¹ * (ι z + 1) - (ι ζ * ι z + (ι ζ)⁻¹) := by ring
      calc ‖ι z‖ = ‖((ι ζ)⁻¹ - ι ζ) * ι z‖ := by rw [norm_mul, hdet_norm, one_mul]
        _ = ‖(ι ζ)⁻¹ * (ι z + 1) + -(ι ζ * ι z + (ι ζ)⁻¹)‖ := by rw [← sub_eq_add_neg, hid]
        _ ≤ max ‖(ι ζ)⁻¹ * (ι z + 1)‖ ‖-(ι ζ * ι z + (ι ζ)⁻¹)‖ :=
          IsUltrametricDist.norm_add_le_max _ _
        _ = max ‖ι z + 1‖ ‖ι ζ * ι z + (ι ζ)⁻¹‖ := by rw [norm_neg, norm_mul, hζi_norm, one_mul]
    · have hid : (ι ζ)⁻¹ - ι ζ = (ι ζ * ι z + (ι ζ)⁻¹) - ι ζ * (ι z + 1) := by ring
      calc (1 : ℝ) = ‖(ι ζ)⁻¹ - ι ζ‖ := hdet_norm.symm
        _ = ‖(ι ζ * ι z + (ι ζ)⁻¹) + -(ι ζ * (ι z + 1))‖ := by rw [← sub_eq_add_neg, hid]
        _ ≤ max ‖ι ζ * ι z + (ι ζ)⁻¹‖ ‖-(ι ζ * (ι z + 1))‖ :=
          IsUltrametricDist.norm_add_le_max _ _
        _ = max ‖ι z + 1‖ ‖ι ζ * ι z + (ι ζ)⁻¹‖ := by
          rw [norm_neg, norm_mul, hζ_norm, one_mul, max_comm]

/-- Exact evaluation of `splitHeight E ζ z` from uniform complex norm `M⁻¹` and `EMWLocalData`. -/
theorem splitHeight_eq_Hfin_add {ζ z : E} {M : ℝ}
    {Z : ∀ (p : ℕ) [Fact p.Prime], Set ℂ_[p]} {q W L Hfin : ℝ}
    (hζ : IsPrimitiveRoot ζ 12) (hM : 0 < M)
    (hC : ∀ ι : E →+* ℂ, ‖ι z‖ = M⁻¹)
    (hCp : ∀ (p : ℕ) [Fact p.Prime] (ι : E →+* ℂ_[p]), ι z ∈ Z p)
    (hLocal : EMWLocalData Z q W L Hfin) :
    splitHeight E ζ z = Hfin + (1 / 2 : ℝ) * Real.log (1 + M ^ (-2 : ℤ)) := by
  classical
  obtain ⟨S, C, loss, pole, hS_prime, hLocal_p, _, _, hHfin⟩ := hLocal
  unfold splitHeight
  -- Archimedean term equals `(1/2) * log(1 + M^(-2))`
  have harch :
      letI : Fintype (E →+* ℂ) := Fintype.ofFinite _
      ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) *
        ∑ ι : E →+* ℂ, (1 / 2 : ℝ) * Real.log (‖ι z‖ ^ 2 + 1) =
      (1 / 2 : ℝ) * Real.log (1 + M ^ (-2 : ℤ)) := by
    let : Fintype (E →+* ℂ) := Fintype.ofFinite _
    have hpow : M⁻¹ ^ 2 + 1 = 1 + M ^ (-2 : ℤ) := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow, add_comm]
    have hcard : Fintype.card (E →+* ℂ) = Module.finrank ℚ E := by
      convert NumberField.Embeddings.card E ℂ
    have hfin_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
    calc ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) *
            ∑ ι : E →+* ℂ, (1 / 2 : ℝ) * Real.log (‖ι z‖ ^ 2 + 1)
        = ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) *
            ∑ _ι : E →+* ℂ, (1 / 2 : ℝ) * Real.log (1 + M ^ (-2 : ℤ)) := by
          congr 1
          refine Finset.sum_congr rfl fun ι _ => ?_
          rw [hC ι, hpow]
      _ = ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) *
            ((Module.finrank ℚ E : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + M ^ (-2 : ℤ)))) := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      _ = (1 / 2 : ℝ) * Real.log (1 + M ^ (-2 : ℤ)) := by
          field_simp [hfin_pos.ne']
  -- Finite-place term evaluation at each place `v`
  have hterm : ∀ v : HeightOneSpectrum (𝓞 E),
      Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹))) =
        pole (primeBelow v) * Real.log (primeBelow v) := by
    intro v
    rw [placeNorm_rowL_eq_max hζ v]
    let p : ℕ := primeBelow v
    have : Fact p.Prime := ⟨primeBelow_prime v⟩
    obtain ⟨ι, hι⟩ := exists_padic_embedding_inducing v p rfl
    rw [← hι z]
    exact ((hLocal_p p).2.2.2.2.2 (ι z) (hCp p ι)).1
  -- Finite support inside the union of places over `p ∈ S`
  let V : Finset (HeightOneSpectrum (𝓞 E)) :=
    S.biUnion (fun p => if hp : Nat.Prime p then (placesOver_finite (E := E) p hp).toFinset else ∅)
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 E) =>
      localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)))) ⊆
      (V : Set (HeightOneSpectrum (𝓞 E))) := by
    intro v hv
    rw [Function.mem_support] at hv
    rw [hterm v] at hv
    have hp_mem : primeBelow v ∈ S := by
      by_contra hnot
      have : Fact (primeBelow v).Prime := ⟨primeBelow_prime v⟩
      have h0 : pole (primeBelow v) = 0 := ((hLocal_p (primeBelow v)).2.2.2.1 hnot).2.2
      rw [h0, zero_mul, mul_zero] at hv
      exact hv rfl
    simp only [V, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
    refine ⟨primeBelow v, hp_mem, ?_⟩
    rw [dite_eq_left (primeBelow_prime v)]
    simp [Set.Finite.mem_toFinset]
  have hfin_sum :
      ∑ᶠ v : HeightOneSpectrum (𝓞 E),
        localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹))) =
      Hfin := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hdisj : Set.PairwiseDisjoint (S : Set ℕ)
        (fun p => if hp : Nat.Prime p then (placesOver_finite (E := E) p hp).toFinset else ∅) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [dite_eq_left (hS_prime p₁ hp₁), Set.Finite.mem_toFinset] at hv₁
      rw [dite_eq_left (hS_prime p₂ hp₂), Set.Finite.mem_toFinset] at hv₂
      exact hne (hv₁.symm.trans hv₂)
    rw [Finset.sum_biUnion hdisj, hHfin]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : Nat.Prime p := hS_prime p hp
    rw [dite_eq_left hpp]
    have hcongr :
        ∑ v ∈ (placesOver_finite (E := E) p hpp).toFinset,
          localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹))) =
        ∑ v ∈ (placesOver_finite (E := E) p hpp).toFinset,
          localWeight v * (pole p * Real.log p) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hterm v]
      have hv' : primeBelow v = p := ((placesOver_finite (E := E) p hpp).mem_toFinset).mp hv
      rw [hv']
    rw [hcongr, ← Finset.sum_mul, sum_localWeight_over_prime p hpp, one_mul]
  rw [harch, hfin_sum, add_comm]

end
end EMW
end BrocardFactorial
