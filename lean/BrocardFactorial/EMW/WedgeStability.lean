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
public import BrocardFactorial.EMW.SplitHeight
import BrocardFactorial.EMW.FieldSetup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Wedge Estimate and Stability Margin (`[OAI26emw, Lemma 15.8]`)

Proves `[OAI26emw, Lemma 15.8]` directly from the number-field product formula under primitive
`ζ₁₂`, uniform complex modulus `‖ι z‖ = M⁻¹ < 1` (`M > 1`), admissible integral flags, contact
bounds, and finite support:
- For any line `ℓ ⊂ E²` represented by a nonzero vector `ℓ`, the total active contact weight
  concentrated on `ℓ` satisfies
  `∑_{v ∈ V, α_v ∥ ℓ} localWeight v * c v ≤ splitHeight E ζ z + (1 / 2) * Real.log 2`;
- Consequently, whenever `c v ≤ w v ≤ C_stab * c v` (`C_stab ≥ 0`) everywhere, the stability
  margin satisfies
  `(1 / 2) * ∑_{v ∈ V} localWeight v * w v - ∑_{v ∈ V, α_v ∥ ℓ} localWeight v * w v
    ≥ (1 / 2) * ∑_{v ∈ V} localWeight v * c v - C_stab * (splitHeight E ζ z + (1 / 2) * log 2)`.
-/

@[expose] public section

namespace BrocardFactorial
namespace EMW

noncomputable section

open scoped BigOperators NumberField
open IsDedekindDomain

variable {E : Type} [Field E] [NumberField E]

private lemma localWeight_nonneg (v : HeightOneSpectrum (𝓞 E)) : 0 ≤ localWeight v := by
  unfold localWeight
  positivity

private lemma placeNorm_sub_le_max (v : HeightOneSpectrum (𝓞 E)) (x y : E) :
    placeNorm v (x - y) ≤ max (placeNorm v x) (placeNorm v y) := by
  have hp := placeNorm_props v
  have hneg : placeNorm v (-y) = placeNorm v y := by
    have h1 : placeNorm v (-1 : E) = 1 := by
      have hsq : placeNorm v (-1 : E) * placeNorm v (-1 : E) = 1 := by
        rw [← hp.2.2.2.1 (-1) (-1), neg_mul_neg, one_mul, hp.2.2.1]
      nlinarith [hp.1 (-1)]
    rw [show -y = (-1 : E) * y by ring, hp.2.2.2.1, h1, one_mul]
  rw [sub_eq_add_neg, ← hneg]
  exact hp.2.2.2.2.1 x (-y)

private lemma placeNorm_neg_one (v : HeightOneSpectrum (𝓞 E)) :
    placeNorm v (-1 : E) = 1 := by
  have hp := placeNorm_props v
  have hsq : placeNorm v (-1 : E) * placeNorm v (-1 : E) = 1 := by
    rw [← hp.2.2.2.1 (-1) (-1), neg_mul_neg, one_mul, hp.2.2.1]
  nlinarith [hp.1 (-1)]

private lemma placeNorm_pow (v : HeightOneSpectrum (𝓞 E)) (x : E) (n : ℕ) :
    placeNorm v (x ^ n) = (placeNorm v x) ^ n := by
  have hp := placeNorm_props v
  induction n with
  | zero => simp [hp.2.2.1]
  | succ n ih => rw [pow_succ, pow_succ, hp.2.2.2.1, ih]

private lemma placeNorm_root12 {t : E} (ht : t ^ 12 = 1) (v : HeightOneSpectrum (𝓞 E)) :
    placeNorm v t = 1 := by
  have hp := placeNorm_props v
  apply (pow_left_inj₀ (hp.1 t) zero_le_one (by decide : 12 ≠ 0)).mp
  rw [← placeNorm_pow, ht, hp.2.2.1, one_pow]

private lemma placeNorm_traceRing_le_one {ζ x : E} (hζ : IsPrimitiveRoot ζ 12)
    (hx : x ∈ traceRing ζ) (v : HeightOneSpectrum (𝓞 E)) :
    placeNorm v x ≤ 1 := by
  have hp := placeNorm_props v
  have h_int : IsIntegral ℤ x := by
    unfold traceRing at hx
    induction hx using Subring.closure_induction with
    | mem a ha =>
      obtain rfl := Set.mem_singleton_iff.mp ha
      refine ⟨Polynomial.X ^ 2 - Polynomial.C 3, ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C 3 (by norm_num)
      · simp [(trace_and_det hζ).1]
    | zero => exact isIntegral_zero
    | one => exact isIntegral_one
    | add _ _ _ _ ha hb => exact ha.add hb
    | neg _ _ ha => exact ha.neg
    | mul _ _ _ _ ha hb => exact ha.mul hb
  exact hp.2.2.2.2.2.1 x h_int

private lemma splitHeight_nonneg {ζ z : E} (hζ : IsPrimitiveRoot ζ 12) :
    0 ≤ splitHeight E ζ z := by
  unfold splitHeight
  apply add_nonneg
  · apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro ι _
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith [sq_nonneg ‖ι z‖]))
  · apply finsum_nonneg
    intro v
    rw [placeNorm_rowL_eq_max hζ v]
    exact mul_nonneg (localWeight_nonneg v) (Real.log_nonneg (le_max_right _ _))

/-- Wedge estimate (`[OAI26emw, Lemma 15.8]`): contact weight on any single line `ℓ` is at most
`splitHeight E ζ z + (1 / 2) * log 2`. -/
theorem wedge_line_concentration
    {ζ z : E} {M : ℝ} (hζ : IsPrimitiveRoot ζ 12) (hM : 1 < M)
    (hC : ∀ ι : E →+* ℂ, ‖ι z‖ = M⁻¹)
    (V : Finset (HeightOneSpectrum (𝓞 E)))
    (α β : HeightOneSpectrum (𝓞 E) → E × E)
    (c : HeightOneSpectrum (𝓞 E) → ℝ)
    (hdata : ∀ v ∈ V,
      (α v).1 ∈ traceRing ζ ∧ (α v).2 ∈ traceRing ζ ∧
      (β v).1 ∈ traceRing ζ ∧ (β v).2 ∈ traceRing ζ ∧
      ((α v).1 * (β v).2 - (α v).2 * (β v).1 = 1 ∨
        (α v).1 * (β v).2 - (α v).2 * (β v).1 = -1) ∧
      0 ≤ c v ∧
      (0 < c v → ∃ t : E, t ^ 12 = 1 ∧ (α v).1 * (ζ * t + ζ⁻¹) = (α v).2 * (t + 1)) ∧
      ∃ r s : E, r ≠ 0 ∧
        z + 1 = r * ((α v).1 + s * (β v).1) ∧
        ζ * z + ζ⁻¹ = r * ((α v).2 + s * (β v).2) ∧
        placeNorm v s ≤ Real.exp (-(c v)))
    (hfin_supp : Set.Finite (Function.support fun v : HeightOneSpectrum (𝓞 E) =>
      localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)))))
    (ℓ : E × E) (hℓ : ℓ ≠ (0, 0)) :
    letI := Classical.decEq E
    ∑ v ∈ V.filter (fun v => (α v).1 * ℓ.2 = (α v).2 * ℓ.1), localWeight v * c v ≤
      splitHeight E ζ z + (1 / 2 : ℝ) * Real.log 2 := by
  classical
  let V_line := V.filter (fun v => (α v).1 * ℓ.2 = (α v).2 * ℓ.1)
  let V_act := V_line.filter (fun v => 0 < c v)
  have hsum_eq : ∑ v ∈ V_line, localWeight v * c v = ∑ v ∈ V_act, localWeight v * c v := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro v hv hnot
    have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
    have hc_nn : 0 ≤ c v := (hdata v hvV).2.2.2.2.2.1
    have hc_not_pos : ¬ 0 < c v := fun hp => hnot (Finset.mem_filter.mpr ⟨hv, hp⟩)
    have hc0 : c v = 0 := le_antisymm (not_lt.mp hc_not_pos) hc_nn
    rw [hc0, mul_zero]
  rw [show ∑ v ∈ V.filter (fun v => (α v).1 * ℓ.2 = (α v).2 * ℓ.1), localWeight v * c v =
      ∑ v ∈ V_act, localWeight v * c v from by convert hsum_eq]
  by_cases hemp : V_act.Nonempty
  · obtain ⟨v₀, hv₀_act⟩ := hemp
    have hv₀_line : v₀ ∈ V_line := (Finset.mem_filter.mp hv₀_act).1
    have hv₀_V : v₀ ∈ V := (Finset.mem_filter.mp hv₀_line).1
    have hv₀_pos : 0 < c v₀ := (Finset.mem_filter.mp hv₀_act).2
    have hv₀_par : (α v₀).1 * ℓ.2 = (α v₀).2 * ℓ.1 := (Finset.mem_filter.mp hv₀_line).2
    obtain ⟨hα1, hα2, hβ1, hβ2, hdet0, _, hdir0, _⟩ := hdata v₀ hv₀_V
    obtain ⟨t₀, ht₀12, hflag0⟩ := hdir0 hv₀_pos
    set α₀ := α v₀
    have hdiff_ne : ζ - ζ⁻¹ ≠ 0 := by
      intro h0
      have hsq := (trace_and_det hζ).2
      have hneg : ζ⁻¹ - ζ = -(ζ - ζ⁻¹) := by ring
      rw [hneg, h0, neg_zero, zero_pow (by decide)] at hsq
      exact one_ne_zero (neg_eq_zero.mp hsq.symm)
    set lam : E := (ζ * α₀.1 - α₀.2) / (ζ - ζ⁻¹)
    have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by decide)
    have hζ_inv : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ_ne
    have hα₀1 : α₀.1 = lam * (t₀ + 1) := by
      dsimp only [lam]
      rw [div_mul_eq_mul_div, eq_div_iff hdiff_ne]
      linear_combination -hflag0
    have hα₀2 : α₀.2 = lam * (ζ * t₀ + ζ⁻¹) := by
      dsimp only [lam]
      rw [div_mul_eq_mul_div, eq_div_iff hdiff_ne]
      linear_combination -ζ * hflag0
    have hlam_ne : lam ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hα₀1 hα₀2
      rw [hα₀1, hα₀2] at hdet0
      rcases hdet0 with h | h <;> norm_num at h
    -- `placeNorm v lam = 1` at every finite place `v`
    have hlam_fin : ∀ v : HeightOneSpectrum (𝓞 E), placeNorm v lam = 1 := by
      intro v
      have hp := placeNorm_props v
      have hα_max : max (placeNorm v α₀.1) (placeNorm v α₀.2) = 1 := by
        apply le_antisymm
        · exact max_le (placeNorm_traceRing_le_one hζ hα1 v) (placeNorm_traceRing_le_one hζ hα2 v)
        · have hdet_norm : placeNorm v (α₀.1 * (β v₀).2 - α₀.2 * (β v₀).1) = 1 := by
            rcases hdet0 with h | h
            · rw [h, hp.2.2.1]
            · rw [h, placeNorm_neg_one]
          calc (1 : ℝ) = placeNorm v (α₀.1 * (β v₀).2 - α₀.2 * (β v₀).1) := hdet_norm.symm
            _ ≤ max (placeNorm v (α₀.1 * (β v₀).2)) (placeNorm v (α₀.2 * (β v₀).1)) :=
              placeNorm_sub_le_max v _ _
            _ ≤ max (placeNorm v α₀.1) (placeNorm v α₀.2) := by
              rw [hp.2.2.2.1, hp.2.2.2.1]
              exact max_le_max
                (mul_le_of_le_one_right (hp.1 _) (placeNorm_traceRing_le_one hζ hβ2 v))
                (mul_le_of_le_one_right (hp.1 _) (placeNorm_traceRing_le_one hζ hβ1 v))
      have hLt_max : max (placeNorm v (t₀ + 1)) (placeNorm v (ζ * t₀ + ζ⁻¹)) = 1 := by
        rw [placeNorm_rowL_eq_max hζ v, placeNorm_root12 ht₀12 v, max_self]
      have hprod_max : max (placeNorm v α₀.1) (placeNorm v α₀.2) =
          placeNorm v lam * max (placeNorm v (t₀ + 1)) (placeNorm v (ζ * t₀ + ζ⁻¹)) := by
        rw [hα₀1, hα₀2, hp.2.2.2.1, hp.2.2.2.1, mul_max_of_nonneg _ _ (hp.1 lam)]
      rw [hα_max, hLt_max, mul_one] at hprod_max
      exact hprod_max.symm
    -- Hence archimedean log-average of `lam` is `0`
    have hlam_arch :
        letI : Fintype (E →+* ℂ) := Fintype.ofFinite _
        ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) * ∑ ι : E →+* ℂ, Real.log ‖ι lam‖ = 0 := by
      have hpf := (log_product_formula hlam_ne).2
      have hfin0 : ∑ᶠ v : HeightOneSpectrum (𝓞 E), localWeight v * Real.log (placeNorm v lam) = 0 := by
        have hzero : ∀ v : HeightOneSpectrum (𝓞 E), localWeight v * Real.log (placeNorm v lam) = 0 := by
          intro v; rw [hlam_fin v, Real.log_one, mul_zero]
        simp [hzero]
      rw [hfin0, add_zero] at hpf
      exact hpf
    -- Define `Δ = det(L(z), α₀) = lam * (z - t₀) * (ζ⁻¹ - ζ)`
    set Δ : E := (z + 1) * α₀.2 - (ζ * z + ζ⁻¹) * α₀.1
    have hΔ_eq : Δ = lam * (z - t₀) * (ζ⁻¹ - ζ) := by
      dsimp only [Δ]
      rw [hα₀1, hα₀2]
      ring
    have hΔ_ne : Δ ≠ 0 := by
      rw [hΔ_eq]
      have hz_ne_t₀ : z - t₀ ≠ 0 := by
        intro h0
        have heq : z = t₀ := sub_eq_zero.mp h0
        let ι : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
        have h1 : ‖ι z‖ = M⁻¹ := hC ι
        have ht12 : (ι t₀) ^ 12 = 1 := by rw [← map_pow, ht₀12, map_one]
        have h2 : ‖ι t₀‖ = 1 := by
          apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 12 ≠ 0)).mp
          rw [← norm_pow, ht12, norm_one, one_pow]
        rw [heq] at h1
        have : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM
        linarith
      have hdiff_ne' : ζ⁻¹ - ζ ≠ 0 := by
        intro h0; apply hdiff_ne; linear_combination -h0
      exact mul_ne_zero (mul_ne_zero hlam_ne hz_ne_t₀) hdiff_ne'
    -- Archimedean upper bound on `log ‖ι Δ‖`
    have hΔ_arch :
        letI : Fintype (E →+* ℂ) := Fintype.ofFinite _
        ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) * ∑ ι : E →+* ℂ, Real.log ‖ι Δ‖ ≤
          ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) *
            ∑ ι : E →+* ℂ, (1 / 2 : ℝ) * Real.log (‖ι z‖ ^ 2 + 1) +
          (1 / 2 : ℝ) * Real.log 2 := by
      let : Fintype (E →+* ℂ) := Fintype.ofFinite _
      have hpt : ∀ ι : E →+* ℂ,
          Real.log ‖ι Δ‖ ≤ Real.log ‖ι lam‖ + (1 / 2 : ℝ) * Real.log (‖ι z‖ ^ 2 + 1) +
            (1 / 2 : ℝ) * Real.log 2 := by
        intro ι
        have hdet1 : ‖ι (ζ⁻¹ - ζ)‖ = 1 := by
          apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
          rw [← norm_pow, ← map_pow, (trace_and_det hζ).2, map_neg, map_one, norm_neg, norm_one, one_pow]
        have ht1 : ‖ι t₀‖ = 1 := by
          apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 12 ≠ 0)).mp
          rw [← norm_pow, ← map_pow, ht₀12, map_one, norm_one, one_pow]
        have hlam_pos : 0 < ‖ι lam‖ := norm_pos_iff.mpr (map_ne_zero_iff ι ι.injective |>.mpr hlam_ne)
        have hΔ_pos : 0 < ‖ι Δ‖ := norm_pos_iff.mpr (map_ne_zero_iff ι ι.injective |>.mpr hΔ_ne)
        have hzt_le : ‖ι z - ι t₀‖ ≤ Real.sqrt (2 * (‖ι z‖ ^ 2 + 1)) := by
          rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
          have htri : ‖ι z - ι t₀‖ ≤ ‖ι z‖ + 1 := by
            calc ‖ι z - ι t₀‖ ≤ ‖ι z‖ + ‖ι t₀‖ := norm_sub_le _ _
              _ = ‖ι z‖ + 1 := by rw [ht1]
          nlinarith [sq_nonneg (‖ι z‖ - 1), norm_nonneg (ι z - ι t₀)]
        have hnorm_le : ‖ι Δ‖ ≤ ‖ι lam‖ * Real.sqrt (2 * (‖ι z‖ ^ 2 + 1)) := by
          rw [hΔ_eq, map_mul, map_mul, map_sub, norm_mul, norm_mul, hdet1, mul_one]
          exact mul_le_mul_of_nonneg_left hzt_le (norm_nonneg _)
        have hlog_le := Real.log_le_log hΔ_pos hnorm_le
        rw [Real.log_mul hlam_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
          Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)] at hlog_le
        linarith
      have hcard : Fintype.card (E →+* ℂ) = Module.finrank ℚ E := by
        convert NumberField.Embeddings.card E ℂ
      have hfin_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
        exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
      have hsum_le :
          ∑ ι : E →+* ℂ, Real.log ‖ι Δ‖ ≤
            (∑ ι : E →+* ℂ, Real.log ‖ι lam‖) +
            (∑ ι : E →+* ℂ, (1 / 2 : ℝ) * Real.log (‖ι z‖ ^ 2 + 1)) +
            (Module.finrank ℚ E : ℝ) * ((1 / 2 : ℝ) * Real.log 2) := by
        calc ∑ ι : E →+* ℂ, Real.log ‖ι Δ‖
            ≤ ∑ ι : E →+* ℂ, (Real.log ‖ι lam‖ + (1 / 2 : ℝ) * Real.log (‖ι z‖ ^ 2 + 1) +
                (1 / 2 : ℝ) * Real.log 2) := Finset.sum_le_sum (fun ι _ => hpt ι)
          _ = (∑ ι : E →+* ℂ, Real.log ‖ι lam‖) +
              (∑ ι : E →+* ℂ, (1 / 2 : ℝ) * Real.log (‖ι z‖ ^ 2 + 1)) +
              ∑ _ι : E →+* ℂ, (1 / 2 : ℝ) * Real.log 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (Module.finrank ℚ E : ℝ) by positivity)
      have hsimp :
          (1 / (Module.finrank ℚ E : ℝ)) *
            ((∑ ι : E →+* ℂ, Real.log ‖ι lam‖) +
              (∑ ι : E →+* ℂ, (1 / 2 : ℝ) * Real.log (‖ι z‖ ^ 2 + 1)) +
              (Module.finrank ℚ E : ℝ) * ((1 / 2 : ℝ) * Real.log 2)) =
          (1 / (Module.finrank ℚ E : ℝ)) * (∑ ι : E →+* ℂ, Real.log ‖ι lam‖) +
          (1 / (Module.finrank ℚ E : ℝ)) * (∑ ι : E →+* ℂ, (1 / 2 : ℝ) * Real.log (‖ι z‖ ^ 2 + 1)) +
          (1 / 2 : ℝ) * Real.log 2 := by
        field_simp [hfin_pos.ne']
      rw [hsimp, hlam_arch, zero_add] at hmul
      exact hmul
    -- Finite-place upper bounds on `log (placeNorm v Δ)`
    have hΔ_fin_all : ∀ v : HeightOneSpectrum (𝓞 E),
        Real.log (placeNorm v Δ) ≤
          Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹))) := by
      intro v
      have hp := placeNorm_props v
      have hpos : 0 < placeNorm v Δ := lt_of_le_of_ne (hp.1 Δ) (Ne.symm (mt (hp.2.2.2.2.2.2 Δ).mp hΔ_ne))
      apply Real.log_le_log hpos
      calc placeNorm v Δ
          ≤ max (placeNorm v ((z + 1) * α₀.2)) (placeNorm v ((ζ * z + ζ⁻¹) * α₀.1)) :=
            placeNorm_sub_le_max v _ _
        _ ≤ max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)) := by
            rw [hp.2.2.2.1, hp.2.2.2.1]
            exact max_le_max
              (mul_le_of_le_one_right (hp.1 _) (placeNorm_traceRing_le_one hζ hα2 v))
              (mul_le_of_le_one_right (hp.1 _) (placeNorm_traceRing_le_one hζ hα1 v))
    have hΔ_fin_act : ∀ v ∈ V_act,
        Real.log (placeNorm v Δ) ≤
          Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹))) - c v := by
      intro v hv
      have hv_line : v ∈ V_line := (Finset.mem_filter.mp hv).1
      have hv_V : v ∈ V := (Finset.mem_filter.mp hv_line).1
      have hv_par : (α v).1 * ℓ.2 = (α v).2 * ℓ.1 := (Finset.mem_filter.mp hv_line).2
      obtain ⟨_, _, hβv1, hβv2, hdetv, _, _, r, s, _, hz1, hz2, hs_le⟩ := hdata v hv_V
      have hp := placeNorm_props v
      -- Parallelism `(α v).1 * α₀.2 = (α v).2 * α₀.1` from `ℓ ≠ (0, 0)`
      have hpar0 : (α v).1 * α₀.2 = (α v).2 * α₀.1 := by
        by_cases hℓ1 : ℓ.1 = 0
        · have hℓ2 : ℓ.2 ≠ 0 := fun h2 => hℓ (Prod.ext hℓ1 h2)
          have h1 : (α v).1 = 0 := (mul_eq_zero.mp (by rw [hv_par, hℓ1, mul_zero])).resolve_right hℓ2
          have h2 : α₀.1 = 0 := (mul_eq_zero.mp (by rw [hv₀_par, hℓ1, mul_zero])).resolve_right hℓ2
          rw [h1, h2, zero_mul, mul_zero]
        · apply mul_right_cancel₀ hℓ1
          calc (α v).1 * α₀.2 * ℓ.1 = (α v).1 * (α₀.2 * ℓ.1) := by ring
            _ = (α v).1 * (α₀.1 * ℓ.2) := by rw [← hv₀_par]
            _ = ((α v).1 * ℓ.2) * α₀.1 := by ring
            _ = ((α v).2 * ℓ.1) * α₀.1 := by rw [hv_par]
            _ = (α v).2 * α₀.1 * ℓ.1 := by ring
      have hΔ_fact : Δ = r * s * ((β v).1 * α₀.2 - (β v).2 * α₀.1) := by
        dsimp only [Δ]
        rw [hz1, hz2]
        linear_combination r * hpar0
      have hr_le : placeNorm v r ≤ max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)) := by
        have hr_eq : (z + 1) * (β v).2 - (ζ * z + ζ⁻¹) * (β v).1 =
            r * ((α v).1 * (β v).2 - (α v).2 * (β v).1) := by
          rw [hz1, hz2]; ring
        have hr_norm : placeNorm v r =
            placeNorm v ((z + 1) * (β v).2 - (ζ * z + ζ⁻¹) * (β v).1) := by
          rw [hr_eq, hp.2.2.2.1]
          rcases hdetv with h | h
          · rw [h, hp.2.2.1, mul_one]
          · rw [h, placeNorm_neg_one, mul_one]
        rw [hr_norm]
        calc placeNorm v ((z + 1) * (β v).2 - (ζ * z + ζ⁻¹) * (β v).1)
            ≤ max (placeNorm v ((z + 1) * (β v).2)) (placeNorm v ((ζ * z + ζ⁻¹) * (β v).1)) :=
              placeNorm_sub_le_max v _ _
          _ ≤ max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)) := by
              rw [hp.2.2.2.1, hp.2.2.2.1]
              exact max_le_max
                (mul_le_of_le_one_right (hp.1 _) (placeNorm_traceRing_le_one hζ hβv2 v))
                (mul_le_of_le_one_right (hp.1 _) (placeNorm_traceRing_le_one hζ hβv1 v))
      have hβ_le : placeNorm v ((β v).1 * α₀.2 - (β v).2 * α₀.1) ≤ 1 := by
        calc placeNorm v ((β v).1 * α₀.2 - (β v).2 * α₀.1)
            ≤ max (placeNorm v ((β v).1 * α₀.2)) (placeNorm v ((β v).2 * α₀.1)) :=
              placeNorm_sub_le_max v _ _
          _ ≤ 1 := by
              rw [hp.2.2.2.1, hp.2.2.2.1]
              exact max_le
                ((mul_le_of_le_one_right (hp.1 _) (placeNorm_traceRing_le_one hζ hα2 v)).trans
                  (placeNorm_traceRing_le_one hζ hβv1 v))
                ((mul_le_of_le_one_right (hp.1 _) (placeNorm_traceRing_le_one hζ hα1 v)).trans
                  (placeNorm_traceRing_le_one hζ hβv2 v))
      have hΔ_le : placeNorm v Δ ≤
          max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)) * Real.exp (-(c v)) := by
        rw [hΔ_fact, hp.2.2.2.1, hp.2.2.2.1]
        calc placeNorm v r * placeNorm v s * placeNorm v ((β v).1 * α₀.2 - (β v).2 * α₀.1)
            ≤ placeNorm v r * placeNorm v s :=
              mul_le_of_le_one_right (mul_nonneg (hp.1 _) (hp.1 _)) hβ_le
          _ ≤ max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)) * Real.exp (-(c v)) :=
              mul_le_mul hr_le hs_le (hp.1 _) (le_trans (hp.1 _) hr_le)
      have hpos : 0 < placeNorm v Δ := lt_of_le_of_ne (hp.1 Δ) (Ne.symm (mt (hp.2.2.2.2.2.2 Δ).mp hΔ_ne))
      have hmax_pos : 0 < max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)) := by
        rw [placeNorm_rowL_eq_max hζ v]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hlog := Real.log_le_log hpos hΔ_le
      rw [Real.log_mul hmax_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      linarith
    -- Sum over all finite places using a common finite support
    obtain ⟨hΔ_supp, hΔ_pf⟩ := log_product_formula hΔ_ne
    let U : Finset (HeightOneSpectrum (𝓞 E)) :=
      hΔ_supp.toFinset ∪ hfin_supp.toFinset ∪ V_act
    have hsum_Δ :
        ∑ᶠ v : HeightOneSpectrum (𝓞 E), localWeight v * Real.log (placeNorm v Δ) =
        ∑ v ∈ U, localWeight v * Real.log (placeNorm v Δ) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      simp only [U, Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
      exact Or.inl (Or.inl hv)
    have hsum_H :
        ∑ᶠ v : HeightOneSpectrum (𝓞 E),
          localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹))) =
        ∑ v ∈ U,
          localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹))) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      simp only [U, Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
      exact Or.inl (Or.inr hv)
    have hV_sub_U : V_act ⊆ U := Finset.subset_union_right
    have hfin_ineq :
        ∑ v ∈ U, localWeight v * Real.log (placeNorm v Δ) ≤
          (∑ v ∈ U, localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)))) -
          ∑ v ∈ V_act, localWeight v * c v := by
      have hsplit :
          (∑ v ∈ U, localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)))) -
          ∑ v ∈ V_act, localWeight v * c v =
          ∑ v ∈ U, (localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹))) -
            if v ∈ V_act then localWeight v * c v else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hV_sub_U]
      rw [hsplit]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with hv
      · have h := mul_le_mul_of_nonneg_left (hΔ_fin_act v hv) (localWeight_nonneg v)
        linarith
      · rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (hΔ_fin_all v) (localWeight_nonneg v)
    unfold splitHeight
    rw [hsum_Δ] at hΔ_pf
    rw [hsum_H]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
    have hsh := splitHeight_nonneg (E := E) (z := z) hζ
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith

/-- Stability margin lower bound (`[OAI26emw, Lemma 15.8]` second assertion). -/
theorem stability_margin_lower_bound
    {ζ z : E} {M C_stab : ℝ} (hζ : IsPrimitiveRoot ζ 12) (hM : 1 < M) (hCs : 0 ≤ C_stab)
    (hC : ∀ ι : E →+* ℂ, ‖ι z‖ = M⁻¹)
    (V : Finset (HeightOneSpectrum (𝓞 E)))
    (α β : HeightOneSpectrum (𝓞 E) → E × E)
    (w c : HeightOneSpectrum (𝓞 E) → ℝ)
    (hwc : ∀ v ∈ V, c v ≤ w v ∧ w v ≤ C_stab * c v)
    (hdata : ∀ v ∈ V,
      (α v).1 ∈ traceRing ζ ∧ (α v).2 ∈ traceRing ζ ∧
      (β v).1 ∈ traceRing ζ ∧ (β v).2 ∈ traceRing ζ ∧
      ((α v).1 * (β v).2 - (α v).2 * (β v).1 = 1 ∨
        (α v).1 * (β v).2 - (α v).2 * (β v).1 = -1) ∧
      0 ≤ c v ∧
      (0 < c v → ∃ t : E, t ^ 12 = 1 ∧ (α v).1 * (ζ * t + ζ⁻¹) = (α v).2 * (t + 1)) ∧
      ∃ r s : E, r ≠ 0 ∧
        z + 1 = r * ((α v).1 + s * (β v).1) ∧
        ζ * z + ζ⁻¹ = r * ((α v).2 + s * (β v).2) ∧
        placeNorm v s ≤ Real.exp (-(c v)))
    (hfin_supp : Set.Finite (Function.support fun v : HeightOneSpectrum (𝓞 E) =>
      localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)))))
    (ℓ : E × E) (hℓ : ℓ ≠ (0, 0)) :
    letI := Classical.decEq E
    (1 / 2 : ℝ) * (∑ v ∈ V, localWeight v * c v) -
      C_stab * (splitHeight E ζ z + (1 / 2 : ℝ) * Real.log 2) ≤
    (1 / 2 : ℝ) * (∑ v ∈ V, localWeight v * w v) -
      ∑ v ∈ V.filter (fun v => (α v).1 * ℓ.2 = (α v).2 * ℓ.1), localWeight v * w v := by
  classical
  have h1 : ∑ v ∈ V, localWeight v * c v ≤ ∑ v ∈ V, localWeight v * w v :=
    Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hwc v hv).1 (localWeight_nonneg v)
  have h2 :
      ∑ v ∈ V.filter (fun v => (α v).1 * ℓ.2 = (α v).2 * ℓ.1), localWeight v * w v ≤
      C_stab * ∑ v ∈ V.filter (fun v => (α v).1 * ℓ.2 = (α v).2 * ℓ.1), localWeight v * c v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
    calc localWeight v * w v ≤ localWeight v * (C_stab * c v) :=
          mul_le_mul_of_nonneg_left (hwc v hvV).2 (localWeight_nonneg v)
      _ = C_stab * (localWeight v * c v) := by ring
  have h3 := wedge_line_concentration hζ hM hC V α β c hdata hfin_supp ℓ hℓ
  have h4 := mul_le_mul_of_nonneg_left h3 hCs
  linarith

end
end EMW
end BrocardFactorial
