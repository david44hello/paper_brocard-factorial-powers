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

public import BrocardFactorial.EMWExternal
public import BrocardFactorial.EMW.Defs
import BrocardFactorial.EMW.FieldSetup
import BrocardFactorial.EMW.GaloisCosets
import BrocardFactorial.EMW.PlacesAndNorms
import BrocardFactorial.EMW.SplitHeight
import BrocardFactorial.EMW.ScoreIntegral
import BrocardFactorial.EMW.WedgeStability
import BrocardFactorial.JetTransfer
import Mathlib.Tactic

/-!
# Assembly: Deriving `EMWExternalInput` from Printed `[OAI26emw]` Input (`EMWPrintedInput`)

Assembles `FieldSetup`, `GaloisCosets`, `PlacesAndNorms`, `SplitHeight`, `ScoreIntegral`,
`WedgeStability`, and `JetTransfer.realize_place` to prove `EMWExternalInput` from
`EMWPrintedInput` without modifying any downstream spectral or headline proof file.
-/

@[expose] public section

namespace BrocardFactorial
namespace EMW

noncomputable section

open scoped BigOperators NumberField
open IsDedekindDomain

/-- Derives the prime-indexed spectral interface `EMWExternalInput` from the strictly printed
placewise `[OAI26emw]` input `EMWPrintedInput` (`Lemma 2.7`, `Def. 2.8`, `§15.4`, `Theorem 3.5`,
`Def. 3.6`, `Lemma 15.9` eq. `(15.6)`). -/
public theorem emwExternalInput_of_printed_emw (hEMW : EMWPrintedInput) :
    EMWExternalInput := by
  classical
  obtain ⟨P, hSpectral⟩ := hEMW
  intro E _ _ _ _ ζ z k M Z q W L Hfin b Θ hζ hk2 hfin hz0 hM4 hC hCp hLocal hq1 hq2 hbΘ
  dsimp only
  intro hStab
  have : NumberField E := ⟨⟩
  obtain ⟨S, C, loss, pole, hS_prime, hLocal_p, hW, hL, hHfin⟩ := hLocal
  set t : ℝ := (2 / Real.sqrt 3) * Real.sqrt (q * (2 - q))
  set R : ℝ := 8 * b / 3 - 1 / b
  set B : ℝ := Real.log (8 * b ^ 2 / 3)
  set J : ℝ := (4 / Real.sqrt 3) * Real.sqrt (q * (2 - q)) - 2 / b
  set a : ℝ := 3 / (8 * b)
  have ht_bounds := weight_mult_bounds hq1 hq2
  have ht_pos : 0 < t := by linarith [ht_bounds.1]
  have hM1 : 1 < M := by linarith
  have hMpos : 0 < M := by linarith
  have hε_nn : 0 ≤ 2 / M := by positivity
  have hε_le : 2 / M ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hMpos (by norm_num)]
    linarith
  have hb_cases : b = Real.sqrt 3 ∨ b = bStar := by
    rcases hbΘ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hb_gt : 3 / 2 < b := by
    rcases hb_cases with rfl | rfl
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · unfold bStar
      have : (1 / 2 : ℝ) < Real.sqrt (5 / 8) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hab : a < b := by
    dsimp only [a]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hR_eq : 1 / a - 1 / b = R := by
    dsimp only [a, R]
    have hb_ne : b ≠ 0 := by linarith
    field_simp [hb_ne]
  -- Finite set of places above `S`
  let V : Finset (HeightOneSpectrum (𝓞 E)) :=
    S.biUnion (fun p => if hp : Nat.Prime p then (placesOver_finite (E := E) p hp).toFinset else ∅)
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ)
      (fun p => if hp : Nat.Prime p then (placesOver_finite (E := E) p hp).toFinset else ∅) := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [dite_eq_left (hS_prime p₁ hp₁), Set.Finite.mem_toFinset] at hv₁
    rw [dite_eq_left (hS_prime p₂ hp₂), Set.Finite.mem_toFinset] at hv₂
    exact hne (hv₁.symm.trans hv₂)
  have hsum_by_prime : ∀ f : ℕ → ℝ,
      ∑ v ∈ V, localWeight v * f (primeBelow v) = ∑ p ∈ S, f p := by
    intro f
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : Nat.Prime p := hS_prime p hp
    rw [dite_eq_left hpp]
    have hcongr :
        ∑ v ∈ (placesOver_finite (E := E) p hpp).toFinset,
          localWeight v * f (primeBelow v) =
        ∑ v ∈ (placesOver_finite (E := E) p hpp).toFinset,
          localWeight v * f p := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [((placesOver_finite (E := E) p hpp).mem_toFinset).mp hv]
    rw [hcongr, ← Finset.sum_mul, sum_localWeight_over_prime p hpp, one_mul]
  -- Placewise weights, contact bounds, and jet bounds
  let c : HeightOneSpectrum (𝓞 E) → ℝ := fun v => C (primeBelow v) * Real.log (primeBelow v)
  let d : HeightOneSpectrum (𝓞 E) → ℝ :=
    fun v => (q * C (primeBelow v) - loss (primeBelow v)) * Real.log (primeBelow v)
  let w : HeightOneSpectrum (𝓞 E) → ℝ := fun v => t * c v
  -- Construct one global integral flag `(α v, β v)` and `(r v, s v)` per finite place via `realize_place`
  have hrealize : ∀ v : HeightOneSpectrum (𝓞 E),
      ∃ x y u_e v_e r s : E,
        x ∈ traceRing ζ ∧ y ∈ traceRing ζ ∧ u_e ∈ traceRing ζ ∧ v_e ∈ traceRing ζ ∧
        (x * v_e - y * u_e = 1 ∨ x * v_e - y * u_e = -1) ∧ r ≠ 0 ∧
        (0 < C (primeBelow v) → ∃ t_r : E, t_r ^ 12 = 1 ∧ x * (ζ * t_r + ζ⁻¹) = y * (t_r + 1)) ∧
        z + 1 = r * (x + s * u_e) ∧ ζ * z + ζ⁻¹ = r * (y + s * v_e) ∧
        placeNorm v s ≤ Real.exp (-(c v)) ∧
        ∀ (p : ℕ) [Fact p.Prime], p = primeBelow v →
          ∀ j : E →+* ℂ_[p], (∀ a_e : E, ‖j a_e‖ = placeNorm v a_e) →
            ∃ x_alg : LocalAlg p, (x_alg : ℂ_[p]) = j s ∧
              ∀ (Z_a : (P p).A) (bs : (P p).B),
                (P p).T.f x_alg = (P p).J.i Z_a + (P p).J.i (P p).J.ξ * bs →
                (P p).J.G Z_a = ‖j s‖ →
                ‖(P p).J.θ bs‖ ≤ Real.exp (-(d v)) := by
    intro v
    let p₀ : ℕ := primeBelow v
    have : Fact p₀.Prime := ⟨primeBelow_prime v⟩
    obtain ⟨i₀, hi₀⟩ := exists_padic_embedding_inducing v p₀ rfl
    have hloc := hLocal_p p₀
    obtain ⟨x, y, u_e, v_e, r, s, hx, hy, hu, hv_e, hdet, hr0, hdir, h1, h2, hall⟩ :=
      realize_place (p := p₀) hζ hz0 i₀ hloc.1 hloc.2.1 hloc.2.2.2.2.1
        (fun j => (hloc.2.2.2.2.2 (j z) (hCp p₀ j)).2)
    have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast (primeBelow_prime v).pos
    refine ⟨x, y, u_e, v_e, r, s, hx, hy, hu, hv_e, hdet, hr0, hdir, h1, h2, ?_, ?_⟩
    · have hself := (hall i₀ (fun _ => rfl)).1
      rw [hi₀ s] at hself
      have hexp : (p₀ : ℝ) ^ (-C p₀) = Real.exp (-(c v)) := by
        dsimp only [c, p₀]
        rw [Real.rpow_def_of_pos hp₀_pos]
        congr 1; ring
      exact hexp ▸ hself
    · intro p _ hp_eq j hj
      subst hp_eq
      have hj_eq : ∀ a_e : E, ‖j a_e‖ = ‖i₀ a_e‖ := fun a_e => (hj a_e).trans (hi₀ a_e).symm
      have hjet := (hall j hj_eq).2
      obtain ⟨x_alg, hx_alg, hbound⟩ :=
        hjet (P p₀).A (P p₀).B (P p₀).J (P p₀).Knr (P p₀).hKnr (P p₀).T
      refine ⟨x_alg, hx_alg, fun Z_a bs hdec hG => ?_⟩
      have hexp : (p₀ : ℝ) ^ (-(q * C p₀ - loss p₀)) = Real.exp (-(d v)) := by
        dsimp only [d, p₀]
        rw [Real.rpow_def_of_pos hp₀_pos]
        congr 1; ring
      exact hexp ▸ hbound Z_a bs hdec hG
  let α : HeightOneSpectrum (𝓞 E) → E × E :=
    fun v => ((hrealize v).choose, (hrealize v).choose_spec.choose)
  let β : HeightOneSpectrum (𝓞 E) → E × E :=
    fun v => ((hrealize v).choose_spec.choose_spec.choose,
              (hrealize v).choose_spec.choose_spec.choose_spec.choose)
  -- Check all placewise properties
  have hplace_data : ∀ v : HeightOneSpectrum (𝓞 E),
      (α v).1 ∈ traceRing ζ ∧ (α v).2 ∈ traceRing ζ ∧
      (β v).1 ∈ traceRing ζ ∧ (β v).2 ∈ traceRing ζ ∧
      ((α v).1 * (β v).2 - (α v).2 * (β v).1 = 1 ∨
        (α v).1 * (β v).2 - (α v).2 * (β v).1 = -1) ∧
      0 ≤ w v ∧ 0 ≤ c v ∧ d v ≤ c v ∧
      (v ∉ V → w v = 0 ∧ c v = 0 ∧ d v = 0) ∧
      (0 < w v → ∃ t_r : E, t_r ^ 12 = 1 ∧ (α v).1 * (ζ * t_r + ζ⁻¹) = (α v).2 * (t_r + 1)) ∧
      ∃ r s : E, r ≠ 0 ∧
        z + 1 = r * ((α v).1 + s * (β v).1) ∧
        ζ * z + ζ⁻¹ = r * ((α v).2 + s * (β v).2) ∧
        placeNorm v s ≤ Real.exp (-(c v)) ∧
        ∀ (p : ℕ) [Fact p.Prime], p = primeBelow v →
          ∀ j : E →+* ℂ_[p], (∀ a_e : E, ‖j a_e‖ = placeNorm v a_e) →
            ∃ x_alg : LocalAlg p, (x_alg : ℂ_[p]) = j s ∧
              ∀ (Z_a : (P p).A) (bs : (P p).B),
                (P p).T.f x_alg = (P p).J.i Z_a + (P p).J.i (P p).J.ξ * bs →
                (P p).J.G Z_a = ‖j s‖ →
                ‖(P p).J.θ bs‖ ≤ Real.exp (-(d v)) := by
    intro v
    have hsp := (hrealize v).choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨r, s, hx, hy, hu, hv_e, hdet, hr0, hdir, h1, h2, hs_le, hjet⟩ := hsp
    have : Fact (primeBelow v).Prime := ⟨primeBelow_prime v⟩
    have hloc := hLocal_p (primeBelow v)
    have hlogp_pos : 0 < Real.log (primeBelow v : ℝ) :=
      Real.log_pos (by exact_mod_cast (primeBelow_prime v).one_lt)
    have hc_nn : 0 ≤ c v := mul_nonneg hloc.1 hlogp_pos.le
    have hw_nn : 0 ≤ w v := mul_nonneg ht_pos.le hc_nn
    have hd_le_c : d v ≤ c v := by
      dsimp only [d, c]
      apply mul_le_mul_of_nonneg_right _ hlogp_pos.le
      nlinarith [hloc.1, hloc.2.1]
    have hnotV : v ∉ V → w v = 0 ∧ c v = 0 ∧ d v = 0 := by
      intro hnv
      have hp_notS : primeBelow v ∉ S := by
        intro hpS
        apply hnv
        simp only [V, Finset.mem_biUnion]
        refine ⟨primeBelow v, hpS, ?_⟩
        rw [dite_eq_left (primeBelow_prime v)]
        simp [Set.Finite.mem_toFinset]
      obtain ⟨hC0, hL0, _⟩ := hloc.2.2.2.1 hp_notS
      refine ⟨?_, ?_, ?_⟩ <;> simp [w, c, d, hC0, hL0]
    have hw_dir : 0 < w v → ∃ t_r : E, t_r ^ 12 = 1 ∧
        (α v).1 * (ζ * t_r + ζ⁻¹) = (α v).2 * (t_r + 1) := by
      intro hwpos
      have hCpos : 0 < C (primeBelow v) := by
        by_contra hle
        have hC0 : C (primeBelow v) = 0 := le_antisymm (not_lt.mp hle) hloc.1
        simp [w, c, hC0] at hwpos
      exact hdir hCpos
    exact ⟨hx, hy, hu, hv_e, hdet, hw_nn, hc_nn, hd_le_c, hnotV, hw_dir,
      ⟨r, s, hr0, h1, h2, hs_le, hjet⟩⟩
  -- Split height identity and finite support for WedgeStability
  have hsh := splitHeight_eq_Hfin_add (E := E) hζ hMpos hC hCp
    ⟨S, C, loss, pole, hS_prime, hLocal_p, hW, hL, hHfin⟩
  have hfin_supp : Set.Finite (Function.support fun v : HeightOneSpectrum (𝓞 E) =>
      localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)))) := by
    refine (V : Set (HeightOneSpectrum (𝓞 E))).toFinite.subset ?_
    intro v hv
    rw [Function.mem_support, placeNorm_rowL_eq_max hζ v] at hv
    have : Fact (primeBelow v).Prime := ⟨primeBelow_prime v⟩
    obtain ⟨ι, hι⟩ := exists_padic_embedding_inducing v (primeBelow v) rfl
    rw [← hι z, ((hLocal_p (primeBelow v)).2.2.2.2.2 (ι z) (hCp (primeBelow v) ι)).1] at hv
    have hpS : primeBelow v ∈ S := by
      by_contra hnot
      have h0 : pole (primeBelow v) = 0 := ((hLocal_p (primeBelow v)).2.2.2.1 hnot).2.2
      rw [h0, zero_mul, mul_zero] at hv
      exact hv rfl
    simp only [V, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
    refine ⟨primeBelow v, hpS, ?_⟩
    rw [dite_eq_left (primeBelow_prime v)]
    simp [Set.Finite.mem_toFinset]
  -- Sum identities over `V`
  have hsum_c : ∑ v ∈ V, localWeight v * c v = W := by
    simpa [c, hW] using hsum_by_prime (fun p => C p * Real.log p)
  have hsum_w : ∑ v ∈ V, localWeight v * w v = t * W := by
    have : ∑ v ∈ V, localWeight v * w v = t * ∑ v ∈ V, localWeight v * c v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [w]; ring
    rw [this, hsum_c]
  -- Stability margin via `WedgeStability.stability_margin_lower_bound`
  have hStab_place : ∀ ℓ : E × E, ℓ ≠ (0, 0) →
      letI := Classical.decEq E
      R / 2 < (1 / 2) * (∑ v ∈ V, localWeight v * w v) -
        ∑ v ∈ V.filter (fun v => (α v).1 * ℓ.2 = (α v).2 * ℓ.1), localWeight v * w v := by
    intro ℓ hℓ
    have hbound := stability_margin_lower_bound (E := E) hζ hM1 ht_pos.le hC V α β w c
      (fun v _ => ⟨by
          have : Fact (primeBelow v).Prime := ⟨primeBelow_prime v⟩
          have hc_nn : 0 ≤ c v := mul_nonneg (hLocal_p (primeBelow v)).1
            (Real.log_nonneg (by exact_mod_cast (primeBelow_prime v).one_le))
          dsimp only [w]
          nlinarith [ht_bounds.1],
        le_rfl⟩)
      (fun v _ => by
        obtain ⟨h1, h2, h3, h4, h5, _, h7, _, _, h10, r, s, hr0, hz1, hz2, hs_le, _⟩ := hplace_data v
        refine ⟨h1, h2, h3, h4, h5, h7, ?_, r, s, hr0, hz1, hz2, hs_le⟩
        intro hcpos
        exact h10 (mul_pos ht_pos hcpos))
      hfin_supp ℓ hℓ
    rw [hsum_c, hsh] at hbound
    exact lt_of_lt_of_le hStab hbound
  -- Apply printed `[OAI26emw]` spectral inequality eq. (15.6)
  have hmain := hSpectral E ζ z k M (2 / M) b Θ V α β w c d hζ hk2
    (finrank_over_subF hζ hfin) hz0 hM1 hε_nn hε_le hbΘ
    (rank_two_of_uniform_arch_norm hζ hM1 hC)
    (splitRatio_moduli_and_frameOffDiag_le hζ hM1 hC)
    hplace_data hStab_place
  -- Evaluate the LHS sum via `ScoreIntegral`
  have hlhs :
      ∑ v ∈ V, localWeight v * (emwPsi a b (w v) (c v) (d v) - w v * Real.log 2) =
      J * W - R * L := by
    have hterm_eq : ∀ v ∈ V,
        emwPsi a b (w v) (c v) (d v) - w v * Real.log 2 =
          J * (C (primeBelow v) * Real.log (primeBelow v)) -
            R * (loss (primeBelow v) * Real.log (primeBelow v)) := by
      intro v _
      have : Fact (primeBelow v).Prime := ⟨primeBelow_prime v⟩
      have hloc := hLocal_p (primeBelow v)
      have hlogp_nn : 0 ≤ Real.log (primeBelow v : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (primeBelow_prime v).one_le)
      rcases hloc.1.eq_or_lt with hC0 | hCpos
      · have hc0 : c v = 0 := by simp [c, ← hC0]
        have hw0 : w v = 0 := by simp [w, hc0]
        have hd0 : d v = -(loss (primeBelow v) * Real.log (primeBelow v)) := by
          simp [d, ← hC0]
        have hd_np : d v ≤ 0 := by
          rw [hd0]
          exact neg_nonpos.mpr (mul_nonneg hloc.2.1 hlogp_nn)
        rw [hw0, hc0, zero_mul, sub_zero, emwPsi_inactive ha_pos hab hd_np, hR_eq, hd0, ← hC0]
        ring
      · have hL0 : loss (primeBelow v) = 0 := hloc.2.2.2.2.1 hCpos
        have hd_eq : d v = q * c v := by
          dsimp only [d, c]
          rw [hL0, sub_zero]
          ring
        have hc_nn : 0 ≤ c v := mul_nonneg hloc.1 hlogp_nn
        rw [hd_eq, hL0, zero_mul, mul_zero, sub_zero]
        exact emwPsi_active hb_cases hq1 hq2 hc_nn
    have hsum_congr :
        ∑ v ∈ V, localWeight v * (emwPsi a b (w v) (c v) (d v) - w v * Real.log 2) =
        ∑ v ∈ V, localWeight v *
          (J * (C (primeBelow v) * Real.log (primeBelow v)) -
            R * (loss (primeBelow v) * Real.log (primeBelow v))) :=
      Finset.sum_congr rfl fun v hv => by rw [hterm_eq v hv]
    rw [hsum_congr, hsum_by_prime (fun p => J * (C p * Real.log p) - R * (loss p * Real.log p)),
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hW, ← hL]
  rw [hlhs, hsh, abs_discr_subF hζ, hsum_w] at hmain
  convert hmain using 1
  ring

end
end EMW
end BrocardFactorial
