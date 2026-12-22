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
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic

/-!
# Finite Places, Normalized Degrees, `p`-Adic Embeddings, and Product Formula

Connects `HeightOneSpectrum (𝓞 E)` to `ℂ_[p]` embeddings and the normalized local degrees
`n_v = e_v * f_v / [E : ℚ]`:
- `primeBelow v` is a rational prime and `localDeg v > 0`;
- Finite set of places lying over any prime `p`, with `∑_{v ∣ p} localWeight v = 1`;
- Every finite place `v ∣ p` is induced by a `p`-adic embedding `ι : E →+* ℂ_[p]` with
  `∀ x : E, ‖ι x‖ = placeNorm v x`;
- Logarithmic product formula over complex embeddings and finite places of `E`.
-/

@[expose] public section

namespace BrocardFactorial
namespace EMW

noncomputable section

open scoped BigOperators NumberField TensorProduct
open IsDedekindDomain NumberField

variable {E : Type} [Field E] [NumberField E]

private lemma under_eq_span_primeBelow (v : HeightOneSpectrum (𝓞 E)) :
    v.asIdeal.under ℤ = Ideal.span {(primeBelow v : ℤ)} := by
  let g : ℤ := Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)
  have hspan : v.asIdeal.under ℤ = Ideal.span {g} :=
    (Submodule.IsPrincipal.span_singleton_generator (v.asIdeal.under ℤ)).symm
  rw [hspan]
  change Ideal.span {g} = Ideal.span {(g.natAbs : ℤ)}
  rcases Int.natAbs_eq g with h | h
  · rw [← h]
  · rw [show (g.natAbs : ℤ) = -g by omega, Ideal.span_singleton_neg]

/-- `primeBelow v` is a rational prime. -/
theorem primeBelow_prime (v : HeightOneSpectrum (𝓞 E)) :
    Nat.Prime (primeBelow v) := by
  have hprime : (v.asIdeal.under ℤ).IsPrime := v.isPrime.under ℤ
  have hne : v.asIdeal.under ℤ ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot v.ne_bot
  rw [under_eq_span_primeBelow v] at hprime hne
  have hp_ne : (primeBelow v : ℤ) ≠ 0 := by
    intro h0; rw [h0, Ideal.span_singleton_zero] at hne; exact hne rfl
  have hp_int : Prime (primeBelow v : ℤ) := (Ideal.span_singleton_prime hp_ne).mp hprime
  exact Nat.prime_iff_prime_int.mpr hp_int

/-- `localDeg v` is strictly positive for every finite place `v`. -/
theorem localDeg_pos (v : HeightOneSpectrum (𝓞 E)) :
    0 < localDeg v := by
  unfold localDeg
  have : v.asIdeal.IsPrime := v.isPrime
  have hram : 0 < v.asIdeal.ramificationIdx ℤ := v.asIdeal.ramificationIdx_pos ℤ
  have hiner : 0 < v.asIdeal.inertiaDeg ℤ := v.asIdeal.inertiaDeg_pos ℤ
  exact mul_pos hram hiner

private def placesOverEquiv (p : ℕ) (hp : Nat.Prime p) :
    {v : HeightOneSpectrum (𝓞 E) // primeBelow v = p} ≃
      (Ideal.span {(p : ℤ)}).primesOver (𝓞 E) where
  toFun v :=
    ⟨v.1.asIdeal, v.1.isPrime, ⟨by rw [under_eq_span_primeBelow v.1, v.2]⟩⟩
  invFun q :=
    have hne : q.1 ≠ ⊥ := by
      intro hbot
      have h0 : Ideal.span {(p : ℤ)} = ⊥ := by
        rw [q.2.2.over, hbot]; exact Ideal.under_bot ℤ (𝓞 E)
      have hp0 : (p : ℤ) = 0 := Ideal.span_singleton_eq_bot.mp h0
      exact hp.ne_zero (by exact_mod_cast hp0)
    ⟨⟨q.1, q.2.1, hne⟩, by
      have hspan : Ideal.span {(primeBelow (⟨q.1, q.2.1, hne⟩ : HeightOneSpectrum (𝓞 E)) : ℤ)} =
          Ideal.span {(p : ℤ)} := by
        rw [← under_eq_span_primeBelow, ← q.2.2.over]
      have hassoc := Ideal.span_singleton_eq_span_singleton.mp hspan
      have hnat := Int.associated_iff_natAbs.mp hassoc
      simpa using hnat⟩
  left_inv v := by
    ext : 1
    exact HeightOneSpectrum.ext rfl
  right_inv q := by
    ext : 1
    rfl

/-- The finite set of places of `E` lying over a rational prime `p`. -/
theorem placesOver_finite (p : ℕ) (hp : Nat.Prime p) :
    {v : HeightOneSpectrum (𝓞 E) | primeBelow v = p}.Finite := by
  let P₀ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP₀_prime : P₀.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  have hP₀_ne : P₀ ≠ ⊥ := by simp [P₀, hp.ne_zero]
  have : P₀.IsMaximal := hP₀_prime.isMaximal hP₀_ne
  have hfin : (P₀.primesOver (𝓞 E)).Finite := IsDedekindDomain.primesOver_finite P₀ (𝓞 E)
  have : Finite (P₀.primesOver (𝓞 E)) := hfin.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (placesOverEquiv (E := E) p hp).symm)

/-- The normalized local degrees above any rational prime `p` sum to `1`. -/
theorem sum_localWeight_over_prime (p : ℕ) (hp : Nat.Prime p) :
    ∑ v ∈ (placesOver_finite (E := E) p hp).toFinset, localWeight v = 1 := by
  classical
  let P₀ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP₀_prime : P₀.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  have hP₀_ne : P₀ ≠ ⊥ := by simp [P₀, hp.ne_zero]
  have : P₀.IsMaximal := hP₀_prime.isMaximal hP₀_ne
  have hsum_nat :
      ∑ v ∈ (placesOver_finite (E := E) p hp).toFinset, localDeg v = Module.finrank ℚ E := by
    have hbij :
        ∑ v ∈ (placesOver_finite (E := E) p hp).toFinset, localDeg v =
        ∑ q : P₀.primesOver (𝓞 E), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
      rw [← Finset.sum_coe_sort (placesOver_finite (E := E) p hp).toFinset]
      let e₁ : {v // v ∈ (placesOver_finite (E := E) p hp).toFinset} ≃
          {v : HeightOneSpectrum (𝓞 E) // primeBelow v = p} :=
        Equiv.subtypeEquivRight fun v => (placesOver_finite (E := E) p hp).mem_toFinset
      refine Fintype.sum_equiv (e₁.trans (placesOverEquiv (E := E) p hp)) _ _ fun x => rfl
    rw [hbij, Ideal.sum_ramification_inertia_eq_finrank]
    exact NumberField.RingOfIntegers.rank E
  have hfin_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
  unfold localWeight
  rw [← Finset.sum_div, div_eq_one_iff_eq hfin_pos.ne']
  exact_mod_cast hsum_nat

/-- Basic norm properties of `placeNorm v`: nonnegativity, zero, one, multiplicativity,
ultrametric triangle inequality, and integrality bound `placeNorm v x ≤ 1` for integral `x`. -/
theorem placeNorm_props (v : HeightOneSpectrum (𝓞 E)) :
    (∀ x : E, 0 ≤ placeNorm v x) ∧
    placeNorm v 0 = 0 ∧
    placeNorm v 1 = 1 ∧
    (∀ x y : E, placeNorm v (x * y) = placeNorm v x * placeNorm v y) ∧
    (∀ x y : E, placeNorm v (x + y) ≤ max (placeNorm v x) (placeNorm v y)) ∧
    (∀ x : E, IsIntegral ℤ x → placeNorm v x ≤ 1) ∧
    (∀ x : E, placeNorm v x = 0 ↔ x = 0) := by
  have hd_pos : (0 : ℝ) < (localDeg v : ℝ) := by exact_mod_cast localDeg_pos v
  have hr_pos : 0 < (localDeg v : ℝ)⁻¹ := inv_pos.mpr hd_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; exact Real.rpow_nonneg (apply_nonneg _ x) _
  · unfold placeNorm; rw [map_zero, Real.zero_rpow hr_pos.ne']
  · unfold placeNorm; rw [map_one, Real.one_rpow]
  · intro x y; unfold placeNorm; rw [map_mul, Real.mul_rpow (apply_nonneg _ x) (apply_nonneg _ y)]
  · intro x y
    unfold placeNorm
    have hadd : FinitePlace.mk v (x + y) ≤ max (FinitePlace.mk v x) (FinitePlace.mk v y) :=
      FinitePlace.add_le (FinitePlace.mk v) x y
    have hmon := Real.rpow_le_rpow (apply_nonneg _ (x + y)) hadd hr_pos.le
    rcases le_total (FinitePlace.mk v x) (FinitePlace.mk v y) with h | h
    · rw [max_eq_right h] at hmon
      exact hmon.trans (le_max_right _ _)
    · rw [max_eq_left h] at hmon
      exact hmon.trans (le_max_left _ _)
  · intro x hx
    unfold placeNorm
    let xO : 𝓞 E := ⟨x, hx⟩
    have hle1 : FinitePlace.mk v x ≤ 1 := by
      change ‖FinitePlace.embedding v (algebraMap (𝓞 E) E xO)‖ ≤ 1
      exact FinitePlace.norm_le_one (K := E) (v := v) xO
    exact Real.rpow_le_one (apply_nonneg _ x) hle1 hr_pos.le
  · intro x
    unfold placeNorm
    rw [Real.rpow_eq_zero (apply_nonneg _ x) hr_pos.ne', map_eq_zero]

private lemma mk_rat_eq_padicNorm_pow (v : HeightOneSpectrum (𝓞 E))
    (p : ℕ) [Fact p.Prime] (hp : p = primeBelow v) (q : ℚ) :
    FinitePlace.mk v (algebraMap ℚ E q) = ‖(q : ℚ_[p])‖ ^ (localDeg v) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hunder : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    rw [hp]; exact under_eq_span_primeBelow v
  have hlies : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hunder.symm⟩
  have hP₀_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp [hp_prime.ne_zero]
  have hP₀_map_ne : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    intro h0
    have hp0 : (p : 𝓞 E) = 0 := Ideal.span_singleton_eq_bot.mp h0
    have hpE : (p : E) = 0 := by
      have := congrArg (algebraMap (𝓞 E) E) hp0
      simpa using this
    exact hp_prime.ne_zero (by exact_mod_cast hpE)
  have hmk_p : FinitePlace.mk v (p : E) = ‖(p : ℚ_[p])‖ ^ (localDeg v) := by
    have hpO_ne : (p : 𝓞 E) ≠ 0 := by
      intro h0
      have hpE : (p : E) = 0 := by
        have := congrArg (algebraMap (𝓞 E) E) h0
        simpa using this
      exact hp_prime.ne_zero (by exact_mod_cast hpE)
    have hmul1 := FinitePlace.apply_mul_absNorm_pow_eq_one (FinitePlace.mk v) hpO_ne
    rw [FinitePlace.maximalIdeal_mk] at hmul1
    have hspan_eq : Ideal.span {(p : 𝓞 E)} = (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    have hmult : multiplicity v.asIdeal (Ideal.span {(p : 𝓞 E)}) = v.asIdeal.ramificationIdx ℤ := by
      rw [hspan_eq]
      exact (Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
        (Ideal.span {(p : ℤ)}) v.asIdeal hP₀_map_ne).symm
    have habs : Ideal.absNorm v.asIdeal = p ^ (v.asIdeal.inertiaDeg ℤ) := by
      have := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) v.asIdeal
      simpa [Ideal.absNorm_span_singleton] using this.symm
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (localDeg v) := by
      have : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
      positivity
    have hmul2 : FinitePlace.mk v (p : E) * (p : ℝ) ^ (localDeg v) = 1 := by
      rw [hmult, habs, Nat.cast_pow, ← pow_mul, mul_comm (v.asIdeal.inertiaDeg ℤ)] at hmul1
      simpa [localDeg] using hmul1
    have hnorm_p : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
      rw [Padic.norm_p]
    rw [hnorm_p, inv_pow]
    exact eq_inv_of_mul_eq_one_left hmul2
  have hmk_not_dvd : ∀ u : ℕ, ¬ p ∣ u → FinitePlace.mk v (u : E) = 1 := by
    intro u hu
    have hu_not_mem : (u : 𝓞 E) ∉ v.asIdeal := by
      intro hmem
      have hmemZ : (u : ℤ) ∈ v.asIdeal.under ℤ := by
        rw [Ideal.mem_under]
        simpa using hmem
      rw [hunder, Ideal.mem_span_singleton] at hmemZ
      exact hu (by exact_mod_cast hmemZ)
    change ‖FinitePlace.embedding v (algebraMap (𝓞 E) E (u : 𝓞 E))‖ = 1
    exact (FinitePlace.norm_eq_one_iff_notMem (K := E) (v := v) (u : 𝓞 E)).mpr hu_not_mem
  have hmk_nat : ∀ n : ℕ, FinitePlace.mk v (n : E) = ‖(n : ℚ_[p])‖ ^ (localDeg v) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [Nat.cast_zero, Nat.cast_zero, map_zero, norm_zero, zero_pow (localDeg_pos v).ne']
    · have hfac : p ^ (n.factorization p) * ordCompl[p] n = n :=
        Nat.ordProj_mul_ordCompl_eq_self n p
      have hndvd : ¬ p ∣ ordCompl[p] n := Nat.not_dvd_ordCompl hp_prime hn
      have hnorm_u : ‖((ordCompl[p] n : ℕ) : ℚ_[p])‖ = 1 := by
        rw [Padic.norm_natCast_eq_one_iff]
        exact hp_prime.coprime_iff_not_dvd.mpr hndvd
      rw [← hfac, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
        map_mul, map_pow, norm_mul, norm_pow, mul_pow, pow_right_comm,
        hmk_p, hmk_not_dvd _ hndvd, hnorm_u, one_pow, mul_one]
  have hmk_int : ∀ a : ℤ, FinitePlace.mk v (a : E) = ‖(a : ℚ_[p])‖ ^ (localDeg v) := by
    intro a
    rcases Int.natAbs_eq a with h | h
    · conv_lhs => rw [h]
      conv_rhs => rw [h]
      simpa using hmk_nat a.natAbs
    · have ha : a = -((a.natAbs : ℕ) : ℤ) := by omega
      rw [ha, Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
        map_neg_eq_map, norm_neg]
      exact hmk_nat a.natAbs
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  conv_lhs => rw [hq]
  conv_rhs => rw [hq]
  rw [map_div₀, map_intCast, map_natCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    map_div₀, norm_div, div_pow, hmk_int q.num, hmk_nat q.den]

/-- Every finite place `v` lying over `p = primeBelow v` is induced by a `p`-adic embedding
`ι : E →+* ℂ_[p]` preserving the normalized absolute value `placeNorm v`. -/
theorem exists_padic_embedding_inducing (v : HeightOneSpectrum (𝓞 E))
    (p : ℕ) [Fact p.Prime] (hp : p = primeBelow v) :
    ∃ ι : E →+* ℂ_[p], ∀ x : E, ‖ι x‖ = placeNorm v x := by
  have hrat_norm : ∀ q : ℚ, ‖FinitePlace.embedding v (algebraMap ℚ E q)‖ = ‖(q : ℚ_[p])‖ ^ (localDeg v) := by
    intro q
    change FinitePlace.mk v (algebraMap ℚ E q) = _
    exact mk_rat_eq_padicNorm_pow v p hp q
  let f₀ : WithVal (Rat.padicValuation p) →+* v.adicCompletion E :=
    (FinitePlace.embedding v).comp ((algebraMap ℚ E).comp (WithVal.equiv (Rat.padicValuation p)).toRingHom)
  have hf₀_norm : ∀ x : WithVal (Rat.padicValuation p),
      ‖f₀ x‖ = ‖(WithVal.equiv (Rat.padicValuation p) x : ℚ_[p])‖ ^ (localDeg v) :=
    fun x => hrat_norm (WithVal.equiv (Rat.padicValuation p) x)
  have hf₀_uc : UniformContinuous f₀ := by
    rw [UniformContinuous, Metric.uniformity_basis_dist.tendsto_right_iff]
    intro ε hε
    have hd_pos : (0 : ℝ) < (localDeg v : ℝ) := by exact_mod_cast localDeg_pos v
    have hδ_pos : 0 < ε ^ ((localDeg v : ℝ)⁻¹) := Real.rpow_pos_of_pos hε _
    have h_uc_padic : UniformContinuous ((Rat.castHom ℚ_[p]).comp
        (WithVal.equiv (Rat.padicValuation p)).toRingHom) :=
      Padic.isUniformInducing_cast_withVal.uniformContinuous
    have hmem : {q : ℚ_[p] × ℚ_[p] | dist q.1 q.2 < ε ^ ((localDeg v : ℝ)⁻¹)} ∈ uniformity ℚ_[p] :=
      Metric.dist_mem_uniformity hδ_pos
    have hpre := h_uc_padic hmem
    refine Filter.mem_of_superset hpre ?_
    rintro ⟨x, y⟩ hxy
    change dist (f₀ x) (f₀ y) < ε
    rw [dist_eq_norm, ← map_sub, hf₀_norm (x - y)]
    have hdist : ‖(WithVal.equiv (Rat.padicValuation p) (x - y) : ℚ_[p])‖ <
        ε ^ ((localDeg v : ℝ)⁻¹) := by
      simpa [dist_eq_norm, map_sub] using hxy
    have hpow_lt : ‖(WithVal.equiv (Rat.padicValuation p) (x - y) : ℚ_[p])‖ ^ (localDeg v) <
        (ε ^ ((localDeg v : ℝ)⁻¹)) ^ (localDeg v) :=
      pow_lt_pow_left₀ hdist (norm_nonneg _) (localDeg_pos v).ne'
    have hε_eq : (ε ^ ((localDeg v : ℝ)⁻¹)) ^ (localDeg v) = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
    exact hε_eq ▸ hpow_lt
  let ψ : ℚ_[p] →+* v.adicCompletion E :=
    (UniformSpace.Completion.extensionHom f₀ hf₀_uc.continuous).comp
      (Padic.withValRingEquiv (p := p)).symm.toRingHom
  have hψ_cont : Continuous ψ :=
    UniformSpace.Completion.continuous_extension.comp (Padic.withValUniformEquiv (p := p)).symm.continuous
  have hψ_rat : ∀ q : ℚ, ψ (q : ℚ_[p]) = FinitePlace.embedding v (algebraMap ℚ E q) := by
    intro q
    dsimp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have hsymm : (Padic.withValRingEquiv (p := p)).symm (q : ℚ_[p]) =
        ((WithVal.equiv (Rat.padicValuation p)).symm q : (Rat.padicValuation p).Completion) := by
      apply (Padic.withValRingEquiv (p := p)).injective
      rw [RingEquiv.apply_symm_apply]
      symm
      change (Padic.withValUniformEquiv (p := p)) _ = _
      rw [Padic.withValUniformEquiv_cast_apply]
      simp
    rw [hsymm, UniformSpace.Completion.extensionHom_coe]
    simp [f₀]
  have hψ_norm : ∀ x : ℚ_[p], ‖ψ x‖ = ‖x‖ ^ (localDeg v) := by
    intro x
    induction x using isClosed_property (Padic.denseRange_ratCast p) with
    | hp => exact isClosed_eq (continuous_norm.comp hψ_cont) ((continuous_pow _).comp continuous_norm)
    | h q => rw [hψ_rat q, hrat_norm q]
  let : Algebra ℚ_[p] (v.adicCompletion E) := ψ.toAlgebra
  have : ContinuousSMul ℚ_[p] (v.adicCompletion E) :=
    ⟨(hψ_cont.comp continuous_fst).mul continuous_snd⟩
  have : IsScalarTower ℚ ℚ_[p] (v.adicCompletion E) :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change FinitePlace.embedding v (algebraMap ℚ E q) = ψ (q : ℚ_[p])
      exact (hψ_rat q).symm
  have : Module.Finite ℚ_[p] (v.adicCompletion E) := by
    let Φ : ℚ_[p] ⊗[ℚ] E →ₗ[ℚ_[p]] v.adicCompletion E :=
      (Algebra.TensorProduct.lift (Algebra.algHom ℚ_[p] ℚ_[p] (v.adicCompletion E))
        (Algebra.algHom ℚ E (v.adicCompletion E)) (fun _ _ => mul_comm _ _)).toLinearMap
    have h_dense : DenseRange Φ := by
      apply (v.denseRange_algebraMap E).mono
      rintro _ ⟨l, rfl⟩
      exact ⟨1 ⊗ₜ l, by simp [Φ, Algebra.algHom]⟩
    exact Module.Finite.of_surjective Φ (by
      rw [← Set.range_eq_univ, ← LinearMap.coe_range, ← Φ.range.closed_of_finiteDimensional.closure_eq]
      exact h_dense.closure_range)
  let φ : v.adicCompletion E →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  let ι : E →+* ℂ_[p] :=
    (algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.toRingHom.comp (FinitePlace.embedding v))
  refine ⟨ι, fun x => ?_⟩
  have hd_pos : (0 : ℝ) < (localDeg v : ℝ) := by exact_mod_cast localDeg_pos v
  have hr_pos : 0 < (localDeg v : ℝ)⁻¹ := inv_pos.mpr hd_pos
  let f_abs : AbsoluteValue (v.adicCompletion E) ℝ :=
    { toFun := fun y => ‖y‖ ^ ((localDeg v : ℝ)⁻¹)
      map_mul' := fun y₁ y₂ => by rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      nonneg' := fun y => Real.rpow_nonneg (norm_nonneg y) _
      eq_zero' := fun y => by rw [Real.rpow_eq_zero (norm_nonneg y) hr_pos.ne', norm_eq_zero]
      add_le' := fun y₁ y₂ => by
        have hna : ‖y₁ + y₂‖ ≤ max ‖y₁‖ ‖y₂‖ := IsUltrametricDist.norm_add_le_max y₁ y₂
        have hmon := Real.rpow_le_rpow (norm_nonneg _) hna hr_pos.le
        rcases le_total ‖y₁‖ ‖y₂‖ with h | h
        · rw [max_eq_right h] at hmon
          linarith [Real.rpow_nonneg (norm_nonneg y₁) (localDeg v : ℝ)⁻¹]
        · rw [max_eq_left h] at hmon
          linarith [Real.rpow_nonneg (norm_nonneg y₂) (localDeg v : ℝ)⁻¹] }
  let g_abs : AbsoluteValue (v.adicCompletion E) ℝ :=
    { toFun := fun y => ‖φ y‖
      map_mul' := fun y₁ y₂ => by rw [map_mul, norm_mul]
      nonneg' := fun y => norm_nonneg _
      eq_zero' := fun y => by rw [norm_eq_zero, map_eq_zero_iff φ φ.injective]
      add_le' := fun y₁ y₂ => by rw [map_add]; exact norm_add_le _ _ }
  have hf_ext : ∀ a : ℚ_[p], f_abs (algebraMap ℚ_[p] (v.adicCompletion E) a) = ‖a‖ := by
    intro a
    change ‖ψ a‖ ^ ((localDeg v : ℝ)⁻¹) = ‖a‖
    rw [hψ_norm a, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg a),
      mul_inv_cancel₀ hd_pos.ne', Real.rpow_one]
  have hg_ext : ∀ a : ℚ_[p], g_abs (algebraMap ℚ_[p] (v.adicCompletion E) a) = ‖a‖ := by
    intro a
    change ‖φ (algebraMap ℚ_[p] (v.adicCompletion E) a)‖ = ‖a‖
    rw [AlgHom.commutes]
    exact PadicAlgCl.norm_extends p a
  have hspec_eq : g_abs (FinitePlace.embedding v x) = f_abs (FinitePlace.embedding v x) := by
    rw [spectralNorm_unique_field_norm_ext hg_ext, spectralNorm_unique_field_norm_ext hf_ext]
  change ‖algebraMap (PadicAlgCl p) ℂ_[p] (φ (FinitePlace.embedding v x))‖ = placeNorm v x
  rw [norm_algebraMap', show ‖φ (FinitePlace.embedding v x)‖ = g_abs (FinitePlace.embedding v x) from rfl,
    hspec_eq]
  rfl

/-- Logarithmic product formula for any nonzero `x : E` over complex embeddings and finite places. -/
theorem log_product_formula {x : E} (hx : x ≠ 0) :
    let : Fintype (E →+* ℂ) := Fintype.ofFinite _
    Set.Finite (Function.support fun v : HeightOneSpectrum (𝓞 E) =>
      localWeight v * Real.log (placeNorm v x)) ∧
    ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) * ∑ ι : E →+* ℂ, Real.log ‖ι x‖ +
      ∑ᶠ v : HeightOneSpectrum (𝓞 E), localWeight v * Real.log (placeNorm v x) = 0 := by
  classical
  have hfin_mul : (fun w : FinitePlace E => w x).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hx
  have hsupp_fin : Set.Finite (Function.support fun v : HeightOneSpectrum (𝓞 E) =>
      localWeight v * Real.log (placeNorm v x)) := by
    have hmul_v : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 E) => FinitePlace.mk v x).Finite := by
      exact hfin_mul.preimage (fun v₁ _ v₂ _ h => (FinitePlace.mk_eq_iff).mp h)
    refine hmul_v.subset fun v hv => ?_
    rw [Function.mem_support] at hv
    rw [Function.mem_mulSupport]
    intro h1
    apply hv
    unfold placeNorm
    rw [h1, Real.one_rpow, Real.log_one, mul_zero]
  refine ⟨hsupp_fin, ?_⟩
  have hpf := NumberField.prod_abs_eq_one hx
  have hlog_pf := congrArg Real.log hpf
  rw [Real.log_one] at hlog_pf
  have hinf_pos : 0 < ∏ w : InfinitePlace E, w x ^ w.mult := by
    refine Finset.prod_pos fun w _ => pow_pos (w.pos_iff.mpr hx) _
  have hfin_pos : 0 < ∏ᶠ w : FinitePlace E, w x := by
    rw [FinitePlace.prod_eq_inv_abs_norm hx]
    have hnorm_ne : Algebra.norm ℚ x ≠ 0 := (Algebra.norm_eq_zero_iff (R := ℚ)).not.mpr hx
    positivity
  rw [Real.log_mul hinf_pos.ne' hfin_pos.ne'] at hlog_pf
  -- Infinite part: `log (∏ w, w x ^ w.mult) = ∑ ι : E →+* ℂ, log ‖ι x‖`
  have hinf_eq :
      let : Fintype (E →+* ℂ) := Fintype.ofFinite _
      Real.log (∏ w : InfinitePlace E, w x ^ w.mult) = ∑ ι : E →+* ℂ, Real.log ‖ι x‖ := by
    let : Fintype (E →+* ℂ) := Fintype.ofFinite _
    have hprod_emb : ∏ w : InfinitePlace E, w x ^ w.mult = ∏ ι : E →+* ℂ, ‖ι x‖ := by
      rw [InfinitePlace.prod_eq_abs_norm]
      have hC := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
      rw [norm_prod] at hC
      have hC' : |(Algebra.norm ℚ x : ℝ)| = ∏ σ : E →ₐ[ℚ] ℂ, ‖σ x‖ := by simpa using hC
      rw [Rat.cast_abs, hC']
      let eHom : (E →ₐ[ℚ] ℂ) ≃ (E →+* ℂ) :=
        { toFun := AlgHom.toRingHom
          invFun := fun f =>
            { toRingHom := f
              commutes' := fun q => by
                change f (algebraMap ℚ E q) = algebraMap ℚ ℂ q
                simp }
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.prod_equiv eHom _ _ fun _ => rfl
    rw [hprod_emb, Real.log_prod]
    intro ι _
    exact (norm_pos_iff.mpr ((map_ne_zero_iff ι ι.injective).mpr hx)).ne'
  -- Finite part: `log (∏ᶠ w, w x) = finrank * ∑ᶠ v, localWeight v * log (placeNorm v x)`
  have hfin_eq :
      Real.log (∏ᶠ w : FinitePlace E, w x) =
      (Module.finrank ℚ E : ℝ) *
        ∑ᶠ v : HeightOneSpectrum (𝓞 E), localWeight v * Real.log (placeNorm v x) := by
    have hmul_v : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 E) => FinitePlace.mk v x).Finite :=
      hfin_mul.preimage (fun v₁ _ v₂ _ h => (FinitePlace.mk_eq_iff).mp h)
    have hprod_v : ∏ᶠ w : FinitePlace E, w x = ∏ v ∈ hmul_v.toFinset, FinitePlace.mk v x := by
      rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
      rw [Set.Finite.coe_toFinset, Function.mem_mulSupport]
      rw [Function.mem_mulSupport, FinitePlace.equivHeightOneSpectrum_symm_apply] at hv
      exact hv
    have hsum_v :
        ∑ᶠ v : HeightOneSpectrum (𝓞 E), localWeight v * Real.log (placeNorm v x) =
        ∑ v ∈ hmul_v.toFinset, localWeight v * Real.log (placeNorm v x) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      rw [Function.mem_support] at hv
      rw [Set.Finite.coe_toFinset, Function.mem_mulSupport]
      intro h1; apply hv; unfold placeNorm; rw [h1, Real.one_rpow, Real.log_one, mul_zero]
    rw [hprod_v, hsum_v, Real.log_prod (fun v _ => (FinitePlace.pos_iff.mpr hx).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hd_pos : (0 : ℝ) < (localDeg v : ℝ) := by exact_mod_cast localDeg_pos v
    have hfin_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
    unfold localWeight placeNorm
    rw [Real.log_rpow (FinitePlace.pos_iff.mpr hx)]
    field_simp [hd_pos.ne', hfin_pos.ne']
  have hfin_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
  rw [hinf_eq, hfin_eq] at hlog_pf
  have hdiv := congrArg (fun r => r / (Module.finrank ℚ E : ℝ)) hlog_pf
  simp only [zero_div] at hdiv
  field_simp [hfin_pos.ne'] at hdiv ⊢
  linarith

end
end EMW
end BrocardFactorial
