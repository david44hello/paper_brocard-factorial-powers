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
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Target 6 — Galois Orbit Split Ratios, Identity Frame `H_fr = I₂`, and Split Height

Proves `target6_galois_orbit_frame_and_split_height` unconditionally from Mathlib:
- Section 2.1 Eq. (2.4): primitive 12th root of unity identities for `ζ₁₂`, unimodularity
  `det P₀ = ζ₁₂⁻¹ - ζ₁₂ = -I`, and complex-conjugation row-swap symmetry;
- Lemma 2.1(3): pairwise distinctness of the `24` explicit split ratios at radii `D^{-1/12}`
  and `D^{1/12}` for `D > 1` (describing the full Galois orbit in the degree-`24` cover);
- Proposition 2.2(2) frame identity: exact `2 × 2` Hermitian identity frame matrix `H_fr = I₂`
  (the `ε = 0` spectral inequality Eq. (2.9) is not proved separately; `EMW/Assembly.lean`
  applies `EMW.EMWPrintedInput` with uniform frame-error bound `ε = 2 / M ≤ 1 / 2` to derive
  Propositions 2.4, 3.1, and 3.2);
- Proposition 2.2(1) Eq. (2.7): exact scalar split-height prime-factorization identity.
-/

namespace BrocardFactorial

open scoped BigOperators

private lemma zeta12_eq_exp_ofReal :
    zeta12 = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
  unfold zeta12
  congr 1
  push_cast
  ring

private lemma zeta12_norm : ‖zeta12‖ = 1 := by
  rw [zeta12_eq_exp_ofReal]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 6)

private lemma zeta12_ne_zero : zeta12 ≠ 0 := by
  intro h
  have := zeta12_norm
  rw [h, norm_zero] at this
  norm_num at this

private lemma zeta12_pow_twelve : zeta12 ^ 12 = 1 := by
  rw [zeta12_eq_exp_ofReal, ← Complex.exp_nat_mul]
  have harg : ((12 : ℕ) : ℂ) * (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_two_pi_mul_I

private lemma zeta12_pow_six : zeta12 ^ 6 = -1 := by
  rw [zeta12_eq_exp_ofReal, ← Complex.exp_nat_mul]
  have harg : ((6 : ℕ) : ℂ) * (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_pi_mul_I

private lemma zeta12_pow_three : zeta12 ^ 3 = Complex.I := by
  rw [zeta12_eq_exp_ofReal, ← Complex.exp_nat_mul]
  have harg : ((3 : ℕ) : ℂ) * (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_pi_div_two_mul_I

private lemma zeta12_inv_sub_self : zeta12⁻¹ - zeta12 = -Complex.I := by
  rw [zeta12_eq_exp_ofReal, ← Complex.exp_neg]
  have h1 : Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) =
      Complex.cos (Real.pi / 6 : ℝ) + Complex.sin (Real.pi / 6 : ℝ) * Complex.I := by
    rw [Complex.exp_mul_I]
  have h2 : Complex.exp (-(((Real.pi / 6 : ℝ) : ℂ) * Complex.I)) =
      Complex.cos (Real.pi / 6 : ℝ) - Complex.sin (Real.pi / 6 : ℝ) * Complex.I := by
    have : -(((Real.pi / 6 : ℝ) : ℂ) * Complex.I) = (-(Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2]
  have hsin : Complex.sin ((Real.pi / 6 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_six]
    push_cast
    rfl
  rw [hsin]
  ring

private lemma star_eq_inv_of_norm_eq_one {t : ℂ} (ht : ‖t‖ = 1) : star t = t⁻¹ := by
  have hne : t ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ht
    norm_num at ht
  have hmul : t * star t = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

private lemma zeta12_identities :
    zeta12 ^ 12 = 1 ∧ zeta12 ^ 6 = -1 ∧ zeta12 ^ 3 = Complex.I ∧ ‖zeta12‖ = 1 ∧
      zeta12⁻¹ - zeta12 = -Complex.I ∧
      ∀ t : ℂ, ‖t‖ = 1 →
        star (t + 1) = t⁻¹ * (t + 1) ∧
        star (zeta12 * t + zeta12⁻¹) = t⁻¹ * (zeta12 * t + zeta12⁻¹) := by
  refine ⟨zeta12_pow_twelve, zeta12_pow_six, zeta12_pow_three, zeta12_norm,
    zeta12_inv_sub_self, ?_⟩
  intro t ht
  have ht_ne : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ht; norm_num at ht
  have hst : star t = t⁻¹ := star_eq_inv_of_norm_eq_one ht
  have hsz : star zeta12 = zeta12⁻¹ := star_eq_inv_of_norm_eq_one zeta12_norm
  have hszinv : star (zeta12⁻¹) = zeta12 := by
    rw [star_inv₀, hsz, inv_inv]
  constructor
  · rw [star_add, hst, star_one]
    field_simp [ht_ne]
    ring
  · rw [star_add, star_mul, hst, hsz, hszinv]
    field_simp [ht_ne, zeta12_ne_zero]
    ring

private lemma zeta12_pow_inj {a b : ℕ} (ha : a < 12) (hb : b < 12)
    (h : zeta12 ^ a = zeta12 ^ b) : a = b := by
  rw [zeta12_eq_exp_ofReal, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨k, hk⟩
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hscaled : (((a : ℝ) / 6 : ℝ) : ℂ) * ((Real.pi : ℂ) * Complex.I) =
      (((b : ℝ) / 6 + 2 * (k : ℝ) : ℝ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    rw [Complex.ofReal_div] at hk
    push_cast at hk ⊢
    linear_combination hk
  have hreal : (a : ℝ) / 6 = (b : ℝ) / 6 + 2 * (k : ℝ) :=
    Complex.ofReal_injective (mul_right_cancel₀ hpiI hscaled)
  have hint : (a : ℤ) = (b : ℤ) + 12 * k := by
    have : ((a : ℤ) : ℝ) = ((b : ℤ) + 12 * k : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  omega

private lemma splitRatio24_norm_lt {z : ℂ} {i : Fin 24} (hi : i.val < 12) :
    ‖splitRatio24 z i‖ = ‖z‖ := by
  unfold splitRatio24
  simp only [hi, ↓reduceIte, norm_mul, norm_pow, zeta12_norm, one_pow, one_mul]

private lemma splitRatio24_norm_ge {z : ℂ} {i : Fin 24} (hi : ¬ i.val < 12) :
    ‖splitRatio24 z i‖ = ‖z‖⁻¹ := by
  unfold splitRatio24
  simp only [hi, ↓reduceIte, norm_div, norm_pow, zeta12_norm, one_pow, norm_star, one_div]

private lemma splitRatio24_injective (D : ℝ) (z : ℂ) (hD : 1 < D)
    (hz : ‖z‖ = D ^ (-(1 : ℝ) / 12)) : Function.Injective (splitRatio24 z) := by
  have hD_pos : 0 < D := by linarith
  have hz_pos : 0 < ‖z‖ := by
    rw [hz]
    exact Real.rpow_pos_of_pos hD_pos _
  have hz_lt : ‖z‖ < 1 := by
    rw [hz]
    exact Real.rpow_lt_one_of_one_lt_of_neg hD (by norm_num)
  have hz_inv_gt : 1 < ‖z‖⁻¹ := one_lt_inv_iff₀.mpr ⟨hz_pos, hz_lt⟩
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hz_pos)
  have hsz_ne : star z ≠ 0 := by
    intro h
    apply hz_ne
    simpa using congrArg star h
  intro i j hij
  by_cases hi : i.val < 12 <;> by_cases hj : j.val < 12
  · unfold splitRatio24 at hij
    simp only [hi, hj, ↓reduceIte] at hij
    have hpow := mul_right_cancel₀ hz_ne hij
    exact Fin.ext (zeta12_pow_inj hi hj hpow)
  · exfalso
    have hnorm := congrArg norm hij
    rw [splitRatio24_norm_lt hi, splitRatio24_norm_ge hj] at hnorm
    linarith
  · exfalso
    have hnorm := congrArg norm hij
    rw [splitRatio24_norm_ge hi, splitRatio24_norm_lt hj] at hnorm
    linarith
  · unfold splitRatio24 at hij
    simp only [hi, hj, ↓reduceIte] at hij
    have hpow : zeta12 ^ (i.val - 12) = zeta12 ^ (j.val - 12) :=
      (div_left_inj' hsz_ne).mp hij
    have hsub := zeta12_pow_inj (by omega) (by omega) hpow
    exact Fin.ext (by omega)

private lemma sum_fin24_pair (g : Fin 24 → ℂ) :
    ∑ i : Fin 24, g i =
      ∑ k : Fin 12, (g ⟨k.val, by omega⟩ + g ⟨k.val + 12, by omega⟩) := by
  let f : ℕ → ℂ := fun n => if h : n < 24 then g ⟨n, h⟩ else 0
  have h1 : ∑ i : Fin 24, g i = ∑ n ∈ Finset.range 24, f n := by
    rw [← Fin.sum_univ_eq_sum_range f 24]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [f, i.isLt, ↓reduceDIte, Fin.eta]
  have h2 : ∑ n ∈ Finset.range 24, f n =
      ∑ n ∈ Finset.range 12, (f n + f (12 + n)) := by
    rw [show (24 : ℕ) = 12 + 12 by rfl, Finset.sum_range_add, ← Finset.sum_add_distrib]
  rw [h1, h2, ← Fin.sum_univ_eq_sum_range (fun n => f n + f (12 + n)) 12]
  refine Finset.sum_congr rfl ?_
  intro k _
  have h1a : k.val < 24 := by omega
  have h2a : 12 + k.val < 24 := by omega
  simp only [f, h1a, h2a, ↓reduceDIte]
  congr 1
  exact congrArg g (Fin.ext (by dsimp; omega))

private lemma sum_zeta12_powers : ∑ k : Fin 12, zeta12 ^ k.val = 0 := by
  have hne : zeta12 - 1 ≠ 0 := by
    intro h
    have hz1 : zeta12 = 1 := sub_eq_zero.mp h
    have h6 := zeta12_pow_six
    rw [hz1, one_pow] at h6
    norm_num at h6
  have hgeom : (zeta12 - 1) * ∑ k : Fin 12, zeta12 ^ k.val = zeta12 ^ 12 - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => zeta12 ^ n)]
    rw [mul_comm]
    exact geom_sum_mul zeta12 12
  rw [zeta12_pow_twelve, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left hne

private lemma hermitian_frame_identity (M : ℝ) (z : ℂ) (hM : 0 < M) (hz : ‖z‖ = M⁻¹) :
    ((12 : ℂ)⁻¹ * ∑ i : Fin 24,
      (((‖splitRatio24 z i‖ ^ 2 / (‖splitRatio24 z i‖ ^ 2 + 1) : ℝ) : ℂ))) = 1 ∧
    ((12 : ℂ)⁻¹ * ∑ i : Fin 24,
      (((1 / (‖splitRatio24 z i‖ ^ 2 + 1) : ℝ) : ℂ))) = 1 ∧
    ((12 : ℂ)⁻¹ * ∑ i : Fin 24,
      splitRatio24 z i / (((‖splitRatio24 z i‖ ^ 2 + 1 : ℝ) : ℂ))) = 0 := by
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hM2_pos : 0 < M ^ 2 + 1 := by positivity
  have hMinv2_pos : 0 < (M⁻¹) ^ 2 + 1 := by positivity
  have h1 : ∀ k : Fin 12,
      ‖splitRatio24 z ⟨k.val, by omega⟩‖ = M⁻¹ := fun k => by
    rw [splitRatio24_norm_lt k.isLt, hz]
  have h2 : ∀ k : Fin 12,
      ‖splitRatio24 z ⟨k.val + 12, by omega⟩‖ = M := fun k => by
    rw [splitRatio24_norm_ge (by dsimp; omega), hz, inv_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_fin24_pair]
    have hterm : ∀ k : Fin 12,
        (((‖splitRatio24 z ⟨k.val, by omega⟩‖ ^ 2 /
            (‖splitRatio24 z ⟨k.val, by omega⟩‖ ^ 2 + 1) : ℝ) : ℂ)) +
        (((‖splitRatio24 z ⟨k.val + 12, by omega⟩‖ ^ 2 /
            (‖splitRatio24 z ⟨k.val + 12, by omega⟩‖ ^ 2 + 1) : ℝ) : ℂ)) = 1 := by
      intro k
      rw [h1 k, h2 k]
      rw [← Complex.ofReal_add]
      have hreal : (M⁻¹) ^ 2 / ((M⁻¹) ^ 2 + 1) + M ^ 2 / (M ^ 2 + 1) = 1 := by
        field_simp [hM_ne, ne_of_gt hM2_pos, ne_of_gt hMinv2_pos]
        ring
      rw [hreal, Complex.ofReal_one]
    simp_rw [hterm]
    norm_num
  · rw [sum_fin24_pair]
    have hterm : ∀ k : Fin 12,
        (((1 / (‖splitRatio24 z ⟨k.val, by omega⟩‖ ^ 2 + 1) : ℝ) : ℂ)) +
        (((1 / (‖splitRatio24 z ⟨k.val + 12, by omega⟩‖ ^ 2 + 1) : ℝ) : ℂ)) = 1 := by
      intro k
      rw [h1 k, h2 k]
      rw [← Complex.ofReal_add]
      have hreal : 1 / ((M⁻¹) ^ 2 + 1) + 1 / (M ^ 2 + 1) = 1 := by
        field_simp [hM_ne, ne_of_gt hM2_pos, ne_of_gt hMinv2_pos]
        ring
      rw [hreal, Complex.ofReal_one]
    simp_rw [hterm]
    norm_num
  · rw [sum_fin24_pair]
    set C : ℂ := z / (((M⁻¹) ^ 2 + 1 : ℝ) : ℂ) + (star z)⁻¹ / ((M ^ 2 + 1 : ℝ) : ℂ)
    have hterm : ∀ k : Fin 12,
        splitRatio24 z ⟨k.val, by omega⟩ /
          (((‖splitRatio24 z ⟨k.val, by omega⟩‖ ^ 2 + 1 : ℝ) : ℂ)) +
        splitRatio24 z ⟨k.val + 12, by omega⟩ /
          (((‖splitRatio24 z ⟨k.val + 12, by omega⟩‖ ^ 2 + 1 : ℝ) : ℂ)) =
        zeta12 ^ k.val * C := by
      intro k
      rw [h1 k, h2 k]
      have ha : splitRatio24 z ⟨k.val, by omega⟩ = zeta12 ^ k.val * z := by
        unfold splitRatio24
        simp only [k.isLt, ↓reduceIte]
      have hb : splitRatio24 z ⟨k.val + 12, by omega⟩ = zeta12 ^ k.val / star z := by
        unfold splitRatio24
        have hnot : ¬ (k.val + 12 < 12) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
      rw [ha, hb]
      dsimp only [C]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, sum_zeta12_powers, zero_mul, mul_zero]

private lemma split_height_log_identity (D : ℕ) (hD : 1 ≤ D) :
    (1 : ℝ) / 12 * ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * Real.log (p : ℝ) +
        (1 : ℝ) / 2 * Real.log (1 + (D : ℝ) ^ (-(1 : ℝ) / 6)) =
      Real.log (D : ℝ) / 12 + (1 : ℝ) / 2 * Real.log (1 + (D : ℝ) ^ (-(1 : ℝ) / 6)) := by
  have hD_ne : D ≠ 0 := by omega
  have hprod : ∏ p ∈ D.primeFactors, p ^ (D.factorization p) = D := by
    have h := Nat.prod_factorization_pow_eq_self hD_ne
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hlog : ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * Real.log (p : ℝ) =
      Real.log (D : ℝ) := by
    conv_rhs => rw [← hprod]
    push_cast
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl ?_
      intro p _
      rw [Real.log_pow]
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) :=
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      exact pow_ne_zero _ (ne_of_gt hp_pos)
  rw [hlog]
  ring

/-- **Target 6 (Sec. 2.1–2.2 Eqs. (2.4), (2.7), Lemma 2.1(3), Prop. 2.2 — Unconditional):**
1. Primitive 12th root of unity identities: `ζ₁₂^12 = 1`, `ζ₁₂^6 = -1`, `ζ₁₂^3 = I`,
   `‖ζ₁₂‖ = 1`, `ζ₁₂⁻¹ - ζ₁₂ = -I` (unimodularity `det P₀ = -I`), and complex-conjugation
   row-swap symmetry `star (t + 1) = t⁻¹ (t + 1)` and `star (ζ₁₂ t + ζ₁₂⁻¹) = t⁻¹ (ζ₁₂ t + ζ₁₂⁻¹)`
   for every unit-modulus `t : ℂ`;
2. Distinctness of the `24` explicit split ratios `splitRatio24 z` whenever `‖z‖ = D^{-1/12}`
   (`D > 1`), describing the full Galois orbit in the degree-`24` cover;
3. Exact `2 × 2` Hermitian identity frame matrix `H_fr = I₂` (diagonal sums `= 1`, off-diagonal `= 0`)
   for the `24` split ratios at reciprocal radii `M⁻¹` and `M` (`M > 0`);
4. Exact split height identity `(1/12) ∑_{p ∣ D} v_p(D) log p + (1/2) log(1 + D^{-1/6}) = (log D)/12 + (1/2) log(1 + D^{-1/6})`
   for every `D ≥ 1`. -/
public theorem target6_galois_orbit_frame_and_split_height :
    (zeta12 ^ 12 = 1 ∧ zeta12 ^ 6 = -1 ∧ zeta12 ^ 3 = Complex.I ∧ ‖zeta12‖ = 1 ∧
      zeta12⁻¹ - zeta12 = -Complex.I ∧
      ∀ t : ℂ, ‖t‖ = 1 →
        star (t + 1) = t⁻¹ * (t + 1) ∧
        star (zeta12 * t + zeta12⁻¹) = t⁻¹ * (zeta12 * t + zeta12⁻¹)) ∧
    (∀ (D : ℝ) (z : ℂ), 1 < D → ‖z‖ = D ^ (-(1 : ℝ) / 12) →
      Function.Injective (splitRatio24 z)) ∧
    (∀ (M : ℝ) (z : ℂ), 0 < M → ‖z‖ = M⁻¹ →
      ((12 : ℂ)⁻¹ * ∑ i : Fin 24,
        (((‖splitRatio24 z i‖ ^ 2 / (‖splitRatio24 z i‖ ^ 2 + 1) : ℝ) : ℂ))) = 1 ∧
      ((12 : ℂ)⁻¹ * ∑ i : Fin 24,
        (((1 / (‖splitRatio24 z i‖ ^ 2 + 1) : ℝ) : ℂ))) = 1 ∧
      ((12 : ℂ)⁻¹ * ∑ i : Fin 24,
        splitRatio24 z i / (((‖splitRatio24 z i‖ ^ 2 + 1 : ℝ) : ℂ))) = 0) ∧
    (∀ D : ℕ, 1 ≤ D →
      (1 : ℝ) / 12 * ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * Real.log (p : ℝ) +
          (1 : ℝ) / 2 * Real.log (1 + (D : ℝ) ^ (-(1 : ℝ) / 6)) =
        Real.log (D : ℝ) / 12 + (1 : ℝ) / 2 * Real.log (1 + (D : ℝ) ^ (-(1 : ℝ) / 6))) :=
  ⟨zeta12_identities, splitRatio24_injective, hermitian_frame_identity, split_height_log_identity⟩

end BrocardFactorial
