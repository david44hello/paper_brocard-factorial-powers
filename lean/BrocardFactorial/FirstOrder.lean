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
public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Tactic

/-!
# The first-order bound at inactive places

The data below are stated in multiplicative norms, with |p| = p⁻¹.
The hypotheses below model the integral ring and first-order quotient calculation
using only the algebraic laws from [OAI26emw, Lemma 2.7 and Definition 2.8] needed
here (the abstract interface does not force surjectivity of i, a square-zero
evaluation kernel, or algebraic locality). In particular no estimate on a
derivative of the twelfth root is an input.
-/

@[expose] public section

namespace BrocardFactorial
noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B] {p : ℕ} [Fact p.Prime]

/-- Abstract commutative-ring data modeling a first-order quotient with distinguished
element `ξ` whose image `i ξ` has square zero. The laws below record only the
algebraic properties used in the first-order calculation (they do not require `i` to
be surjective, `ker θ` to have square zero, or either ring to be algebraically local).
The real-valued function `G` is a multiplicative ultrametric seminorm on `A`
dominating `‖θ (i ·)‖` with `G ξ = p^{-g₀(p)}` (its intended external realization is
the canonical period ring, first-order quotient, and Gauss norm on `A_{F₀}` in
`[OAI26emw, Lemma 2.7 and Definition 2.8]`). -/
structure JetRing (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B] where
  i : A →+* B
  θ : B →+* ℂ_[p]
  ξ : A
  G : A → ℝ
  square_zero : i ξ ^ 2 = 0
  eval_zero : θ (i ξ) = 0
  annihilator : ∀ x : B, i ξ * x = 0 → θ x = 0
  generator : ∀ x : A, θ (i x) = 0 → ∃ w : A, x = ξ * w
  integral : ∀ x, ‖θ (i x)‖ ≤ 1
  contraction : ∀ x, ‖θ (i x)‖ ≤ G x
  gauss_sub : ∀ x y, G (x - y) ≤ max (G x) (G y)
  gauss_mul : ∀ x y, G (x * y) = G x * G y
  gauss_param : G ξ = (p : ℝ) ^ (-g0Val p)

namespace JetRing
variable (J : JetRing p A B)

/-- Abstract first-order expansion modeling equation (3.5), including the derivative factor. -/
theorem power_coefficient {u b Z : B} (hu : u = Z + J.i J.ξ * b) :
    u ^ 12 - Z ^ 12 = J.i J.ξ * (12 * Z ^ 11 * b) := by
  have hf (n : ℕ) : u ^ (n+1) = Z ^ (n+1) + J.i J.ξ * ((↑n + 1) * Z ^ n * b) := by
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [pow_succ u, ih, hu, Nat.cast_succ]
      linear_combination ((n + 1 : B) * Z ^ n * b ^ 2) * J.square_zero
  have h := hf 11
  norm_num at h
  rw [h]
  ring

/-- If the twelfth power has an integral lift of Gauss norm at most R,
and the same is true for the twelfth power of the chosen lift, then the
derivative times the coefficient is integral and has norm at most R / |ξ|. -/
theorem derivative_bound {u b : B} {a Z : A} {R : ℝ}
    (hu : u = J.i Z + J.i J.ξ * b) (ha : u ^ 12 = J.i a)
    (hG : J.G a ≤ R) (hZ : J.G (Z ^ 12) ≤ R) :
    let d := ‖(12 : ℂ_[p])‖ * ‖J.θ u‖ ^ 11 * ‖J.θ b‖
    d ≤ 1 ∧ (p : ℝ) ^ (-g0Val p) * d ≤ R := by
  have he := J.power_coefficient hu
  rw [ha, ← map_pow, ← map_sub] at he
  obtain ⟨w, hw⟩ := J.generator (a - Z ^ 12) (by rw [he, map_mul, J.eval_zero, zero_mul])
  have eq : J.θ (J.i w) = 12 * (J.θ u) ^ 11 * J.θ b := by
    have hz : J.θ u = J.θ (J.i Z) := by
      rw [hu, map_add, map_mul, J.eval_zero, zero_mul, add_zero]
    have hh := J.annihilator (J.i w - 12 * J.i Z ^ 11 * b) (by
      rw [mul_sub, ← map_mul, ← hw, he, sub_self])
    rw [map_sub, map_mul, map_mul, map_ofNat, map_pow, ← hz] at hh
    exact sub_eq_zero.mp hh
  have hbound := (J.gauss_sub a (Z ^ 12)).trans (max_le hG hZ)
  rw [hw, J.gauss_mul, J.gauss_param] at hbound
  dsimp only
  rw [← norm_pow, ← norm_mul, ← norm_mul, ← eq]
  exact ⟨J.integral w, (mul_le_mul_of_nonneg_left (J.contraction w)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hbound⟩

/-- Pole bound (3.6) and (6.7). This also gives zero defect for a tame
unit, using integrality before dividing by the derivative. -/
theorem pole_coefficient {u b : B} {a Z : A} {r : ℕ}
    (hu : u = J.i Z + J.i J.ξ * b) (ha : u ^ 12 = J.i a)
    (hG : J.G a ≤ (p : ℝ) ^ (-(r : ℝ))) (hZ : J.G (Z ^ 12) ≤ (p : ℝ) ^ (-(r : ℝ)))
    (hv : ‖J.θ u‖ = (p : ℝ) ^ (-(r : ℝ) / 12)) :
    ‖J.θ b‖ ≤ (p : ℝ) ^ localDefect p r ∧ (3 < p → r = 0 → ‖J.θ b‖ ≤ 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h12 : ‖(12 : ℂ_[p])‖ = (p : ℝ) ^ (-((12 : ℕ).factorization p : ℝ)) := by
    have e := norm_algebraMap' ℂ_[p] ((12 : ℕ) : ℚ_[p])
    rw [map_natCast, Padic.norm_eq_zpow_neg_valuation (by norm_num),
      Padic.valuation_natCast, ← Nat.factorization_def _ hp, ← Real.rpow_intCast] at e
    simpa only [Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat] using e
  obtain ⟨hi, hd⟩ := J.derivative_bound hu ha hG hZ
  rw [h12, hv] at hd hi
  constructor
  · rw [← Real.rpow_mul_natCast hp0.le, ← Real.rpow_add hp0, ← mul_assoc,
      ← Real.rpow_add hp0] at hd
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hp1.le
      (le_max_right 0 (g0Val p + ((12 : ℕ).factorization p : ℝ) - (r : ℝ) / 12)))
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp0
      (-g0Val p + (-((12 : ℕ).factorization p : ℝ) + (-(r : ℝ) / 12) * ↑(11 : ℕ))))
    rw [← Real.rpow_add hp0]
    convert hd using 2
    push_cast
    ring
  · intro ht hr
    have hn : ¬p ∣ 12 := by
      rw [show (12 : ℕ) = 2 * 2 * 3 by decide, hp.dvd_mul, hp.dvd_mul]
      have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
      have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
      simp [h2, h3]
    simpa [hr, Nat.factorization_eq_zero_of_not_dvd hn] using hi

end JetRing
end
end BrocardFactorial
