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

public import BrocardFactorial.ActiveContact
public import BrocardFactorial.FirstOrder

/-!
# Finite-place tests for the spectral inequality

The parameters c, loss and pole at p are in units of log p. The local
split ratios are allowed to range over a set containing every image of
the point. The tests impose no particular polynomial equation on it.

The subfield `K` can be any subfield of `ℂ_[p]` satisfying `ContainsDirections`
(containing `ℚ_p` and the twelfth roots of unity); its intended external
realization in `[OAI26emw, §§15.2, 15.4]` is the unramified compositum of the
local base with the cyclotomic field. A flag change acts on the split pair by a
matrix with integral entries and determinant of norm one.
-/

@[expose] public section
noncomputable section
namespace BrocardFactorial
variable {p : ℕ} [Fact p.Prime]

/-- Containment properties used of the unramified field in §15.2. -/
def ContainsDirections (K : Subfield ℂ_[p]) : Prop :=
  (∀ y : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] y ∈ K) ∧ (∀ t : ℂ_[p], t ^ 12 = 1 → t ∈ K)

/-- The transformation from split coordinates to the chosen flag basis. -/
def IntegralChart (K : Subfield ℂ_[p]) (a b c d : ℂ_[p]) : Prop :=
  a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ d ∈ K ∧
  ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1 ∧ ‖a*d - b*c‖ = 1

/-- An intrinsic active direction, its proximity in every flag basis for
that direction and the comparison with the unramified bound of Lemma 15.12. -/
def ActiveTest (z : ℂ_[p]) (C q : ℝ) : Prop :=
  q * C ≤ C - g0Val p ∧
  ∃ t : ℂ_[p], t ^ 12 = 1 ∧ ‖z - t‖ = (p : ℝ) ^ (-C) ∧
    (∀ s : ℂ_[p], s ^ 12 = 1 → ‖z - s‖ = (p : ℝ) ^ (-C) → s = t) ∧
    ∀ K : Subfield ℂ_[p], ContainsDirections K →
      ∀ a b c d : ℂ_[p], IntegralChart K a b c d → c*t + d = 0 →
        ‖a*z + b‖ = 1 ∧ (c*z + d) / (a*z + b) ∈ K ∧
          ‖(c*z + d) / (a*z + b)‖ = (p : ℝ) ^ (-C)

/-- Test against arbitrary `JetRing` data and individual elements `v, b, Z`
satisfying the displayed evaluation, decomposition, size, and scalar-power
laws (modeled on `[OAI26emw, Lemma 2.7, Def. 2.8]`, without requiring a
canonical lift map or coherence across different `u`). Whenever an integral
power is a ground-field scalar, the corresponding power of `v` lifts to `A`
with the same seminorm. Neither the exponent nor that scalar is prescribed. -/
def BracketBound (u : ℂ_[p]) (loss : ℝ) : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] (J : JetRing p A B)
    (v b : B) (Z : A), J.θ v = u → v = J.i Z + J.i J.ξ * b → J.G Z = ‖u‖ →
    (∀ (n : ℕ) (x : ℚ_[p]), u ^ n = algebraMap ℚ_[p] ℂ_[p] x →
      ∃ a, v ^ n = J.i a ∧ J.G a = ‖x‖) →
    ‖J.θ b‖ ≤ (p : ℝ) ^ loss

/-- Closure properties of a common defect bound `loss` in
[OAI26emw, Definition 15.11 and Lemma 15.12] (nonnegativity `0 ≤ loss` is imposed separately where needed, e.g. in `JetTransfer.defect_closure` and `EMWLocalData`). -/
def DefectClosure (K : Subfield ℂ_[p]) (loss : ℝ) (P : ℂ_[p] → Prop) : Prop :=
  (∀ u ∈ K, ‖u‖ ≤ 1 → P u) ∧
  (∀ u, ‖u‖ ≤ 1 → (∃ n : ℕ, 0 < n ∧ ∃ x : ℚ_[p], u ^ n = algebraMap ℚ_[p] ℂ_[p] x) →
    BracketBound u loss → P u) ∧
  (∀ u v, P u → P v → P (u + v)) ∧
  (∀ u v, P u → P v → P (u * v)) ∧
  (∀ u, P u → ‖u‖ = 1 → P u⁻¹)

/-- In either orientation a normalized split pair supplies an integral
coordinate. If both entries are units either choice works. -/
def InactiveTest (z : ℂ_[p]) (loss : ℝ) : Prop :=
  ∃ x y : ℂ_[p], ((x = z ∧ y = 1) ∨ (x = 1 ∧ y = z⁻¹)) ∧ max ‖x‖ ‖y‖ = 1 ∧
    ∀ K : Subfield ℂ_[p], ContainsDirections K →
      ∀ a b c d : ℂ_[p], IntegralChart K a b c d →
        let r := a*x + b*y
        let s := c*x + d*y
        max ‖r‖ ‖s‖ = 1 ∧
        ∀ P, DefectClosure K loss P →
          (‖r‖ = 1 → ‖s / r‖ ≤ 1 ∧ P (s / r)) ∧
          (‖s‖ = 1 → ‖r / s‖ ≤ 1 ∧ P (r / s))

/-- Input on finite places for the two intervals. The contact and loss
are uniform above each rational prime. The sum of local degree weights
above p is one. The variable W counts c before the interval factor. -/
def EMWLocalData (Z : ∀ (p : ℕ) [Fact p.Prime], Set ℂ_[p]) (q W L Hfin : ℝ) : Prop :=
  ∃ (S : Finset ℕ) (C loss pole : ℕ → ℝ),
    (∀ p ∈ S, Nat.Prime p) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      0 ≤ C p ∧ 0 ≤ loss p ∧ 0 ≤ pole p ∧
      (p ∉ S → C p = 0 ∧ loss p = 0 ∧ pole p = 0) ∧
      (0 < C p → loss p = 0) ∧
      ∀ z ∈ Z p, Real.log (max ‖z‖ 1) = pole p * Real.log p ∧
        (0 < C p → ActiveTest z (C p) q) ∧ (C p = 0 → InactiveTest z (loss p))) ∧
    W = ∑ p ∈ S, C p * Real.log p ∧
    L = ∑ p ∈ S, loss p * Real.log p ∧
    Hfin = ∑ p ∈ S, pole p * Real.log p

end BrocardFactorial
end
