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

public import BrocardFactorial.LocalConditions
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Coherence of the local choices

A place is represented by one embedding into the completed algebraic
closure. All embeddings inducing the same absolute value use the same
global active direction or the same inactive denominator. Multiplying
an integral representative by a nonzero scalar leaves the ratio fixed.
-/

public section
noncomputable section
namespace BrocardFactorial

variable {E : Type*} [Field E] {p : ℕ} [Fact p.Prime]

/-- ActiveTest chooses a *single global* root, valid for every embedding
inducing the given place. It works in every matching integral flag chart. -/
theorem active_place_direction {ζ z : E} (hζ : IsPrimitiveRoot ζ 12)
    (i : E →+* ℂ_[p]) {C q : ℝ} (hi : ActiveTest (i z) C q) :
    ∃ t : E, t ^ 12 = 1 ∧
      ∀ j : E →+* ℂ_[p], (∀ x, ‖j x‖ = ‖i x‖) → ActiveTest (j z) C q →
        ‖j z - j t‖ = (p : ℝ) ^ (-C) ∧
        ∀ K : Subfield ℂ_[p], ContainsDirections K →
          ∀ a b c d : ℂ_[p], IntegralChart K a b c d → c * j t + d = 0 →
            ‖a * j z + b‖ = 1 ∧ (c * j z + d) / (a * j z + b) ∈ K ∧
            ‖(c * j z + d) / (a * j z + b)‖ = (p : ℝ) ^ (-C) := by
  obtain ⟨_, t, ht, hdist, _, _⟩ := hi
  obtain ⟨k, _, hk⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one ht
  have heq : i (ζ ^ k) = t := by rw [map_pow, hk]
  have hpow : (ζ ^ k) ^ 12 = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  refine ⟨ζ ^ k, hpow, ?_⟩
  intro j hplace hj
  obtain ⟨_, s, _, _, huniq, hcharts⟩ := hj
  have hdist' : ‖j z - j (ζ ^ k)‖ = (p : ℝ) ^ (-C) := by
    rw [← map_sub, hplace, map_sub, heq, hdist]
  have hs := huniq (j (ζ ^ k)) (by rw [← map_pow, hpow, map_one]) hdist'
  exact ⟨hdist', hs.symm ▸ hcharts⟩

/-- A scalar multiple of a representative gives exactly the same ratio. -/
theorem scale_ratio {scalar : E} (h : scalar ≠ 0) (x y : E) : scalar * x / (scalar * y) = x / y :=
  mul_div_mul_left _ _ h

private lemma inactive_scaled {z : ℂ_[p]} (hz : z ≠ 0) {loss : ℝ}
    (hi : InactiveTest z loss) {K : Subfield ℂ_[p]} (hK : ContainsDirections K)
    {a b c d : ℂ_[p]} (hc : IntegralChart K a b c d) {P : ℂ_[p] → Prop}
    (hP : DefectClosure K loss P) :
    let r := a*z + b
    let s := c*z + d
    (‖s‖ ≤ ‖r‖ → r ≠ 0 ∧ ‖s/r‖ ≤ 1 ∧ P (s/r)) ∧
    (‖r‖ ≤ ‖s‖ → s ≠ 0 ∧ ‖r/s‖ ≤ 1 ∧ P (r/s)) := by
  obtain ⟨x,y,hxy,_,hcharts⟩ := hi
  obtain ⟨hm,h⟩ := hcharts K hK a b c d hc
  obtain ⟨k,hk,hx,hy⟩ : ∃ k : ℂ_[p], k ≠ 0 ∧ x = k*z ∧ y = k := by
    rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨1, one_ne_zero, by rwa [one_mul], hy⟩
    · exact ⟨z⁻¹, inv_ne_zero hz, by rwa [inv_mul_cancel₀ hz], hy⟩
  have he (a b : ℂ_[p]) : a*x + b*y = k*(a*z + b) := by rw [hx,hy]; ring
  have hh := h P hP
  rw [he, he] at hm hh
  rw [scale_ratio hk, scale_ratio hk] at hh
  have hn : ∀ u : ℂ_[p], ‖k*u‖ = 1 → u ≠ 0 := by
    intro u h r
    simp [r] at h
  constructor
  · intro hle
    have h' : ‖k*(c*z+d)‖ ≤ ‖k*(a*z+b)‖ := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg k)
    rw [max_eq_left h'] at hm
    exact ⟨hn _ hm, hh.1 hm⟩
  · intro hle
    have h' : ‖k*(a*z+b)‖ ≤ ‖k*(c*z+d)‖ := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg k)
    rw [max_eq_right h'] at hm
    exact ⟨hn _ hm, hh.2 hm⟩

/-- A single comparison of the original row entries at i picks the
inactive denominator, including a deterministic choice at ties. -/
theorem inactive_place_coordinate {z : E} (hz : z ≠ 0) (a b c d : E)
    (i : E →+* ℂ_[p]) :
    let r := a*z + b
    let s := c*z + d
    let den := if ‖i s‖ ≤ ‖i r‖ then r else s
    let num := if ‖i s‖ ≤ ‖i r‖ then s else r
    ∀ (j : E →+* ℂ_[p]), (∀ x, ‖j x‖ = ‖i x‖) →
      ∀ loss : ℝ, InactiveTest (j z) loss →
      ∀ K : Subfield ℂ_[p], ContainsDirections K → IntegralChart K (j a) (j b) (j c) (j d) →
      ∀ P, DefectClosure K loss P →
        den ≠ 0 ∧ ‖j (num / den)‖ ≤ 1 ∧ P (j (num / den)) := by
  intro r s den num j hplace loss hj K hK hchart P hP
  have h := inactive_scaled (show j z ≠ 0 from (map_ne_zero_iff j j.injective).mpr hz)
    hj hK hchart hP
  change (‖j c * j z + j d‖ ≤ ‖j a * j z + j b‖ → _) ∧ _ at h
  unfold den num
  rw [← hplace s, ← hplace r]
  split
  · rename_i hle
    simp only [r,s,map_add,map_mul,map_div₀] at hle ⊢
    obtain ⟨hn,hr⟩ := h.1 hle
    refine ⟨?_, hr⟩
    intro hzero
    exact hn (by rw [← map_mul, ← map_add, hzero, map_zero])
  · rename_i hn
    have hle := le_of_not_ge hn
    simp only [r,s,map_add,map_mul,map_div₀] at hle ⊢
    obtain ⟨hne,hs⟩ := h.2 hle
    refine ⟨?_, hs⟩
    intro hzero
    exact hne (by rw [← map_mul, ← map_add, hzero, map_zero])

end BrocardFactorial
end
