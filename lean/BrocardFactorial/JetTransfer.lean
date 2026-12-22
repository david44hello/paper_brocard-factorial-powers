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

public import BrocardFactorial.IntegralFlags
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic

/-!
# Transfer through the flag coordinate

This proves the first-order transfer rules used from [OAI26emw, Lemma 15.12]
from abstract ring, subfield, and lift data (`JetRing`, `ContainsDirections`,
and `LocalLifts`). The variable `K` is any subfield of `ℂ_[p]` satisfying the
displayed containment, algebraicity, and scalar-lift laws; its intended external
realization in `[OAI26emw, §§15.2, 15.4]` is the unramified compositum
containing the twelfth roots of unity.
-/

@[expose] public section
noncomputable section
namespace BrocardFactorial
open IsUltrametricDist

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]

namespace JetRing
variable (J : JetRing p A B)

/-- Relative to two integral lifts of the same element, the difference of
the coefficients is integral. The Gauss norms give a sharper estimate. -/
theorem change_lift {a a' : A} {b b' : B}
    (h : J.i a + J.i J.ξ * b = J.i a' + J.i J.ξ * b') :
    ‖J.θ b - J.θ b'‖ ≤ 1 ∧
      (p : ℝ) ^ (-g0Val p) * ‖J.θ b - J.θ b'‖ ≤ max (J.G a') (J.G a) := by
  have he : J.i (a' - a) = J.i J.ξ * (b - b') := by
    rw [map_sub]
    linear_combination -h
  obtain ⟨w, hw⟩ := J.generator (a' - a) (by rw [he, map_mul, J.eval_zero, zero_mul])
  have he' := J.annihilator (J.i w - (b - b')) (by
    rw [mul_sub, ← map_mul, ← hw, he, sub_self])
  rw [map_sub, map_sub, sub_eq_zero] at he'
  rw [← he']
  have hG := J.gauss_sub a' a
  rw [hw, J.gauss_mul, J.gauss_param] at hG
  exact ⟨J.integral w, (mul_le_mul_of_nonneg_left (J.contraction w)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hG⟩

private lemma product_expansion {x y : B} {a a' : A} {b b' : B}
    (hx : x = J.i a + J.i J.ξ * b) (hy : y = J.i a' + J.i J.ξ * b') :
    x * y = J.i (a * a') + J.i J.ξ * (J.i a * b' + J.i a' * b) := by
  rw [hx,hy,map_mul]
  linear_combination b * b' * J.square_zero

end JetRing

/-- Algebraic elements of the completed algebraic closure. -/
abbrev LocalAlg (p : ℕ) [Fact p.Prime] := algebraicClosure ℚ_[p] ℂ_[p]

/-- Data from [OAI26emw, §2 and §15.4] before applying the transfer lemma.
The map f is a lift on algebraic elements. Brackets give decompositions,
with no premise on the size of the coefficient. -/
structure LocalLifts (J : JetRing p A B) (K : Subfield ℂ_[p]) where
  f : LocalAlg p →+* B
  residue : ∀ x, J.θ (f x) = (x : ℂ_[p])
  algebraic : ∀ x ∈ K, x ∈ LocalAlg p
  scalar : ∀ x : LocalAlg p, (x : ℂ_[p]) ∈ K → ‖(x : ℂ_[p])‖ ≤ 1 →
    ∃ a : A, f x = J.i a ∧ J.G a = ‖(x : ℂ_[p])‖
  bracket : ∀ x : LocalAlg p, ‖(x : ℂ_[p])‖ ≤ 1 →
    ∃ (Z : A) (b : B), f x = J.i Z + J.i J.ξ * b ∧ J.G Z = ‖(x : ℂ_[p])‖

namespace LocalLifts
variable {J : JetRing p A B} {K : Subfield ℂ_[p]} (T : LocalLifts J K)

/-- Integral algebraic element admitting a bounded first-order coefficient. -/
def HasDefect (loss : ℝ) (u : ℂ_[p]) : Prop :=
  ∃ x : LocalAlg p, (x : ℂ_[p]) = u ∧ ‖u‖ ≤ 1 ∧
    ∃ (a : A) (b : B), T.f x = J.i a + J.i J.ξ * b ∧ ‖J.θ b‖ ≤ (p : ℝ) ^ loss

private lemma coefficient_integral {a : A} {b : B} (h : (1 : B) = J.i a + J.i J.ξ * b) :
    ‖J.θ b‖ ≤ 1 := by
  have he : J.i a + J.i J.ξ * b = J.i 1 + J.i J.ξ * 0 := by simp [← h]
  simpa using (J.change_lift he).1

private lemma defect_inverse {loss : ℝ} (hl : 0 ≤ loss) {u : ℂ_[p]}
    (hu : T.HasDefect loss u) (hn : ‖u‖ = 1) : T.HasDefect loss u⁻¹ := by
  obtain ⟨x,rfl,_,a,b,hx,hb⟩ := hu
  have hxi : ‖((x⁻¹ : LocalAlg p) : ℂ_[p])‖ = 1 := by simp [norm_inv, hn]
  obtain ⟨Z,c,hc,_⟩ := T.bracket x⁻¹ hxi.le
  refine ⟨x⁻¹, rfl, hxi.le, Z, c, hc, ?_⟩
  have hx0 : x ≠ 0 := by
    intro he
    simp [he] at hn
  have hprod := J.product_expansion hx hc
  rw [← map_mul, mul_inv_cancel₀ hx0, map_one] at hprod
  have ha : ‖J.θ (J.i a)‖ = 1 := by
    rw [← T.residue x, hx, map_add, map_mul, J.eval_zero, zero_mul, add_zero] at hn
    exact hn
  have hi := coefficient_integral (J := J) hprod
  rw [map_add, map_mul, map_mul] at hi
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hle : ‖-(J.θ (J.i Z) * J.θ b)‖ ≤ (p : ℝ) ^ loss := by
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (J.integral Z)).trans hb
  have hh := (norm_add_le_max _ _).trans
    (max_le (hi.trans (Real.one_le_rpow hp1 hl)) hle)
  rwa [add_neg_cancel_right, norm_mul, ha, one_mul] at hh

/-- For any integral representative the same nonnegative loss is valid. -/
theorem all_lifts {loss : ℝ} (hl : 0 ≤ loss) {x : LocalAlg p}
    (h : T.HasDefect loss x) {a : A} {b : B}
    (he : T.f x = J.i a + J.i J.ξ * b) : ‖J.θ b‖ ≤ (p : ℝ) ^ loss := by
  obtain ⟨y,hy,_,a',b',he',hb⟩ := h
  have hxy : y = x := Subtype.ext hy
  subst y
  have ht := (J.change_lift (he.symm.trans he')).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hle := (norm_add_le_max _ _).trans (max_le (ht.trans (Real.one_le_rpow hp1 hl)) hb)
  rwa [sub_add_cancel] at hle

/-- The transfer rules hold for the actual bounded-coefficient predicate
defined from any such lift data. -/
theorem defect_closure (hK : ContainsDirections K) {loss : ℝ} (hl : 0 ≤ loss) :
    DefectClosure K loss (T.HasDefect loss) := by
  refine ⟨?_, ?_, ?_, ?_, fun _ hu hn => T.defect_inverse hl hu hn⟩
  · intro u hu hn
    let x : LocalAlg p := ⟨u,T.algebraic u hu⟩
    obtain ⟨a,ha,_⟩ := T.scalar x hu hn
    exact ⟨x, rfl, hn, a, 0, by simp [ha], by rw [map_zero,norm_zero]; positivity⟩
  · rintro u hn ⟨n,hn',y,hy⟩ hb
    have halg : u ∈ LocalAlg p := by
      apply mem_algebraicClosure_iff.mpr
      apply IsAlgebraic.of_pow hn'
      rw [hy]
      exact isAlgebraic_algebraMap _
    let x : LocalAlg p := ⟨u,halg⟩
    obtain ⟨Z,b,he,hg⟩ := T.bracket x hn
    refine ⟨x,rfl,hn,Z,b,he,hb A B J (T.f x) b Z (T.residue x) he hg ?_⟩
    intro m w hw
    have hw' : ((x^m : LocalAlg p) : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] w := by
      simpa only [IntermediateField.coe_pow] using hw
    have hle : ‖((x^m : LocalAlg p) : ℂ_[p])‖ ≤ 1 := by
      rw [IntermediateField.coe_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hn
    obtain ⟨a,ha,hga⟩ := T.scalar (x^m) (hw'.symm ▸ hK.1 w) hle
    exact ⟨a, by rwa [map_pow] at ha, by rwa [hw', norm_algebraMap'] at hga⟩
  · rintro u v ⟨x,rfl,hx,a,b,ha,hb⟩ ⟨y,rfl,hy,c,d,hc,hd⟩
    refine ⟨x+y, rfl, (norm_add_le_max _ _).trans (max_le hx hy), a+c, b+d, ?_, ?_⟩
    · rw [map_add, map_add, ha, hc]
      ring
    · rw [map_add]
      exact (norm_add_le_max _ _).trans (max_le hb hd)
  · rintro u v ⟨x,rfl,hx,a,b,ha,hb⟩ ⟨y,rfl,hy,c,d,hc,hd⟩
    refine ⟨x*y, rfl, ?_, a*c, J.i a * d + J.i c * b, ?_, ?_⟩
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
    · rw [map_mul]
      exact J.product_expansion ha hc
    · rw [map_add, map_mul, map_mul]
      apply (norm_add_le_max _ _).trans
      rw [norm_mul, norm_mul]
      exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (J.integral a)).trans hd)
        ((mul_le_of_le_one_left (norm_nonneg _) (J.integral c)).trans hb)

/-- The stronger unramified estimate for any bracket of the prescribed
Gauss norm. In valuation notation this subtracts g₀ from the contact. -/
theorem unramified_coefficient (x : LocalAlg p) (hx : (x : ℂ_[p]) ∈ K)
    (hn : ‖(x : ℂ_[p])‖ ≤ 1) {Z : A} {b : B}
    (he : T.f x = J.i Z + J.i J.ξ * b) (hg : J.G Z = ‖(x : ℂ_[p])‖) :
    (p : ℝ) ^ (-g0Val p) * ‖J.θ b‖ ≤ ‖(x : ℂ_[p])‖ := by
  obtain ⟨a, ha, hga⟩ := T.scalar x hx hn
  have hh := (J.change_lift (b' := 0) (a' := a) (he.symm.trans (by simp [ha]))).2
  simpa [hg,hga] using hh

/-- With contact C at an active place, comparison q C ≤ C - g₀ gives
the desired first-order bound for every bracket of the required norm. -/
theorem active_coefficient {u : ℂ_[p]} (hu : u ∈ K) {C q : ℝ} (hc : 0 ≤ C)
    (hn : ‖u‖ = (p : ℝ) ^ (-C)) (hq : q*C ≤ C - g0Val p) :
    ∃ x : LocalAlg p, (x : ℂ_[p]) = u ∧
      ∃ (Z : A) (b : B), T.f x = J.i Z + J.i J.ξ * b ∧
        J.G Z = ‖u‖ ∧ ‖J.θ b‖ ≤ (p : ℝ) ^ (-(q*C)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hp0 : (0 : ℝ) < p := by linarith
  let x : LocalAlg p := ⟨u, T.algebraic u hu⟩
  have hx : ‖u‖ ≤ 1 := by
    rw [hn]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (neg_nonpos.mpr hc)
  obtain ⟨Z,b,he,hg⟩ := T.bracket x hx
  refine ⟨x,rfl,Z,b,he,hg,?_⟩
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp0 (-g0Val p))
  rw [← Real.rpow_add hp0]
  exact (T.unramified_coefficient x hu hx he hg).trans
    (hn.le.trans (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)))

/-- At an inactive place the transfer rules yield a coefficient for a
bracket with the original Gauss norm, including at loss zero. -/
theorem inactive_coefficient (hK : ContainsDirections K) {loss : ℝ} (hl : 0 ≤ loss)
    {u : ℂ_[p]} (h : ∀ P, DefectClosure K loss P → P u) :
    ∃ x : LocalAlg p, (x : ℂ_[p]) = u ∧
      ∃ (Z : A) (b : B), T.f x = J.i Z + J.i J.ξ * b ∧
        J.G Z = ‖u‖ ∧ ‖J.θ b‖ ≤ (p : ℝ) ^ loss := by
  have hd := h _ (T.defect_closure hK hl)
  obtain ⟨x,rfl,hx,_⟩ := hd
  obtain ⟨Z,b,he,hg⟩ := T.bracket x hx
  exact ⟨x,rfl,Z,b,he,hg,T.all_lifts hl (h _ (T.defect_closure hK hl)) he⟩

end LocalLifts

/-- For any compatible lift data, *every* bracket of the prescribed Gauss
norm has a coefficient bounded by the desired exponent. -/
def JetAt (s : ℂ_[p]) (d : ℝ) : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] (J : JetRing p A B)
    (K : Subfield ℂ_[p]), ContainsDirections K → ∀ T : LocalLifts J K,
      ∃ x : LocalAlg p, (x : ℂ_[p]) = s ∧
        ∀ (Z : A) (b : B), T.f x = J.i Z + J.i J.ξ * b → J.G Z = ‖s‖ →
          ‖J.θ b‖ ≤ (p : ℝ) ^ (-d)

private lemma jet_active {s : ℂ_[p]} {C q : ℝ} (hc : 0 ≤ C) (hq : q*C ≤ C - g0Val p)
    (hs : ∀ K : Subfield ℂ_[p], ContainsDirections K → s ∈ K ∧ ‖s‖ = (p : ℝ) ^ (-C)) :
    JetAt s (q*C) := by
  intro A B _ _ J K hK T
  obtain ⟨hm,hn⟩ := hs K hK
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hp0 : (0 : ℝ) < p := by linarith
  let x : LocalAlg p := ⟨s,T.algebraic s hm⟩
  have hx : ‖s‖ ≤ 1 := hn.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hp1 (neg_nonpos.mpr hc))
  refine ⟨x,rfl,?_⟩
  intro Z b he hg
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp0 (-g0Val p))
  rw [← Real.rpow_add hp0]
  exact (T.unramified_coefficient x hm hx he hg).trans
    (hn.le.trans (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)))

private lemma jet_inactive {s : ℂ_[p]} {loss : ℝ} (hl : 0 ≤ loss)
    (h : ∀ K : Subfield ℂ_[p], ContainsDirections K →
      ∀ P, DefectClosure K loss P → P s) : JetAt s (-loss) := by
  intro A B _ _ J K hK T
  have hd := h K hK _ (T.defect_closure hK hl)
  obtain ⟨x,rfl,_⟩ := hd
  refine ⟨x,rfl,?_⟩
  intro Z b he _
  rw [neg_neg]
  exact T.all_lifts hl (h K hK _ (T.defect_closure hK hl)) he

variable {E : Type*} [Field E] {ζ z : E}

private lemma top_directions : ContainsDirections (⊤ : Subfield ℂ_[p]) :=
  ⟨fun _ => trivial, fun _ _ => trivial⟩

/-- The local tests give a single integral flag, scalar and ratio per place,
including the coefficient bound for every inducing embedding. Both equations
for the representative persist under scaling by a nonzero element. -/
theorem realize_place (hζ : IsPrimitiveRoot ζ 12) (hz : z ≠ 0) (i : E →+* ℂ_[p])
    {C q loss : ℝ} (hc : 0 ≤ C) (hl : 0 ≤ loss) (hcl : 0 < C → loss = 0)
    (ht : ∀ j : E →+* ℂ_[p], (0 < C → ActiveTest (j z) C q) ∧
      (C = 0 → InactiveTest (j z) loss)) :
    ∃ x y u v r s : E,
      x ∈ traceRing ζ ∧ y ∈ traceRing ζ ∧ u ∈ traceRing ζ ∧ v ∈ traceRing ζ ∧
      (x*v - y*u = 1 ∨ x*v - y*u = -1) ∧ r ≠ 0 ∧
      (0 < C → ∃ t : E, t ^ 12 = 1 ∧ x * (ζ*t + ζ⁻¹) = y * (t+1)) ∧
      z+1 = r * (x + s*u) ∧ ζ*z+ζ⁻¹ = r * (y + s*v) ∧
      ∀ j : E →+* ℂ_[p], (∀ a, ‖j a‖ = ‖i a‖) →
        ‖j s‖ ≤ (p : ℝ) ^ (-C) ∧ JetAt (j s) (q*C - loss) := by
  rcases hc.eq_or_lt with h0 | hpos
  · subst C
    let r := z+1
    let s := ζ*z+ζ⁻¹
    let den := if ‖i s‖ ≤ ‖i r‖ then r else s
    let num := if ‖i s‖ ≤ ‖i r‖ then s else r
    have hflag := inactive_integral_flag hζ hz i
    have htrue : DefectClosure (⊤ : Subfield ℂ_[p]) loss (fun _ => True) := by
      unfold DefectClosure
      simp
    have hd : den ≠ 0 := (hflag i (fun _ => rfl) loss ((ht i).2 rfl)
      ⊤ top_directions _ htrue).1
    have htest (j : E →+* ℂ_[p]) (hj : ∀ a, ‖j a‖ = ‖i a‖) :
        ‖j (num/den)‖ ≤ (p : ℝ) ^ (-(0 : ℝ)) ∧ JetAt (j (num/den)) (q*0-loss) := by
      have hj' := hflag j hj loss ((ht j).2 rfl)
      rw [neg_zero, Real.rpow_zero, mul_zero, zero_sub]
      exact ⟨(hj' ⊤ top_directions _ htrue).2.1,
        jet_inactive hl (fun K hk P hP => (hj' K hk P hP).2.2)⟩
    have hr : den * (num / den) = num := mul_div_cancel₀ _ hd
    by_cases h : ‖i s‖ ≤ ‖i r‖
    · refine ⟨1,0,0,1,den,num/den,by simp,by simp,by simp,by simp,by simp,hd,
        by simp,?_,?_,htest⟩
      · rw [mul_zero, add_zero, mul_one, show den = r by simp [den,h]]
      · simp only [zero_add,mul_one,hr]
        exact (show num = s by simp [num,h]).symm
    · refine ⟨0,1,1,0,den,num/den,by simp,by simp,by simp,by simp,by simp,hd,
        by simp,?_,?_,htest⟩
      · simp only [zero_add,mul_one,hr]
        exact (show num = r by simp [num,h]).symm
      · rw [mul_zero, add_zero, mul_one, show den = s by simp [den,h]]
  · obtain ⟨t,x,y,u,v,h12,hx,hy,hu,hv,hdet,hdir,h1,h2,h3⟩ :=
      active_integral_flag hζ i ((ht i).1 hpos)
    let r := (v-u*ζ)*z + (v-u*ζ⁻¹)
    let s := (x*ζ-y)*z + (x*ζ⁻¹-y)
    have hr : r ≠ 0 := by
      have hu' : ‖i r‖ = 1 := (h3 i (fun _ => rfl) ((ht i).1 hpos) ⊤ top_directions).1
      intro he
      simp [he] at hu'
    refine ⟨x,y,u,v,r,s/r,hx,hy,hu,hv,.inl hdet,hr, fun _ => ⟨t,h12,hdir⟩,?_,?_,?_⟩
    · rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hr, mul_comm r, mul_comm s]
      exact h1.symm
    · rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hr, mul_comm r, mul_comm s]
      exact h2.symm
    · intro j hj
      have h := h3 j hj ((ht j).1 hpos)
      rw [hcl hpos, sub_zero]
      exact ⟨(h ⊤ top_directions).2.2.le,
        jet_active hc ((ht i).1 hpos).1 (fun K hK => (h K hK).2)⟩

end BrocardFactorial
end
