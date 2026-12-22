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

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Hensel lifting for the twelfth-power cover

Write the cover as D z^12 = D - N, avoiding division in the integral polynomial.
Whenever p ∤ D, N ≠ 0, and m = v_p(N) > 2 v_p(12), a single unit lift y in the
ground field works for every choice of z. The direction z/y is the unique twelfth
root of unity at distance p^(-(m-v_p(12))). This includes the wild cases (p = 2, 3).
-/

public section

namespace BrocardFactorial

open IsUltrametricDist Polynomial

section Ultra
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private lemma unit_of_close {x : K} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have he : ‖x - 1‖ < ‖(1 : K)‖ := by simpa using h
  simpa using (norm_add_eq_max_of_norm_ne_norm he.ne).trans (max_eq_right he.le)

private lemma geom_error {x : K} (hx : ‖x‖ = 1) (n : ℕ) :
    ‖(∑ i ∈ Finset.range n, x ^ i) - (n : K)‖ ≤ ‖x - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geom_sum_succ, Nat.cast_succ, show
      x * (∑ i ∈ Finset.range n, x ^ i) + 1 - (n + 1 : K) =
      x * ((∑ i ∈ Finset.range n, x ^ i) - (n : K)) + (x - 1) * n by ring]
    apply (norm_add_le_max _ _).trans
    rw [norm_mul, hx, one_mul, norm_mul]
    exact max_le ih (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K n))

private lemma exact_twelfth {x : K} (h : ‖x - 1‖ < ‖(12 : K)‖) :
    ‖x ^ 12 - 1‖ = ‖(12 : K)‖ * ‖x - 1‖ := by
  have ht : ‖(12 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 12
  have hsum := geom_error (unit_of_close (h.trans_le ht)) 12
  norm_num at hsum
  have he := hsum.trans_lt h
  have hnorm := (norm_add_eq_max_of_norm_ne_norm he.ne).trans (max_eq_right he.le)
  rw [sub_add_cancel] at hnorm
  rw [← geom_sum_mul, norm_mul, hnorm]

private lemma sub_bound {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

/-- A unimodular change of basis preserves the sup norm of a normalized row.
The two inputs can be interchanged before applying this result at a pole. -/
theorem split_sup_unit {a b c d x y : K}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hdet : ‖a * d - b * c‖ = 1) (hxy : max ‖x‖ ‖y‖ = 1) :
    max ‖a * x + b * y‖ ‖c * x + d * y‖ = 1 := by
  let f := a * x + b * y
  let g := c * x + d * y
  have bound (u v : K) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      ‖u * x + v * y‖ ≤ 1 := by
    apply (norm_add_le_max _ _).trans
    rw [← hxy]
    rw [norm_mul, norm_mul]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hu)
      (mul_le_of_le_one_left (norm_nonneg _) hv)
  apply le_antisymm (max_le (bound a b ha hb) (bound c d hc hd))
  have rev (u v w : K) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
      (heq : w * (a*d - b*c) = u*f - v*g) : ‖w‖ ≤ max ‖f‖ ‖g‖ := by
    calc
      ‖w‖ = ‖w * (a*d - b*c)‖ := by rw [norm_mul, hdet, mul_one]
      _ ≤ _ := by
        rw [heq]
        apply sub_bound
        · rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (le_max_left _ _)
        · rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (le_max_right _ _)
  calc
    1 = max ‖x‖ ‖y‖ := hxy.symm
    _ ≤ _ := max_le (rev d b x hd hb (by unfold f g; ring))
      (rev (-c) (-a) y (by rwa [norm_neg]) (by rwa [norm_neg]) (by unfold f g; ring))

/-- For the entries of the split matrix followed by the inverse flag basis,
the second coordinate vanishes at the direction t. At a nearby point z the
first coordinate is a unit and the ratio has exactly the contact norm. -/
theorem flag_contact {a b c d z t : K}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hdet : ‖a * d - b * c‖ = 1) (ht : ‖t‖ = 1) (hflag : c * t + d = 0)
    (hzt : ‖z - t‖ < 1) :
    ‖a * z + b‖ = 1 ∧ ‖(c * z + d) / (a * z + b)‖ = ‖z - t‖ := by
  have hf := split_sup_unit ha hb hc hd hdet (x := t) (y := 1) (by simp [ht])
  rw [mul_one, mul_one, hflag, norm_zero, max_eq_left (norm_nonneg _)] at hf
  have hc1 : ‖c‖ = 1 := by
    rw [show a * d - b * c = -(a * t + b) * c by
      linear_combination a * hflag, norm_mul, norm_neg, hf, one_mul] at hdet
    exact hdet
  have hz : ‖a * z + b‖ = 1 := by
    have h : ‖a * (z - t)‖ < ‖a * t + b‖ := by
      rw [hf, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hzt
    rw [show a * z + b = a * (z - t) + (a * t + b) by ring,
      norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le, hf]
  refine ⟨hz, ?_⟩
  rw [norm_div, hz, div_one, show c * z + d = c * (z - t) by linear_combination hflag,
    norm_mul, hc1, one_mul]

omit [IsUltrametricDist K] in
private lemma mu_unit {t : K} (ht : t ^ 12 = 1) : ‖t‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg t) zero_le_one (by decide : 12 ≠ 0)).mp
  rw [← norm_pow, ht, norm_one, one_pow]

private lemma unique_near_mu {z t s : K} (ht : t ^ 12 = 1) (hs : s ^ 12 = 1)
    (hzt : ‖z - t‖ < ‖(12 : K)‖) (hzs : ‖z - s‖ < ‖(12 : K)‖) : s = t := by
  have ht0 : t ≠ 0 := norm_ne_zero_iff.mp (by rw [mu_unit ht]; exact one_ne_zero)
  have hst : ‖s / t - 1‖ < ‖(12 : K)‖ := by
    rw [div_sub_one ht0, norm_div, mu_unit ht, div_one, ← sub_add_sub_cancel s z t]
    apply (norm_add_le_max _ _).trans_lt
    rw [norm_sub_rev s z]
    exact max_lt hzs hzt
  have hh := exact_twelfth hst
  rw [div_pow, hs, ht, div_one, sub_self, norm_zero] at hh
  have hpos := (norm_nonneg _).trans_lt hst
  have he := norm_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hpos.ne')
  exact (div_eq_one_iff_eq ht0).mp (sub_eq_zero.mp he)

end Ultra

variable {p : ℕ} [hp : Fact p.Prime]

private lemma padic_natural_norm {a : ℕ} (ha : a ≠ 0) :
    ‖(a : ℚ_[p])‖ = (p : ℝ) ^ (-(a.factorization p : ℤ)) := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast ha),
    Padic.valuation_natCast, Nat.factorization_def _ hp.out]

/-- A ground-field unit solving the cover equation at every active prime.
The exponent of the distance to 1 is exact, including at 2 and 3. -/
theorem active_hensel_unit {D N : ℕ} (hD : ¬ p ∣ D) (hN : N ≠ 0)
    (hm : 2 * (12 : ℕ).factorization p < N.factorization p) :
    ∃ y : ℚ_[p], (D : ℚ_[p]) * y ^ 12 = D - (N : ℚ_[p]) ∧ ‖y‖ = 1 ∧
      ‖y - 1‖ = (p : ℝ) ^ (((12 : ℕ).factorization p : ℤ) - N.factorization p) ∧
      ‖y - 1‖ < ‖(12 : ℚ_[p])‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hD1 : ‖(D : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hD)
  have h12 : ‖(12 : ℚ_[p])‖ = (p : ℝ) ^ (-((12 : ℕ).factorization p : ℤ)) := by
    simpa only [Nat.cast_ofNat] using
      (padic_natural_norm (p := p) (a := 12) (by decide))
  have hs : ‖(N : ℚ_[p])‖ < ‖(12 : ℚ_[p])‖ ^ 2 := by
    rw [padic_natural_norm hN, h12, sq, ← zpow_add₀ (by linarith : (p : ℝ) ≠ 0),
      zpow_lt_zpow_iff_right₀ hp1]
    omega
  let F : Polynomial ℤ_[p] := C (D : ℤ_[p]) * (X ^ 12 - 1) + C (N : ℤ_[p])
  have hval : F.aeval (1 : ℤ_[p]) = (N : ℤ_[p]) := by simp [F]
  have hder : ‖F.derivative.aeval (1 : ℤ_[p])‖ = ‖(12 : ℚ_[p])‖ := by
    simp only [F, derivative_add, derivative_C_mul, derivative_sub, derivative_X_pow,
      derivative_one, derivative_C, sub_zero, add_zero, map_mul, aeval_C, map_pow,
      aeval_X, one_pow, mul_one, norm_mul]
    change ‖(D : ℚ_[p])‖ * ‖(12 : ℚ_[p])‖ = _
    rw [hD1, one_mul]
  have hcrit : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hder, hval]
    exact hs
  obtain ⟨w, hw, hclose, _, _⟩ := hensels_lemma hcrit
  rw [hder] at hclose
  let y : ℚ_[p] := w
  have hy : ‖y - 1‖ < ‖(12 : ℚ_[p])‖ := hclose
  have heq : (D : ℚ_[p]) * (y ^ 12 - 1) = -(N : ℚ_[p]) := by
    have hh : (D : ℤ_[p]) * (w ^ 12 - 1) = -(N : ℤ_[p]) :=
      eq_neg_of_add_eq_zero_left (by simpa [F] using hw)
    exact congrArg (fun a : ℤ_[p] => (a : ℚ_[p])) hh
  have hle : ‖(12 : ℚ_[p])‖ ≤ 1 := by simpa using norm_natCast_le_one ℚ_[p] 12
  refine ⟨y, by rw [mul_sub, mul_one] at heq; linear_combination heq,
    unit_of_close (hy.trans_le hle), ?_, hy⟩
  have hn := congrArg norm heq
  rw [norm_mul, hD1, one_mul, exact_twelfth hy, norm_neg, padic_natural_norm hN, h12] at hn
  apply mul_left_cancel₀ (show (p : ℝ) ^ (-((12 : ℕ).factorization p : ℤ)) ≠ 0 by positivity)
  rw [hn, ← zpow_add₀ (by linarith : (p : ℝ) ≠ 0)]
  congr 1
  omega

/-- The Hensel solution identifies the unique active direction in every
embedding into the completed algebraic closure. In particular z belongs to
the field generated by the twelfth roots of unity over the ground field. -/
theorem active_contact {D N : ℕ} (hD : ¬ p ∣ D) (hN : N ≠ 0)
    (hm : 2 * (12 : ℕ).factorization p < N.factorization p) :
    ∃ y : ℚ_[p], ‖y‖ = 1 ∧ ∀ z : ℂ_[p], D * z ^ 12 = D - (N : ℂ_[p]) →
      ∃ t : ℂ_[p], t ^ 12 = 1 ∧ z = t * algebraMap ℚ_[p] ℂ_[p] y ∧
        ‖z - t‖ = (p : ℝ) ^ (((12 : ℕ).factorization p : ℤ) - N.factorization p) ∧
        ‖z - t‖ < ‖(12 : ℂ_[p])‖ ∧
        ∀ s : ℂ_[p], s ^ 12 = 1 → ‖z - s‖ < ‖(12 : ℂ_[p])‖ → s = t := by
  obtain ⟨y, hy, hu, hdist, hclose⟩ := active_hensel_unit hD hN hm
  refine ⟨y, hu, fun z hz => ?_⟩
  let f := algebraMap ℚ_[p] ℂ_[p]
  have hu' : ‖f y‖ = 1 := (norm_algebraMap' _ _).trans hu
  have h0 : f y ≠ 0 := norm_ne_zero_iff.mp (by rw [hu']; exact one_ne_zero)
  have he : z ^ 12 = (f y) ^ 12 := by
    have hd0 : D ≠ 0 := by rintro rfl; exact hD (dvd_zero p)
    apply mul_left_cancel₀ (show (D : ℂ_[p]) ≠ 0 by exact_mod_cast hd0)
    rw [hz]
    simpa only [map_pow, map_mul, map_natCast, map_sub] using (congrArg f hy).symm
  let t := z / f y
  have ht : t ^ 12 = 1 := by unfold t; rw [div_pow, he, div_self (pow_ne_zero _ h0)]
  have hzt : z = t * f y := (div_mul_cancel₀ z h0).symm
  have hnorm : ‖z - t‖ = ‖y - 1‖ := by
    rw [hzt, show t * f y - t = t * (f y - 1) by ring, norm_mul, mu_unit ht, one_mul,
      ← map_one f, ← map_sub, norm_algebraMap']
  have hnear : ‖z - t‖ < ‖(12 : ℂ_[p])‖ := by
    have h12 : ‖(12 : ℂ_[p])‖ = ‖(12 : ℚ_[p])‖ := by
      simpa only [map_ofNat] using norm_algebraMap' ℂ_[p] (12 : ℚ_[p])
    rwa [hnorm, h12]
  exact ⟨t, ht, hzt, hnorm.trans hdist, hnear, fun s hs => unique_near_mu ht hs hnear⟩

end BrocardFactorial
