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
public import BrocardFactorial.PoleWeights
import Mathlib.Tactic

/-!
# Verification of the finite-place data for the twelfth-power cover

All estimates are simultaneous for every p-adic image solving the rational
equation. The active directions are intrinsic, and the inactive coordinate
uses either orientation of a normalized split row. The first-order bounds
are uniform in the choices of the compatible bracket and the EMW lift.
-/

public section
noncomputable section
namespace BrocardFactorial

open Real Finset

variable {D U N p : ℕ} [hp : Fact p.Prime]

private lemma ground_norm {a : ℕ} (ha : a ≠ 0) :
    ‖(a : ℂ_[p])‖ = (p : ℝ) ^ (-(a.factorization p : ℝ)) := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast ha),
    Padic.valuation_natCast, Nat.factorization_def _ hp.out, ← Real.rpow_intCast]
  simp

/-- Rationality of the power and normalized valuation of every p-adic image. -/
theorem cover_local_norm (hU : 0 < U) (hDU : U < D) (he : N = D + U ∨ N + U = D)
    {z : ℂ_[p]} (hz : (D : ℂ_[p]) * z ^ 12 = D - (N : ℂ_[p])) :
    (∃ a : ℚ_[p], z ^ 12 = algebraMap ℚ_[p] ℂ_[p] a) ∧
    ‖z‖ = (p : ℝ) ^ (((D.factorization p : ℝ) - U.factorization p) / 12) := by
  have hd : D ≠ 0 := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hm : ‖(D : ℂ_[p]) - N‖ = ‖(U : ℂ_[p])‖ := by
    rcases he with h | h
    · rw [h, Nat.cast_add, sub_add_cancel_left, norm_neg]
    · rw [← h, Nat.cast_add, add_sub_cancel_left]
  constructor
  · refine ⟨((D : ℚ_[p]) - N) / D, ?_⟩
    rw [map_div₀, map_sub, map_natCast, map_natCast, eq_div_iff (by exact_mod_cast hd)]
    rwa [mul_comm]
  · have h := congrArg norm hz
    rw [norm_mul, norm_pow, hm, ground_norm hd, ground_norm hU.ne'] at h
    apply (pow_left_inj₀ (norm_nonneg z) (by positivity) (by decide : 12 ≠ 0)).mp
    apply mul_left_cancel₀ (Real.rpow_pos_of_pos hp0 (-(D.factorization p : ℝ))).ne'
    rw [h, ← Real.rpow_mul_natCast hp0.le, ← Real.rpow_add hp0]
    congr 1
    push_cast
    ring

private lemma height_at_prime (hcop : D.Coprime U) {z : ℂ_[p]}
    (hz : ‖z‖ = (p : ℝ) ^ (((D.factorization p : ℝ) - U.factorization p) / 12)) :
    log (max ‖z‖ 1) = (D.factorization p : ℝ) / 12 * log p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_cases h : p ∣ D
  · have hn : ¬p ∣ U := by
      intro hu
      exact hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hu)
    rw [hz, Nat.factorization_eq_zero_of_not_dvd hn, Nat.cast_zero, sub_zero,
      max_eq_left (Real.one_le_rpow hp1.le (by positivity)), log_rpow (by linarith)]
  · rw [hz, Nat.factorization_eq_zero_of_not_dvd h, Nat.cast_zero,
      max_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by
        linarith [Nat.cast_nonneg (α := ℝ) (U.factorization p)]))]
    simp

private lemma active_test (hcop : D.Coprime U) (he : N = D + U ∨ N + U = D)
    (hN : N ≠ 0) {q : ℝ} (hq : q = 1 / 2 ∨ (q = 2 / 3 ∧ IsThreeFull N ∧ ¬2 ∣ N ∧ ¬3 ∣ N))
    {z : ℂ_[p]} (hz : (D : ℂ_[p]) * z ^ 12 = D - (N : ℂ_[p]))
    (hc : 0 < (contactOrder N p : ℝ)) : ActiveTest z (contactOrder N p) q := by
  have hcn : 0 < contactOrder N p := by exact_mod_cast hc
  obtain ⟨hm,hcEq,hc2⟩ := contact_admissible hp.out hcn
  have hd : p ∣ N := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at hm
    omega
  have hD : ¬p ∣ D := fun h => no_common_prime hcop he hp.out h hd
  have hgc : g0Val p ≤ 1 := by unfold g0Val; split <;> norm_num
  constructor
  · rcases hq with rfl | ⟨rfl, hfull, h2, h3⟩
    · have : (2 : ℝ) ≤ contactOrder N p := by exact_mod_cast hc2
      linarith
    · have h3' := hfull.2 p hp.out hd
      have hw : ¬ (p = 2 ∨ p = 3) := by rintro (rfl | rfl) <;> contradiction
      have hC : contactOrder N p = N.factorization p := by
        simp [contactOrder, hw, show 2 ≤ N.factorization p by omega]
      have : (3 : ℝ) ≤ contactOrder N p := by rw [hC]; exact_mod_cast h3'
      linarith
  obtain ⟨y, _, hall⟩ := active_contact hD hN hm
  obtain ⟨t, ht, hzt, hnorm, hlt, huniq⟩ := hall z hz
  rw [← Real.rpow_intCast, show (((12 : ℕ).factorization p : ℤ) - N.factorization p : ℤ) =
    -(contactOrder N p : ℤ) by omega, Int.cast_neg, Int.cast_natCast] at hnorm
  refine ⟨t, ht, hnorm, fun s hs heq => huniq s hs (heq.trans hnorm.symm ▸ hlt), ?_⟩
  intro K hK a b c d hchart hflag
  obtain ⟨ha,hb,hc',hd',ha1,hb1,hc1,hd1,hdet⟩ := hchart
  have tunit : ‖t‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg t) zero_le_one (by decide : 12 ≠ 0)).mp
    rw [← norm_pow, ht, norm_one, one_pow]
  have hnear : ‖z - t‖ < 1 :=
    hlt.trans_le (by simpa using IsUltrametricDist.norm_natCast_le_one ℂ_[p] 12)
  obtain ⟨hunit,hratio⟩ := flag_contact ha1 hb1 hc1 hd1 hdet tunit hflag hnear
  have hzK : z ∈ K := hzt.symm ▸ K.mul_mem (hK.2 t ht) (hK.1 y)
  exact ⟨hunit, K.div_mem (K.add_mem (K.mul_mem hc' hzK) hd')
    (K.add_mem (K.mul_mem ha hzK) hb), hratio.trans hnorm⟩

private lemma jet_test {u : ℂ_[p]} (hrat : ∃ a : ℚ_[p], u ^ 12 = algebraMap ℚ_[p] ℂ_[p] a)
    (hv : ‖u‖ = (p : ℝ) ^ (-(poleIndex D U p : ℝ) / 12))
    (hc : contactOrder N p = 0) : BracketBound u (lossOrder D U N p) := by
  intro A B _ _ J v b Z he hu hZ canon
  obtain ⟨a,ha⟩ := hrat
  obtain ⟨a', hv12, hg⟩ := canon 12 a ha
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hh : ‖u‖ ^ 12 = (p : ℝ) ^ (-(poleIndex D U p : ℝ)) := by
    rw [hv, ← Real.rpow_mul_natCast hp0.le]
    congr 1
    push_cast
    ring
  have h1 : J.G a' ≤ (p : ℝ) ^ (-(poleIndex D U p : ℝ)) := by
    rw [hg, ← hh, ← norm_pow, ha, norm_algebraMap']
  have hpow (n : ℕ) : J.G (Z ^ (n+1)) = J.G Z ^ (n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ Z, J.gauss_mul, ih, ← pow_succ]
  have h2 : J.G (Z ^ 12) ≤ (p : ℝ) ^ (-(poleIndex D U p : ℝ)) := by
    rw [← hh, hpow 11, hZ]
  have hd := J.pole_coefficient (r := poleIndex D U p) hu hv12 h1 h2 ((congrArg norm he).trans hv)
  unfold lossOrder
  split
  · exact hd.1
  · rename_i hn
    have hw : 3 < p := by have := hp.out.two_le; omega
    have hdu : ¬ p ∣ D * U := fun h => hn ⟨hc, Or.inr (Or.inr h)⟩
    obtain ⟨hd',hu'⟩ := not_or.mp (mt hp.out.dvd_mul.mpr hdu)
    have hi : poleIndex D U p = 0 := by
      simp [poleIndex, Nat.factorization_eq_zero_of_not_dvd hd',
        Nat.factorization_eq_zero_of_not_dvd hu']
    rw [Real.rpow_zero]
    exact hd.2 hw hi

private lemma normalized_pair {z : ℂ_[p]}
    (hrat : ∃ a : ℚ_[p], z ^ 12 = algebraMap ℚ_[p] ℂ_[p] a)
    (hv : ‖z‖ = (p : ℝ) ^ (((D.factorization p : ℝ) - U.factorization p) / 12)) :
    ∃ u : ℂ_[p], (u = z ∨ u = z⁻¹) ∧
      (∃ a : ℚ_[p], u ^ 12 = algebraMap ℚ_[p] ℂ_[p] a) ∧
      ‖u‖ = (p : ℝ) ^ (-(poleIndex D U p : ℝ) / 12) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rcases le_total (D.factorization p) (U.factorization p) with h | h
  · have hi : (poleIndex D U p : ℤ) = (U.factorization p : ℤ) - D.factorization p := by
      unfold poleIndex
      omega
    have he : (poleIndex D U p : ℝ) = (U.factorization p : ℝ) - D.factorization p := by
      exact_mod_cast hi
    refine ⟨z, .inl rfl, hrat, ?_⟩
    rw [he, neg_sub, hv]
  · have hi : (poleIndex D U p : ℤ) = (D.factorization p : ℤ) - U.factorization p := by
      unfold poleIndex
      omega
    have he : (poleIndex D U p : ℝ) = (D.factorization p : ℝ) - U.factorization p := by
      exact_mod_cast hi
    obtain ⟨a,ha⟩ := hrat
    refine ⟨z⁻¹, .inr rfl, ⟨a⁻¹, by rw [inv_pow, ha, map_inv₀]⟩, ?_⟩
    rw [he, norm_inv, hv, ← Real.rpow_neg hp0.le, neg_div]

private lemma inactive_test {z : ℂ_[p]}
    (hrat : ∃ a : ℚ_[p], z ^ 12 = algebraMap ℚ_[p] ℂ_[p] a)
    (hv : ‖z‖ = (p : ℝ) ^ (((D.factorization p : ℝ) - U.factorization p) / 12))
    (hc : contactOrder N p = 0) : InactiveTest z (lossOrder D U N p) := by
  obtain ⟨u,hu,hpow,hn⟩ := normalized_pair hrat hv
  have hle : ‖u‖ ≤ 1 := by
    rw [hn]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.out.one_le)
      (div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num))
  have hjet := jet_test hpow hn hc
  have hxy : ∃ x y : ℂ_[p], ((x = z ∧ y = 1) ∨ (x = 1 ∧ y = z⁻¹)) ∧
      ((x = u ∧ y = 1) ∨ (x = 1 ∧ y = u)) := by
    rcases hu with h | h
    · exact ⟨u, 1, .inl ⟨h,rfl⟩, .inl ⟨rfl,rfl⟩⟩
    · exact ⟨1, u, .inr ⟨rfl,h⟩, .inr ⟨rfl,rfl⟩⟩
  obtain ⟨x,y,hxy,hu'⟩ := hxy
  have hm : max ‖x‖ ‖y‖ = 1 := by
    rcases hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [norm_one, max_eq_right hle]
    · rw [norm_one, max_eq_left hle]
  refine ⟨x, y, hxy, hm, ?_⟩
  intro K _ a b c d hchart
  obtain ⟨ha,hb,hc',hd,ha1,hb1,hc1,hd1,hdet⟩ := hchart
  have hmax := split_sup_unit ha1 hb1 hc1 hd1 hdet hm
  refine ⟨hmax, ?_⟩
  intro P hP
  obtain ⟨hground,hbr,hadd,hmul,hinv⟩ := hP
  have huP := hbr u hle ⟨12, by decide, hpow⟩ hjet
  have h1 := hground 1 K.one_mem (norm_one.le)
  have hpair : P x ∧ P y := by
    rcases hu' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨huP,h1⟩
    · exact ⟨h1,huP⟩
  have hr := hadd _ _ (hmul _ _ (hground _ ha ha1) hpair.1) (hmul _ _ (hground _ hb hb1) hpair.2)
  have hs := hadd _ _ (hmul _ _ (hground _ hc' hc1) hpair.1) (hmul _ _ (hground _ hd hd1) hpair.2)
  constructor
  · intro h
    rw [norm_div, h, div_one, div_eq_mul_inv]
    exact ⟨(le_max_right _ _).trans hmax.le, hmul _ _ hs (hinv _ hr h)⟩
  · intro h
    rw [norm_div, h, div_one, div_eq_mul_inv]
    exact ⟨(le_max_left _ _).trans hmax.le, hmul _ _ hr (hinv _ hs h)⟩

/-- Full local verification at all primes, including primes outside the finite
support. The set of p-adic parameters includes every root of the equation. -/
theorem cover_local_data (hU : 0 < U) (hDU : U < D)
    (hcop : D.Coprime U) (he : N = D + U ∨ N + U = D)
    {q : ℝ} (hq : q = 1 / 2 ∨ (q = 2 / 3 ∧ IsThreeFull N ∧ ¬2 ∣ N ∧ ¬3 ∣ N)) :
    EMWLocalData (fun p _ => {z | (D : ℂ_[p]) * z ^ 12 = D - (N : ℂ_[p])})
      q (contactSum N) (coverLoss D U N) (Real.log D / 12) := by
  have hD : D ≠ 0 := by omega
  have hN : N ≠ 0 := by omega
  have hT := mul_ne_zero hD hU.ne'
  let S := coverSupport D U N
  have hTsub : (D * U).primeFactors ⊆ S :=
    fun p hp => by simp [S,coverSupport,hp]
  have hDsub : D.primeFactors ⊆ S :=
    (Nat.primeFactors_mono (dvd_mul_right D U) hT).trans hTsub
  have hNsub : N.primeFactors ⊆ S := fun p hp => by simp [S,coverSupport,hp]
  refine ⟨S, fun p => (contactOrder N p : ℝ), lossOrder D U N,
    fun p => (D.factorization p : ℝ) / 12, fun _ h => support_prime h, ?_, ?_, rfl, ?_⟩
  · intro p hp
    refine ⟨Nat.cast_nonneg _, ?_, by positivity, ?_, ?_, ?_⟩
    · unfold lossOrder
      split
      · exact le_max_left _ _
      · exact le_rfl
    · intro h
      have hn : ¬ p ∣ N := fun hp' => h (hNsub (Nat.mem_primeFactors.mpr ⟨hp.out, hp', hN⟩))
      have ht : ¬ p ∣ D*U := fun hp' => h (hTsub (Nat.mem_primeFactors.mpr ⟨hp.out, hp', hT⟩))
      have hd : ¬ p ∣ D := fun hd' => ht (dvd_mul_of_dvd_left hd' _)
      have hp2 : p ≠ 2 := by rintro rfl; exact h (by simp [S,coverSupport])
      have hp3 : p ≠ 3 := by rintro rfl; exact h (by simp [S,coverSupport])
      simp [contact_zero_of_not_dvd hn, lossOrder, hp2, hp3, ht, Nat.factorization_eq_zero_of_not_dvd hd]
    · intro hc
      have hne : contactOrder N p ≠ 0 := fun h => hc.ne' (by simp [h])
      simp [lossOrder, hne]
    · intro z hz
      change (D : ℂ_[p]) * z ^ 12 = D - (N : ℂ_[p]) at hz
      obtain ⟨hr,hv⟩ := cover_local_norm hU hDU he hz
      refine ⟨height_at_prime hcop hv, active_test hcop he hN hq hz, ?_⟩
      intro hc
      exact inactive_test hr hv (Nat.cast_eq_zero.mp hc)
  · apply sum_subset hNsub
    intro p hp hn
    have hd : ¬ p ∣ N := fun h => hn (Nat.mem_primeFactors.mpr ⟨support_prime hp, h, hN⟩)
    simp [contact_zero_of_not_dvd hd]
  · rw [log_factorization hD, Finset.sum_div]
    simp only [div_mul_eq_mul_div]
    apply sum_subset hDsub
    intro p _ hn
    have hf : D.factorization p = 0 := by
      by_contra hf
      exact hn (Finsupp.mem_support_iff.mpr hf)
    simp [hf]

end BrocardFactorial
end
