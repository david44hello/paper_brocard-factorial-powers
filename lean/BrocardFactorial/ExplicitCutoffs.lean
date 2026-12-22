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
public import BrocardFactorial.EMW.Defs
import BrocardFactorial.DeriveSpectralCoverBounds
import BrocardFactorial.SpectralConstants
import BrocardFactorial.LegendreTelescoping
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-!
# Target 5 — Quantitative Cutoffs for Theorem 1.3 and Proposition 5.1

Proves `target5_thm13_and_prop51_explicit_cutoffs` given `BKLNWBounds chebyshevTheta`
and `EMW.EMWPrintedInput` (deriving `SpectralCoverBounds` via `target11_derive_spectral_cover_bounds`):
- Lemma 2.1(1): prime `p ∈ (n/2, n]` with `p > 3` and `v_p(n!) = 1` for `n ≥ 100`
  (hence `¬ IsPowerful n!`);
- Lemma 4.3 / v1.04 Lemma 3.5: `T(n) < 0.7416 * n` for `n ≥ 61000000`;
- Theorem 1.3(2) Eqs. (1.6)–(1.7): explicit one-sign simple-prime lower bounds;
- Theorem 1.3(3) & Prop. 5.1: powerful `n! ± 1` forces `n < 93000000` (`< 10^8`);
  3-full `n! ± 1` forces `n < 100000`.
-/

namespace BrocardFactorial

open scoped BigOperators

/-! ### 1. Elementary Tight Logarithm Lower Bounds -/

/-- For `0 ≤ t < 1`, `2 t + (2/3) t^3 ≤ log((1 + t) / (1 - t))` (from derivative `2 t^4 / (1 - t^2) ≥ 0`). -/
private lemma log_one_add_div_one_sub_ge (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t + (2 : ℝ) / 3 * t ^ 3 ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x - (2 : ℝ) / 3 * x ^ 3
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * x ^ 4 / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hsq : 1 - x ^ 2 ≠ 0 := by
      have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [this]; exact mul_ne_zero hx2 hx1
    have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_id x).const_add 1).log hx1
      simpa [one_div] using this
    have h2 : HasDerivAt (fun u => Real.log (1 - u)) (-1 / (1 - x)) x := by
      have := ((hasDerivAt_id x).const_sub 1).log hx2
      simpa [neg_div] using this
    have h3 : HasDerivAt (fun u => 2 * u) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have h4 : HasDerivAt (fun u => (2 : ℝ) / 3 * u ^ 3) (2 * x ^ 2) x := by
      have := (hasDerivAt_pow 3 x).const_mul ((2 : ℝ) / 3)
      convert this using 1; ring
    convert ((h1.sub h2).sub h3).sub h4 using 1
    field_simp [hx1, hx2, hsq]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      exact div_nonneg (by positivity) (le_of_lt hden)
  have hg0 : g 0 = 0 := by simp [g]
  have hge : 0 ≤ g t := by rw [← hg0]; exact hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hdiv : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  rw [hdiv]
  dsimp [g] at hge
  linarith

private lemma log_100_gt : (4.57 : ℝ) < Real.log 100 := by
  have hpow : ((2 : ℝ) ^ (33 : ℕ)) < (100 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  simp only [Real.log_pow] at hlog
  norm_num at hlog
  have h2 := Real.log_two_gt_d9
  linarith

private lemma log_50000_gt : (10.81 : ℝ) < Real.log 50000 := by
  have hsplit : (50000 : ℝ) = (2 : ℝ) ^ (15 : ℕ) * ((1 + (17232 : ℝ) / 82768) / (1 - (17232 : ℝ) / 82768)) := by
    norm_num
  rw [hsplit, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
  have hrem := log_one_add_div_one_sub_ge (17232 / 82768) (by norm_num) (by norm_num)
  have h2 := Real.log_two_gt_d9
  norm_num at hrem ⊢
  linarith

private lemma log_100000_gt : (11.5 : ℝ) < Real.log 100000 := by
  have hsplit : (100000 : ℝ) = 2 * 50000 := by norm_num
  rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, log_50000_gt]

private lemma log_5000000_gt : (15 : ℝ) < Real.log 5000000 := by
  have hlt : ((2 : ℝ) ^ (22 : ℕ)) < 5000000 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith [Real.log_two_gt_d9]

private lemma log_93000000_gt : (18.34805 : ℝ) < Real.log 93000000 := by
  have hsplit : (93000000 : ℝ) =
      (2 : ℝ) ^ (26 : ℕ) * ((1 + (25891136 : ℝ) / 160108864) / (1 - (25891136 : ℝ) / 160108864)) := by
    norm_num
  rw [hsplit, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
  have hrem := log_one_add_div_one_sub_ge (25891136 / 160108864) (by norm_num) (by norm_num)
  have h2 := Real.log_two_gt_d9
  norm_num at hrem ⊢
  linarith

private lemma chebyshevTheta_nonneg (x : ℝ) : 0 ≤ chebyshevTheta x := by
  unfold chebyshevTheta
  apply Finset.sum_nonneg
  intro p hp
  exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

/-! ### 2. Lemma 2.1(1): Prime in `(n/2, n]` with Multiplicity `1` in `n!` -/

/-- Lemma 2.1(1) standalone prime existence in `(n/2, n]` from `BKLNWBounds chebyshevTheta` alone
(exposed publicly so Eisenstein irreducibility avoids any dependence on `SpectralCoverBounds`). -/
public theorem exists_simple_prime_in_half_interval
    (hBKLNW : BKLNWBounds chebyshevTheta) (n : ℕ) (hn : 100 ≤ n) :
    (∃ p : ℕ, Nat.Prime p ∧ n / 2 < p ∧ p ≤ n ∧ 3 < p ∧ (Nat.factorial n).factorization p = 1) ∧
    ¬ IsPowerful (Nat.factorial n) := by
  have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_gt : (4.57 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le log_100_gt (Real.log_le_log (by norm_num) hn_r)
  have hth_n : (n : ℝ) * (1 - 1.2323 / Real.log (n : ℝ)) < chebyshevTheta (n : ℝ) :=
    hBKLNW.2.1 (n : ℝ) (by linarith)
  have hth_half : chebyshevTheta ((n : ℝ) / 2) ≤ (1 + 1.93378e-8) * ((n : ℝ) / 2) :=
    hBKLNW.1 ((n : ℝ) / 2) (by linarith)
  have hratio : 1.2323 / Real.log (n : ℝ) < 1.2323 / 4.57 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog_gt
  have hdiff_pos : 0 < chebyshevTheta (n : ℝ) - chebyshevTheta ((n : ℝ) / 2) := by
    have h1 : (n : ℝ) * (1 - 1.2323 / 4.57) < chebyshevTheta (n : ℝ) := by
      have : (n : ℝ) * (1 - 1.2323 / 4.57) < (n : ℝ) * (1 - 1.2323 / Real.log (n : ℝ)) := by
        nlinarith
      linarith
    linarith
  -- Express `chebyshevTheta n - chebyshevTheta (n / 2)` as sum over primes in `Ioc (n / 2) n`
  have hfloor_half : Nat.floor ((n : ℝ) / 2) = n / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast Nat.div_mul_le_self n 2
    · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : n < (n / 2 + 1) * 2 := by omega
      exact_mod_cast this
  have hsub_sets : (Finset.Icc 1 (n / 2)).filter Nat.Prime ⊆ (Finset.Icc 1 n).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have hsdiff_eq : (Finset.Icc 1 n).filter Nat.Prime \ (Finset.Icc 1 (n / 2)).filter Nat.Prime =
      (Finset.Ioc (n / 2) n).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hpn⟩, hp⟩, hnot⟩
      refine ⟨⟨?_, hpn⟩, hp⟩
      by_contra hle
      exact hnot ⟨⟨hp.one_le, by omega⟩, hp⟩
    · rintro ⟨⟨hgt, hpn⟩, hp⟩
      exact ⟨⟨⟨hp.one_le, hpn⟩, hp⟩, fun h => by omega⟩
  have hdiff_eq : chebyshevTheta (n : ℝ) - chebyshevTheta ((n : ℝ) / 2) =
      ∑ p ∈ (Finset.Ioc (n / 2) n).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold chebyshevTheta
    rw [Nat.floor_natCast, hfloor_half, ← Finset.sum_sdiff hsub_sets, hsdiff_eq]
    ring
  rw [hdiff_eq] at hdiff_pos
  have hne : ((Finset.Ioc (n / 2) n).filter Nat.Prime).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hdiff_pos
    exact lt_irrefl 0 hdiff_pos
  obtain ⟨p, hp_mem⟩ := hne
  have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2
  have hp_lo : n / 2 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
  have hp_hi : p ≤ n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).2
  have hp_gt3 : 3 < p := by omega
  have hv1 : (Nat.factorial n).factorization p = 1 := by
    have : Fact (Nat.Prime p) := ⟨hp_prime⟩
    rw [Nat.factorization_def _ hp_prime,
      padicValNat_factorial (b := n + 1) (Nat.lt_succ_of_le (Nat.log_le_self p n))]
    have hsplit : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h1not : 1 ∉ Finset.Ico 2 (n + 1) := by simp
    rw [hsplit, Finset.sum_insert h1not]
    have hrest : ∑ i ∈ Finset.Ico 2 (n + 1), n / p ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      apply Nat.div_eq_of_lt
      have hp2 : p ^ 2 ≤ p ^ i := Nat.pow_le_pow_right hp_prime.pos hi2
      have hn_lt : n < p ^ 2 := by
        have h2p : n < 2 * p := by omega
        have hp2_gt : 2 < p := by omega
        nlinarith
      exact lt_of_lt_of_le hn_lt hp2
    rw [hrest, add_zero, pow_one]
    have hq1 : 1 ≤ n / p := Nat.div_pos hp_hi hp_prime.pos
    have hq2 : n / p < 2 := (Nat.div_lt_iff_lt_mul hp_prime.pos).mpr (by omega)
    omega
  refine ⟨⟨p, hp_prime, hp_lo, hp_hi, hp_gt3, hv1⟩, ?_⟩
  intro hpow
  have hp_dvd : p ∣ Nat.factorial n := (Nat.Prime.dvd_factorial hp_prime).mpr hp_hi
  have hge2 := hpow.2 p hp_prime hp_dvd
  omega

/-! ### 3. Lemma 4.3 Eq. (4.7) and Theorem 1.3(2)–(3) -/

private lemma tameLoss_lt_07416 (hBKLNW : BKLNWBounds chebyshevTheta) (n : ℕ) (hn : 61000000 ≤ n) :
    tameLoss (Nat.factorial n) < 0.7416 * (n : ℝ) := by
  have htele := target2_telescoping_legendre_and_factorial_log.1 n (by omega)
  have hth_n : chebyshevTheta (n : ℝ) ≤ (1 + 1.93378e-8) * (n : ℝ) :=
    hBKLNW.1 (n : ℝ) (Nat.cast_nonneg n)
  have hth_r : ∀ r ∈ Finset.Icc (2 : ℕ) 12,
      (0.999 : ℝ) * ((n : ℝ) / (r : ℝ)) < chebyshevTheta ((n : ℝ) / (r : ℝ)) := by
    intro r hr
    have hr1 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr2 : r ≤ 12 := (Finset.mem_Icc.mp hr).2
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hnr_gt : (5000000 : ℝ) < (n : ℝ) / (r : ℝ) := by
      rw [lt_div_iff₀ hr_pos]
      have hn_r : (61000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hr_r : (r : ℝ) ≤ 12 := by exact_mod_cast hr2
      nlinarith
    have hlow := hBKLNW.2.2 ((n : ℝ) / (r : ℝ)) hnr_gt
    have hlog_gt : (15 : ℝ) < Real.log ((n : ℝ) / (r : ℝ)) :=
      lt_trans log_5000000_gt (Real.log_lt_log (by norm_num) hnr_gt)
    have hfrac : 0.010236 / Real.log ((n : ℝ) / (r : ℝ)) < 0.010236 / 15 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog_gt
    have hnr_pos : (0 : ℝ) < (n : ℝ) / (r : ℝ) := by linarith
    have hstep : (0.999 : ℝ) * ((n : ℝ) / (r : ℝ)) <
        ((n : ℝ) / (r : ℝ)) * (1 - 0.010236 / Real.log ((n : ℝ) / (r : ℝ))) := by
      nlinarith
    exact lt_trans hstep hlow
  have hsum_gt : (0.999 : ℝ) * (n : ℝ) * (∑ r ∈ Finset.Icc (2 : ℕ) 12, ((r : ℝ)⁻¹)) <
      ∑ r ∈ Finset.Icc (2 : ℕ) 12, chebyshevTheta ((n : ℝ) / (r : ℝ)) := by
    have heq : (0.999 : ℝ) * (n : ℝ) * (∑ r ∈ Finset.Icc (2 : ℕ) 12, ((r : ℝ)⁻¹)) =
        ∑ r ∈ Finset.Icc (2 : ℕ) 12, (0.999 : ℝ) * ((n : ℝ) / (r : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      ring
    rw [heq]
    exact Finset.sum_lt_sum_of_nonempty ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩⟩ hth_r
  have hharm := target2_telescoping_legendre_and_factorial_log.2.2.1
  rw [hharm.1] at hsum_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  linarith

private lemma log_fact_plus_sigma_ge (n : ℕ) (hn : 100 ≤ n) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    Real.log (Nat.factorial n : ℝ) - 1 / 1000 <
      Real.log (Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ) := by
  have hfact_ge : 2000 ≤ Nat.factorial n := by
    have h7 : Nat.factorial 7 ≤ Nat.factorial n := Nat.factorial_le (by omega)
    have h7v : Nat.factorial 7 = 5040 := by decide
    omega
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  rcases hσ with rfl | rfl
  · have hcast : (Int.toNat ((Nat.factorial n : ℤ) + 1) : ℝ) = (Nat.factorial n : ℝ) + 1 := by
      have : Int.toNat ((Nat.factorial n : ℤ) + 1) = Nat.factorial n + 1 := by omega
      rw [this]; push_cast; rfl
    rw [hcast]
    have hlt : Real.log (Nat.factorial n : ℝ) < Real.log ((Nat.factorial n : ℝ) + 1) :=
      Real.log_lt_log hfact_pos (by linarith)
    linarith
  · have hcast : (Int.toNat ((Nat.factorial n : ℤ) + -1) : ℝ) = (Nat.factorial n : ℝ) - 1 := by
      have : Int.toNat ((Nat.factorial n : ℤ) + -1) = Nat.factorial n - 1 := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    have hN_pos : (0 : ℝ) < (Nat.factorial n : ℝ) - 1 := by
      have : (2000 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast hfact_ge
      linarith
    have hdiv : Real.log ((Nat.factorial n : ℝ) - 1) - Real.log (Nat.factorial n : ℝ) =
        -Real.log ((Nat.factorial n : ℝ) / ((Nat.factorial n : ℝ) - 1)) := by
      rw [← Real.log_div (ne_of_gt hN_pos) (ne_of_gt hfact_pos), ← Real.log_inv, inv_div]
    have hstep : Real.log ((Nat.factorial n : ℝ) / ((Nat.factorial n : ℝ) - 1)) ≤
        1 / ((Nat.factorial n : ℝ) - 1) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hfact_pos hN_pos)
      have h2 : (Nat.factorial n : ℝ) / ((Nat.factorial n : ℝ) - 1) - 1 =
          1 / ((Nat.factorial n : ℝ) - 1) := by
        field_simp [ne_of_gt hN_pos]; ring
      linarith
    have hsmall : 1 / ((Nat.factorial n : ℝ) - 1) < 1 / 1000 := by
      have h2000 : (2000 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast hfact_ge
      exact div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith)
    linarith

private lemma thm13_logP_ge_100
    (hSpec : SpectralCoverBounds (fun M => Real.log (simplePrimeProd M : ℝ)) tameLoss)
    (n : ℕ) (hn : 100 ≤ n) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    (49 : ℝ) / 240 * Real.log (Nat.factorial n : ℝ) -
        (191 : ℝ) / 40 * (tameLoss (Nat.factorial n) + 4) - 1 / 1000 ≤
      Real.log (simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + σ)) : ℝ) := by
  have hQ := target1_spectral_constants_and_simple_primes.2.1
  have hQ_pos : 0 < QStar := by linarith [hQ.2.1]
  have hs := hSpec.1 n hn σ hσ
  have hlogN := log_fact_plus_sigma_ge n hn σ hσ
  set H := Real.log (Nat.factorial n : ℝ)
  set T := tameLoss (Nat.factorial n)
  set L := Real.log (simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + σ)) : ℝ)
  have hH_nn : 0 ≤ H := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
  have hT_nn : 0 ≤ T := by
    unfold T tameLoss
    apply Finset.sum_nonneg
    intro p hp
    exact mul_nonneg (le_max_left _ _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
  -- Divide `hs` by `QStar > 0`
  have hdiv : Real.log (Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ) - L ≤
      H / (6 * QStar) + (T + 4) / QStar := by
    have h1 := (le_div_iff₀' hQ_pos).mpr hs
    have h2 : (H / 6 + T + 4) / QStar = H / (6 * QStar) + (T + 4) / QStar := by
      field_simp [ne_of_gt hQ_pos]
      ring
    linarith
  have hL_ge : (1 - 1 / (6 * QStar)) * H - (1 / QStar) * (T + 4) - 1 / 1000 ≤ L := by
    have h3 : H / (6 * QStar) = (1 / (6 * QStar)) * H := by ring
    have h4 : (T + 4) / QStar = (1 / QStar) * (T + 4) := by ring
    linarith
  have hstep1 : (49 : ℝ) / 240 * H ≤ (1 - 1 / (6 * QStar)) * H :=
    mul_le_mul_of_nonneg_right (le_of_lt hQ.2.2.2.2.1) hH_nn
  have hstep2 : (1 / QStar) * (T + 4) ≤ (191 : ℝ) / 40 * (T + 4) :=
    mul_le_mul_of_nonneg_right (le_of_lt hQ.2.2.2.2.2) (by linarith)
  linarith

private lemma thm13_logP_pos_93M
    (hBKLNW : BKLNWBounds chebyshevTheta)
    (hSpec : SpectralCoverBounds (fun M => Real.log (simplePrimeProd M : ℝ)) tameLoss)
    (n : ℕ) (hn : 93000000 ≤ n) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    0 < (49 : ℝ) / 240 * (n : ℝ) * (Real.log (n : ℝ) - 1) - 3.54114 * (n : ℝ) - 19.101 ∧
    (49 : ℝ) / 240 * (n : ℝ) * (Real.log (n : ℝ) - 1) - 3.54114 * (n : ℝ) - 19.101 <
      Real.log (simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + σ)) : ℝ) := by
  have hn_r : (93000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_gt : (18.34805 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le log_93000000_gt (Real.log_le_log (by norm_num) hn_r)
  have hpos : 0 < (49 : ℝ) / 240 * (n : ℝ) * (Real.log (n : ℝ) - 1) - 3.54114 * (n : ℝ) - 19.101 := by
    have h1 : (17.34805 : ℝ) < Real.log (n : ℝ) - 1 := by linarith
    nlinarith
  have h100 := thm13_logP_ge_100 hSpec n (by omega) σ hσ
  have hT := tameLoss_lt_07416 hBKLNW n (by omega)
  have hH := target2_telescoping_legendre_and_factorial_log.2.1 n (by omega)
  refine ⟨hpos, ?_⟩
  nlinarith

private lemma powerful_cutoff_93M
    (hBKLNW : BKLNWBounds chebyshevTheta)
    (hSpec : SpectralCoverBounds (fun M => Real.log (simplePrimeProd M : ℝ)) tameLoss)
    (n : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hpow : IsPowerful (Int.toNat ((Nat.factorial n : ℤ) + σ))) :
    n < 93000000 := by
  by_contra hge
  push Not at hge
  have hpos := thm13_logP_pos_93M hBKLNW hSpec n hge σ hσ
  have hP1 : simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + σ)) = 1 :=
    ((target1_spectral_constants_and_simple_primes.1 _).1.mp hpow).2
  rw [hP1, Nat.cast_one, Real.log_one] at hpos
  linarith

/-! ### 4. Proposition 5.1: Cutoff for 3-Full `n! ± 1` (`n < 100000`) -/

private lemma threeFull_cutoff_100k
    (hBKLNW : BKLNWBounds chebyshevTheta)
    (hSpec : SpectralCoverBounds (fun M => Real.log (simplePrimeProd M : ℝ)) tameLoss)
    (n : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h3 : IsThreeFull (Int.toNat ((Nat.factorial n : ℤ) + σ))) :
    n < 100000 := by
  by_contra hge
  push Not at hge
  have hn_r : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
  have htele := target2_telescoping_legendre_and_factorial_log.1 n (by omega)
  have hth_n : chebyshevTheta (n : ℝ) ≤ (1 + 1.93378e-8) * (n : ℝ) :=
    hBKLNW.1 (n : ℝ) (Nat.cast_nonneg n)
  have hth_half_gt : (0.8 : ℝ) * ((n : ℝ) / 2) < chebyshevTheta ((n : ℝ) / 2) := by
    have hlow := hBKLNW.2.1 ((n : ℝ) / 2) (by linarith)
    have hlog : (10.81 : ℝ) < Real.log ((n : ℝ) / 2) :=
      lt_of_lt_of_le log_50000_gt (Real.log_le_log (by norm_num) (by linarith))
    have hfrac : 1.2323 / Real.log ((n : ℝ) / 2) < 1.2323 / 10.81 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog
    nlinarith
  have hsum_ge_2 : chebyshevTheta ((n : ℝ) / 2) ≤
      ∑ r ∈ Finset.Icc (2 : ℕ) 12, chebyshevTheta ((n : ℝ) / (r : ℝ)) := by
    have hmem : (2 : ℕ) ∈ Finset.Icc (2 : ℕ) 12 := by decide
    have h := Finset.single_le_sum (f := fun r : ℕ => chebyshevTheta ((n : ℝ) / (r : ℝ)))
      (fun r _ => chebyshevTheta_nonneg _) hmem
    simpa only [Nat.cast_ofNat] using h
  have hT_lt : tameLoss (Nat.factorial n) < 0.884 * (n : ℝ) := by linarith
  have hs := hSpec.2.1 n (by omega) σ hσ h3
  have hQ3 := target1_spectral_constants_and_simple_primes.2.2.1
  have hlogN := log_fact_plus_sigma_ge n (by omega) σ hσ
  have hQ3_pos : 0 < QThree := by linarith [hQ3.2.1]
  have hH_gt : (n : ℝ) * (Real.log (n : ℝ) - 1) < Real.log (Nat.factorial n : ℝ) :=
    target2_telescoping_legendre_and_factorial_log.2.1 n (by omega)
  have hlogn_gt : (11.5 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le log_100000_gt (Real.log_le_log (by norm_num) hn_r)
  have hH_gt105 : (10.5 : ℝ) * (n : ℝ) < Real.log (Nat.factorial n : ℝ) := by nlinarith
  have hQ3_H : (43 : ℝ) / 500 * Real.log (Nat.factorial n : ℝ) < tameLoss (Nat.factorial n) + 5 := by
    have h1 : QThree * (Real.log (Nat.factorial n : ℝ) - 1) <
        QThree * Real.log (Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ) := by
      have : Real.log (Nat.factorial n : ℝ) - 1 <
          Real.log (Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ) := by linarith
      exact mul_lt_mul_of_pos_left this hQ3_pos
    nlinarith [hQ3.2.1, hQ3.2.2]
  linarith

/-! ### 5. Assembly of Target 5 -/

/-- **Target 5 (Lemma 2.1(1), Lemma 4.3 Eq. (4.7), Theorem 1.3(2)–(3), Prop. 5.1 — Reduction).** -/
public theorem target5_thm13_and_prop51_explicit_cutoffs
    (hBKLNW : BKLNWBounds chebyshevTheta)
    (hEMW : EMW.EMWPrintedInput) :
    (∀ n : ℕ, 100 ≤ n →
      (∃ p : ℕ, Nat.Prime p ∧ n / 2 < p ∧ p ≤ n ∧ 3 < p ∧ (Nat.factorial n).factorization p = 1) ∧
      ¬ IsPowerful (Nat.factorial n)) ∧
    (∀ n : ℕ, 61000000 ≤ n → tameLoss (Nat.factorial n) < 0.7416 * (n : ℝ)) ∧
    (∀ n : ℕ, 100 ≤ n → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      (49 : ℝ) / 240 * Real.log (Nat.factorial n : ℝ) -
          (191 : ℝ) / 40 * (tameLoss (Nat.factorial n) + 4) - 1 / 1000 ≤
        Real.log (simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + σ)) : ℝ)) ∧
    (∀ n : ℕ, 93000000 ≤ n → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      0 < (49 : ℝ) / 240 * (n : ℝ) * (Real.log (n : ℝ) - 1) - 3.54114 * (n : ℝ) - 19.101 ∧
      (49 : ℝ) / 240 * (n : ℝ) * (Real.log (n : ℝ) - 1) - 3.54114 * (n : ℝ) - 19.101 <
        Real.log (simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + σ)) : ℝ)) ∧
    (∀ n : ℕ, ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      IsPowerful (Int.toNat ((Nat.factorial n : ℤ) + σ)) → n < 93000000) ∧
    (∀ n : ℕ, ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      IsThreeFull (Int.toNat ((Nat.factorial n : ℤ) + σ)) → n < 100000) := by
  have hSpec := target11_derive_spectral_cover_bounds hEMW
  exact ⟨exists_simple_prime_in_half_interval hBKLNW,
   tameLoss_lt_07416 hBKLNW,
   thm13_logP_ge_100 hSpec,
   thm13_logP_pos_93M hBKLNW hSpec,
   powerful_cutoff_93M hBKLNW hSpec,
   threeFull_cutoff_100k hBKLNW hSpec⟩

end BrocardFactorial
