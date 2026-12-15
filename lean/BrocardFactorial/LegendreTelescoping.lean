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
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Target 2 — Telescoping Legendre Bound, Factorial Log, and Wild Valuations

Proves `target2_telescoping_legendre_and_factorial_log` unconditionally from Mathlib:
- Theorem 1.3(1) / Lemma 4.3 Eq. (4.6): `T(n) ≤ (11/12) θ(n) - (1/12) ∑_{r=2}^{12} θ(n/r)`;
- Equation (4.8): `n (log n - 1) < log(n!)` for all `n ≥ 2`;
- Section 4.2: exact harmonic sum `∑_{r=2}^{12} 1/r = 58301 / 27720 > 2.1032106`;
- Lemma 3.1 & Section 5: `v₂(n!) ≥ 30` and `v₃(n!) ≥ 18` for `n ≥ 100`, `n ≤ 2 * v₂(n!)` for `n ≥ 8`;
- Corollary 6.2: `T_{a^n} = 0` for `a ≥ 2, n ≥ 12`.
-/

namespace BrocardFactorial

open scoped BigOperators

/-! ### 1. Legendre Lower Bounds on `(n!).factorization p` -/

private lemma factorial_factorization_ge_div (n p : ℕ) (hp : Nat.Prime p) :
    n / p ≤ (Nat.factorial n).factorization p := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [Nat.factorization_def _ hp,
    padicValNat_factorial (b := n + 1) (Nat.lt_succ_of_le (Nat.log_le_self p n))]
  by_cases h1 : 1 < n + 1
  · have hmem : 1 ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨le_rfl, h1⟩
    calc n / p = n / p ^ 1 := by simp
      _ ≤ ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i :=
        Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
  · have hn0 : n = 0 := by omega
    subst hn0; simp

private lemma factorial_factorization_ge_two_terms (n p : ℕ) (hp : Nat.Prime p) (hn : 2 ≤ n) :
    n / p + n / p ^ 2 ≤ (Nat.factorial n).factorization p := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [Nat.factorization_def _ hp,
    padicValNat_factorial (b := n + 1) (Nat.lt_succ_of_le (Nat.log_le_self p n))]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 (n + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Ico]
    rcases hi with rfl | rfl <;> omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => n / p ^ i) hsub
    (fun _ _ _ => Nat.zero_le _)
  simpa [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)] using hsum

private lemma wild_valuations_ge_100 (n : ℕ) (hn : 100 ≤ n) :
    30 ≤ (Nat.factorial n).factorization 2 ∧ 18 ≤ (Nat.factorial n).factorization 3 := by
  have h2 := factorial_factorization_ge_two_terms n 2 Nat.prime_two (by omega)
  have h3 := factorial_factorization_ge_two_terms n 3 Nat.prime_three (by omega)
  have h2sq : (2 : ℕ) ^ 2 = 4 := rfl
  have h3sq : (3 : ℕ) ^ 2 = 9 := rfl
  rw [h2sq] at h2
  rw [h3sq] at h3
  constructor <;> omega

private lemma two_adic_valuation_ge_half (n : ℕ) (hn : 8 ≤ n) :
    n ≤ 2 * (Nat.factorial n).factorization 2 := by
  have h2 := factorial_factorization_ge_two_terms n 2 Nat.prime_two (by omega)
  have h2sq : (2 : ℕ) ^ 2 = 4 := rfl
  rw [h2sq] at h2
  omega

/-! ### 2. Exact Telescoping Legendre Bound (Theorem 1.3(1) / Lemma 4.3 Eq. 4.6) -/

private lemma telescoping_legendre_bound (n : ℕ) (hn : 1 ≤ n) :
    tameLoss (Nat.factorial n) ≤
      (11 : ℝ) / 12 * chebyshevTheta (n : ℝ) -
      (1 : ℝ) / 12 * ∑ r ∈ Finset.Icc (2 : ℕ) 12, chebyshevTheta ((n : ℝ) / (r : ℝ)) := by
  set P := (Finset.Icc 1 n).filter Nat.Prime
  -- First note `(Nat.factorial n).primeFactors = P`
  have hpf_eq : (Nat.factorial n).primeFactors = P := by
    ext p
    simp only [Nat.mem_primeFactors, P, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.one_le, (Nat.Prime.dvd_factorial hp).mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hpn⟩, hp⟩
      exact ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hpn, Nat.factorial_ne_zero n⟩
  -- Rewrite `chebyshevTheta ((n : ℝ) / (r : ℝ))` as a sum over `P` with indicator `r * p ≤ n`
  have htheta_n : chebyshevTheta (n : ℝ) = ∑ p ∈ P, Real.log (p : ℝ) := by
    unfold chebyshevTheta
    rw [Nat.floor_natCast]
  have hfloor_div : ∀ r : ℕ, 0 < r → Nat.floor ((n : ℝ) / (r : ℝ)) = n / r := by
    intro r hr
    rw [Nat.floor_eq_iff (by positivity)]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    constructor
    · rw [le_div_iff₀ hr_pos]
      exact_mod_cast Nat.div_mul_le_self n r
    · rw [div_lt_iff₀ hr_pos]
      have hlt : n < (n / r + 1) * r := by
        have := Nat.div_add_mod n r
        have := Nat.mod_lt n hr
        nlinarith
      exact_mod_cast hlt
  have htheta_div : ∀ r ∈ Finset.Icc (2 : ℕ) 12,
      chebyshevTheta ((n : ℝ) / (r : ℝ)) =
        ∑ p ∈ P, (if r * p ≤ n then Real.log (p : ℝ) else 0) := by
    intro r hr
    have hr_pos : 0 < r := by have := (Finset.mem_Icc.mp hr).1; omega
    unfold chebyshevTheta
    rw [hfloor_div r hr_pos, ← Finset.sum_filter]
    congr 1
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, hpr⟩, hp⟩
      have hmul : r * p ≤ n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hr_pos).mp hpr
      have hpn : p ≤ n := le_trans (Nat.le_mul_of_pos_left p hr_pos) hmul
      exact ⟨⟨⟨hp1, hpn⟩, hp⟩, hmul⟩
    · rintro ⟨⟨⟨hp1, _⟩, hp⟩, hmul⟩
      refine ⟨⟨hp1, ?_⟩, hp⟩
      rw [Nat.le_div_iff_mul_le hr_pos, mul_comm]
      exact hmul
  -- Rewrite the RHS as a single sum over `p ∈ P`
  have hrhs_eq : (11 : ℝ) / 12 * chebyshevTheta (n : ℝ) -
      (1 : ℝ) / 12 * ∑ r ∈ Finset.Icc (2 : ℕ) 12, chebyshevTheta ((n : ℝ) / (r : ℝ)) =
      ∑ p ∈ P, ((11 : ℝ) / 12 -
        (1 : ℝ) / 12 * (((Finset.Icc (2 : ℕ) 12).filter (fun r => r * p ≤ n)).card : ℝ)) *
          Real.log (p : ℝ) := by
    rw [htheta_n, Finset.sum_congr rfl htheta_div, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hrhs_eq]
  unfold tameLoss
  rw [hpf_eq]
  apply Finset.sum_le_sum
  intro p hp
  have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hpn : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
  apply mul_le_mul_of_nonneg_right _ hlog_nn
  set m : ℕ := min 12 (n / p)
  have hm1 : 1 ≤ m := le_min (by norm_num) (Nat.div_pos hpn hp_prime.pos)
  have hm12 : m ≤ 12 := min_le_left _ _
  have hcard_eq : ((Finset.Icc (2 : ℕ) 12).filter (fun r => r * p ≤ n)).card = m - 1 := by
    have hfilt : (Finset.Icc (2 : ℕ) 12).filter (fun r => r * p ≤ n) = Finset.Icc 2 m := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, m, le_min_iff]
      constructor
      · rintro ⟨⟨hr2, hr12⟩, hmul⟩
        exact ⟨hr2, hr12, (Nat.le_div_iff_mul_le hp_prime.pos).mpr hmul⟩
      · rintro ⟨hr2, hr12, hrdiv⟩
        exact ⟨⟨hr2, hr12⟩, (Nat.le_div_iff_mul_le hp_prime.pos).mp hrdiv⟩
    rw [hfilt, Nat.card_Icc]
    omega
  rw [hcard_eq]
  have hcoeff : (11 : ℝ) / 12 - (1 : ℝ) / 12 * ((m - 1 : ℕ) : ℝ) = 1 - (m : ℝ) / 12 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
    ring
  rw [hcoeff]
  have hv : m ≤ (Nat.factorial n).factorization p :=
    le_trans (min_le_right 12 (n / p)) (factorial_factorization_ge_div n p hp_prime)
  have hvr : (m : ℝ) ≤ ((Nat.factorial n).factorization p : ℝ) := by exact_mod_cast hv
  have hm12r : (m : ℝ) ≤ 12 := by exact_mod_cast hm12
  exact max_le (by linarith) (by linarith)

/-! ### 3. Factorial Logarithm Lower Bound (Eq. 4.8) -/

private lemma factorial_log_gt (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * (Real.log (n : ℝ) - 1) < Real.log (Nat.factorial n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hlog_step : Real.log (Nat.factorial (k + 1) : ℝ) =
        Real.log ((k : ℝ) + 1) + Real.log (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (ne_of_gt hfact_pos)]
      push_cast; rfl
    have hlog_diff : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
      rw [← Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hk_pos)
      have h3 : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by
        field_simp [ne_of_gt hk_pos]; ring
      linarith
    rw [hlog_step]
    push_cast
    linarith

/-! ### 4. Harmonic Sum and High-Power Tame Loss -/

private lemma harmonic_sum_2_to_12 :
    (∑ r ∈ Finset.Icc (2 : ℕ) 12, ((r : ℝ)⁻¹)) = 58301 / 27720 ∧
    (2.1032106 : ℝ) < 58301 / 27720 := by
  constructor
  · norm_num [Finset.sum_Icc_succ_top]
  · norm_num

private lemma tameLoss_pow_eq_zero (a n : ℕ) (ha : 2 ≤ a) (hn : 12 ≤ n) :
    tameLoss (a ^ n) = 0 := by
  unfold tameLoss
  apply Finset.sum_eq_zero
  intro p hp
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ a ^ n := Nat.dvd_of_mem_primeFactors hp
  have hp_dvd_a : p ∣ a := hp_prime.dvd_of_dvd_pow hp_dvd
  have hva : 1 ≤ a.factorization p := by
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_a, by omega⟩
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  have hvan : 12 ≤ (a ^ n).factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  have hvan_r : (12 : ℝ) ≤ ((a ^ n).factorization p : ℝ) := by exact_mod_cast hvan
  have hmax : max (0 : ℝ) (1 - ((a ^ n).factorization p : ℝ) / 12) = 0 :=
    max_eq_left (by linarith)
  rw [hmax, zero_mul]

/-! ### 5. Assembly of Target 2 -/

/-- **Target 2 (Theorem 1.3(1) / Lemma 4.3 Eq. (4.6), Eq. (4.8), Lemma 3.1, Cor. 6.2 — Unconditional).** -/
public theorem target2_telescoping_legendre_and_factorial_log :
    (∀ n : ℕ, 1 ≤ n →
      tameLoss (Nat.factorial n) ≤
        (11 : ℝ) / 12 * chebyshevTheta (n : ℝ) -
        (1 : ℝ) / 12 * ∑ r ∈ Finset.Icc (2 : ℕ) 12, chebyshevTheta ((n : ℝ) / (r : ℝ))) ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) * (Real.log (n : ℝ) - 1) < Real.log (Nat.factorial n : ℝ)) ∧
    ((∑ r ∈ Finset.Icc (2 : ℕ) 12, ((r : ℝ)⁻¹)) = 58301 / 27720 ∧
      (2.1032106 : ℝ) < 58301 / 27720) ∧
    (∀ n : ℕ, 100 ≤ n →
      30 ≤ (Nat.factorial n).factorization 2 ∧ 18 ≤ (Nat.factorial n).factorization 3) ∧
    (∀ n : ℕ, 8 ≤ n → n ≤ 2 * (Nat.factorial n).factorization 2) ∧
    (∀ a n : ℕ, 2 ≤ a → 12 ≤ n → tameLoss (a ^ n) = 0) :=
  ⟨telescoping_legendre_bound,
   factorial_log_gt,
   harmonic_sum_2_to_12,
   wild_valuations_ge_100,
   two_adic_valuation_ge_half,
   tameLoss_pow_eq_zero⟩

end BrocardFactorial
