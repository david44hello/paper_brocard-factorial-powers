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
import BrocardFactorial.LegendreTelescoping
import BrocardFactorial.ModularWitnesses
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Target 3 — 2-Adic Exponent Bound and Exact Kernel Classification for `1 ≤ n ≤ 34`

Proves `target3_higher_power_two_adic_and_small_n_exact` unconditionally from Mathlib
(strictly `[propext, Classical.choice, Quot.sound]`):
- Section 5 Eqs. (5.4)–(5.5): 2-adic odd-prime exponent bound `ℓ ≤ 43` for `8 ≤ n < 10^5`;
- Section 5: `n! - 1 ≠ m²` for all `n ≥ 4`;
- Section 6 Remark: mod-24 / mod-5 shift filter forcing `A ∈ {1, 4, 9}` for `n ≥ 5`;
- Section 7.3: exact kernel-checked classification of `1 ≤ n ≤ 34` across all `20` shifts
  `1 ≤ |A| ≤ 10` (exact `17` triples) and all higher powers `n! ± 1 = m^k` (`m ≥ 2, k ≥ 2`).
-/

namespace BrocardFactorial

open scoped BigOperators

/-! ### 1. Exact 2-Adic Divisibility `2^{v₂(n!)} ∣ (u - σ)` and Exponent Bound `ℓ ≤ 43` -/

private lemma odd_power_two_adic_lower (n u ℓ : ℕ) (σ : ℤ)
    (hn : 2 ≤ n) (hu : 2 ≤ u) (hℓ_odd : Odd ℓ) (hσ : σ = 1 ∨ σ = -1)
    (heq : (u : ℤ) ^ ℓ = (Nat.factorial n : ℤ) + σ) :
    2 ^ (Nat.factorial n).factorization 2 ≤ u + 1 := by
  set v := (Nat.factorial n).factorization 2
  have h2dvd_fact : (2 : ℤ) ∣ (Nat.factorial n : ℤ) := by
    have h2 : 2 ∣ Nat.factorial n := by
      have : Nat.factorial 2 ∣ Nat.factorial n := Nat.factorial_dvd_factorial hn
      simpa using this
    exact_mod_cast h2
  -- Show `u` is odd
  have hu_odd : Odd u := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨k, hk⟩ := hev
    have h2u : (2 : ℤ) ∣ (u : ℤ) := ⟨k, by omega⟩
    have hℓ_pos : 1 ≤ ℓ := by obtain ⟨t, rfl⟩ := hℓ_odd; omega
    have h2pow : (2 : ℤ) ∣ (u : ℤ) ^ ℓ := dvd_pow h2u (by omega)
    have h2σ : (2 : ℤ) ∣ σ := by
      have : σ = (u : ℤ) ^ ℓ - (Nat.factorial n : ℤ) := by linarith
      rw [this]
      exact dvd_sub h2pow h2dvd_fact
    rcases hσ with rfl | rfl <;> omega
  -- Factor `u^ℓ - σ = (u - σ) * S` where `S = ∑_{j < ℓ} u^j * σ^{ℓ - 1 - j}`
  have hσ_pow : σ ^ ℓ = σ := by
    obtain ⟨t, rfl⟩ := hℓ_odd
    rcases hσ with rfl | rfl
    · simp
    · simp [pow_add, pow_mul]
  set S : ℤ := ∑ j ∈ Finset.range ℓ, (u : ℤ) ^ j * σ ^ (ℓ - 1 - j)
  have hfac : (Nat.factorial n : ℤ) = ((u : ℤ) - σ) * S := by
    have hgeom : ((u : ℤ) - σ) * S = (u : ℤ) ^ ℓ - σ ^ ℓ := by
      rw [mul_comm]
      exact geom_sum₂_mul (u : ℤ) σ ℓ
    linarith [hgeom, hσ_pow, heq]
  -- Each summand of `S` is odd, and `ℓ` is odd, so `S` is odd
  have hS_odd : ¬ ((2 : ℤ) ∣ S) := by
    have hmod_term : ∀ j ∈ Finset.range ℓ, ((u : ℤ) ^ j * σ ^ (ℓ - 1 - j)) % 2 = 1 := by
      intro j _
      have hu1 : (u : ℤ) % 2 = 1 := by obtain ⟨k, rfl⟩ := hu_odd; omega
      have hσ1 : σ % 2 = 1 := by rcases hσ with rfl | rfl <;> omega
      have hpow_odd : ∀ (a : ℤ) (e : ℕ), a % 2 = 1 → (a ^ e) % 2 = 1 := by
        intro a e ha
        induction e with
        | zero => simp
        | succ m ihm => rw [pow_succ, Int.mul_emod, ihm, ha]; norm_num
      rw [Int.mul_emod, hpow_odd _ _ hu1, hpow_odd _ _ hσ1]
      norm_num
    have hsum_mod : S % 2 = (ℓ : ℤ) % 2 := by
      have hmod : ∀ (s : Finset ℕ) (f : ℕ → ℤ),
          (∀ j ∈ s, f j % 2 = 1) → (∑ j ∈ s, f j) % 2 = (s.card : ℤ) % 2 := by
        intro s f hf
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, Int.add_emod,
            hf a (Finset.mem_cons_self a s),
            ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))]
          omega
      simpa only [Finset.card_range] using hmod (Finset.range ℓ) _ hmod_term
    have hℓ1 : (ℓ : ℤ) % 2 = 1 := by obtain ⟨t, rfl⟩ := hℓ_odd; omega
    intro h2S
    have h0 : S % 2 = 0 := Int.emod_eq_zero_of_dvd h2S
    omega
  -- `2^v ∣ n! = (u - σ) * S` and `Coprime (2^v) S.natAbs`, so `2^v ∣ (u - σ).natAbs`
  have h2v_dvd_fact : 2 ^ v ∣ Nat.factorial n := Nat.ordProj_dvd (Nat.factorial n) 2
  have hpos_us : 0 < (u : ℤ) - σ := by rcases hσ with rfl | rfl <;> omega
  have hS_pos : 0 < S := by
    have hfn_pos : (0 : ℤ) < (Nat.factorial n : ℤ) := by exact_mod_cast Nat.factorial_pos n
    nlinarith
  have hfact_nat : Nat.factorial n = Int.toNat ((u : ℤ) - σ) * Int.toNat S := by
    have h1 : ((Nat.factorial n : ℕ) : ℤ) =
        ((Int.toNat ((u : ℤ) - σ) : ℕ) : ℤ) * ((Int.toNat S : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (le_of_lt hpos_us), Int.toNat_of_nonneg (le_of_lt hS_pos)]
      exact hfac
    exact_mod_cast h1
  have hcop : Nat.Coprime (2 ^ v) (Int.toNat S) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2
    apply hS_odd
    have h1 : ((2 : ℕ) : ℤ) ∣ ((Int.toNat S : ℕ) : ℤ) := by exact_mod_cast h2
    rwa [Int.toNat_of_nonneg (le_of_lt hS_pos)] at h1
  have h2v_dvd_us : 2 ^ v ∣ Int.toNat ((u : ℤ) - σ) := by
    rw [hfact_nat] at h2v_dvd_fact
    exact hcop.dvd_of_dvd_mul_right h2v_dvd_fact
  have h2v_le : 2 ^ v ≤ Int.toNat ((u : ℤ) - σ) := Nat.le_of_dvd (by omega) h2v_dvd_us
  rcases hσ with rfl | rfl <;> omega

private lemma factorial_le_pow_self (n : ℕ) : Nat.factorial n ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    apply Nat.mul_le_mul_left
    exact le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k)

private lemma two_adic_exponent_le_43 (n u ℓ : ℕ) (σ : ℤ)
    (hn8 : 8 ≤ n) (hn_lt : n < 100000) (hu : 2 ≤ u) (_hℓp : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hσ : σ = 1 ∨ σ = -1) (heq : (u : ℤ) ^ ℓ = (Nat.factorial n : ℤ) + σ) :
    ℓ ≤ 43 := by
  set v := (Nat.factorial n).factorization 2
  have hv_ge : n ≤ 2 * v := target2_telescoping_legendre_and_factorial_log.2.2.2.2.1 n hn8
  have h2v_le : 2 ^ v ≤ u + 1 := odd_power_two_adic_lower n u ℓ σ (by omega) hu hℓ_odd hσ heq
  -- Since `n ≥ 8`, `v ≥ 4`, wait: in fact `2^4 = 16`, better: `v ≥ 6` since `n/2 + n/4 ≥ 6`
  have hv6 : 6 ≤ v := by
    have h8 : Nat.factorial 8 ∣ Nat.factorial n := Nat.factorial_dvd_factorial hn8
    have h8v : (Nat.factorial 8).factorization 2 = 7 := by
      have : Nat.factorial 8 = 2 ^ 7 * 315 := by decide
      rw [this, Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two]
      have hnd : ¬ (2 ∣ 315) := by decide
      have h0 : (315 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
      simp [h0]
    have hle : (Nat.factorial 8).factorization 2 ≤ v :=
      Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero 8) (Nat.factorial_ne_zero n) |>.mpr h8 2
    omega
  have hu63 : 63 ≤ u := by
    have : 2 ^ 6 ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv6
    have : 2 ^ 6 = 64 := by decide
    omega
  -- `(u + 1)^8 ≤ 2 * u^8` for `u ≥ 63`
  have hu_pow8 : (u + 1) ^ 8 ≤ 2 * u ^ 8 := by
    have hu_r : (63 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu63
    have hratio : ((u : ℝ) + 1) ≤ (64 / 63 : ℝ) * (u : ℝ) := by linarith
    have hpow_r : ((u : ℝ) + 1) ^ 8 ≤ ((64 / 63 : ℝ) * (u : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) hratio 8
    have hconst : ((64 / 63 : ℝ) ^ 8) ≤ 2 := by norm_num
    have h8 : ((u : ℝ) + 1) ^ 8 ≤ 2 * (u : ℝ) ^ 8 := by
      rw [mul_pow] at hpow_r
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ)) 8]
    exact_mod_cast h8
  -- `2^(4n - 1) ≤ u^8`
  have h2_le_u8 : 2 ^ (4 * n - 1) ≤ u ^ 8 := by
    have h1 : 2 ^ (4 * n) ≤ (2 ^ v) ^ 8 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 ^ v) ^ 8 ≤ (u + 1) ^ 8 := Nat.pow_le_pow_left h2v_le 8
    have h3 : 2 ^ (4 * n) = 2 * 2 ^ (4 * n - 1) := by
      have : 4 * n = (4 * n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  -- Upper bound `u^ℓ ≤ n^n + 1 ≤ (2^17)^n = 2^(17 n)`
  have huℓ_lt : u ^ ℓ < 2 ^ (17 * n) := by
    have huℓ_le : u ^ ℓ ≤ Nat.factorial n + 1 := by
      have h1 : ((u ^ ℓ : ℕ) : ℤ) ≤ ((Nat.factorial n + 1 : ℕ) : ℤ) := by
        push_cast
        rcases hσ with rfl | rfl <;> omega
      exact_mod_cast h1
    have hfact_lt : Nat.factorial n + 1 ≤ n ^ n := by
      have hstep : Nat.factorial n = n * Nat.factorial (n - 1) := by
        cases n with
        | zero => omega
        | succ m => exact Nat.factorial_succ m
      have hle1 : Nat.factorial (n - 1) ≤ (n - 1) ^ (n - 1) := factorial_le_pow_self (n - 1)
      have hlt_pow : (n - 1) ^ (n - 1) < n ^ (n - 1) :=
        Nat.pow_lt_pow_left (by omega) (by omega)
      have hpow_eq : n ^ n = n * n ^ (n - 1) := by
        cases n with
        | zero => omega
        | succ m => exact pow_succ' (m + 1) m
      have hmul : n * Nat.factorial (n - 1) + 1 ≤ n * n ^ (n - 1) := by nlinarith
      omega
    exact lt_of_le_of_lt (le_trans huℓ_le hfact_lt) (by
      have hn_lt2 : n < 2 ^ 17 := by
        have : 2 ^ 17 = 131072 := by decide
        omega
      calc n ^ n < (2 ^ 17) ^ n := Nat.pow_lt_pow_left hn_lt2 (by omega)
        _ = 2 ^ (17 * n) := (pow_mul 2 17 n).symm)
  -- Raise both sides to the 8-th power and compare exponents of 2
  have hexp_lt : 2 ^ ((4 * n - 1) * ℓ) < 2 ^ (136 * n) := by
    calc 2 ^ ((4 * n - 1) * ℓ) = (2 ^ (4 * n - 1)) ^ ℓ := pow_mul _ _ _
      _ ≤ (u ^ 8) ^ ℓ := Nat.pow_le_pow_left h2_le_u8 ℓ
      _ = (u ^ ℓ) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm 8 ℓ]
      _ < (2 ^ (17 * n)) ^ 8 := Nat.pow_lt_pow_left huℓ_lt (by norm_num)
      _ = 2 ^ (136 * n) := by rw [← pow_mul]; ring_nf
  have hlt_exp : (4 * n - 1) * ℓ < 136 * n :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hexp_lt
  by_contra hgt
  have hge44 : 44 ≤ ℓ := by omega
  have hmul : (4 * n - 1) * 44 ≤ (4 * n - 1) * ℓ := Nat.mul_le_mul_left _ hge44
  omega

/-! ### 2. Mod-4 Obstruction for `n! - 1` and Mod-24 / Mod-5 Shift Filter -/

private lemma fact_sub_one_ne_sq (n m : ℕ) (hn : 4 ≤ n) :
    (Nat.factorial n : ℤ) - 1 ≠ (m : ℤ) ^ 2 := by
  have h4 : 4 ∣ Nat.factorial n := by
    have h4f : Nat.factorial 4 ∣ Nat.factorial n := Nat.factorial_dvd_factorial hn
    exact dvd_trans (by decide : 4 ∣ Nat.factorial 4) h4f
  obtain ⟨k, hk⟩ := h4
  intro h
  have hm2 : (m ^ 2) % 4 = 0 ∨ (m ^ 2) % 4 = 1 := by
    have h4m : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases h4m with h0 | h1 | h2 | h3
    · left; rw [sq, Nat.mul_mod, h0]
    · right; rw [sq, Nat.mul_mod, h1]
    · left; rw [sq, Nat.mul_mod, h2]
    · right; rw [sq, Nat.mul_mod, h3]
  have hfn_pos : 1 ≤ Nat.factorial n := Nat.factorial_pos n
  have hnat : Nat.factorial n - 1 = m ^ 2 := by
    have h1 : ((Nat.factorial n - 1 : ℕ) : ℤ) = ((m ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hfn_pos, Nat.cast_one, Nat.cast_pow]; exact h
    exact_mod_cast h1
  rw [hk] at hnat
  omega

private lemma shift_mod24_mod5_filter (n : ℕ) (A m : ℤ) (hn : 5 ≤ n)
    (hA1 : 1 ≤ |A|) (hA2 : |A| ≤ 10) (heq : (Nat.factorial n : ℤ) + A = m ^ 2) :
    A = 1 ∨ A = 4 ∨ A = 9 := by
  have h120 : 120 ∣ Nat.factorial n := by
    have h5f : Nat.factorial 5 ∣ Nat.factorial n := Nat.factorial_dvd_factorial hn
    simpa [show Nat.factorial 5 = 120 by decide] using h5f
  obtain ⟨k, hk⟩ := h120
  have hsq24 : (m ^ 2) % 24 = 0 ∨ (m ^ 2) % 24 = 1 ∨ (m ^ 2) % 24 = 4 ∨
      (m ^ 2) % 24 = 9 ∨ (m ^ 2) % 24 = 12 ∨ (m ^ 2) % 24 = 16 := by
    set r := Int.toNat (m % 24)
    have hr_lt : r < 24 := by
      have := Int.emod_nonneg m (by norm_num : (24 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 24)
      omega
    have hr_eq : (r : ℤ) = m % 24 := Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num))
    have hmod : (m ^ 2) % 24 = ((r * r % 24 : ℕ) : ℤ) := by
      rw [sq, Int.mul_emod, ← hr_eq]; norm_cast
    rw [hmod]
    have hcheck : ∀ x ∈ Finset.range 24,
        (x * x) % 24 = 0 ∨ (x * x) % 24 = 1 ∨ (x * x) % 24 = 4 ∨
        (x * x) % 24 = 9 ∨ (x * x) % 24 = 12 ∨ (x * x) % 24 = 16 := by decide
    rcases hcheck r (Finset.mem_range.mpr hr_lt) with h | h | h | h | h | h <;> simp [h]
  have hsq5 : (m ^ 2) % 5 = 0 ∨ (m ^ 2) % 5 = 1 ∨ (m ^ 2) % 5 = 4 := by
    set r := Int.toNat (m % 5)
    have hr_lt : r < 5 := by
      have := Int.emod_nonneg m (by norm_num : (5 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 5)
      omega
    have hr_eq : (r : ℤ) = m % 5 := Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num))
    have hmod : (m ^ 2) % 5 = ((r * r % 5 : ℕ) : ℤ) := by
      rw [sq, Int.mul_emod, ← hr_eq]; norm_cast
    rw [hmod]
    have hcheck : ∀ x ∈ Finset.range 5, (x * x) % 5 = 0 ∨ (x * x) % 5 = 1 ∨ (x * x) % 5 = 4 := by
      decide
    rcases hcheck r (Finset.mem_range.mpr hr_lt) with h | h | h <;> simp [h]
  have h24 : (m ^ 2) % 24 = A % 24 := by
    rw [← heq, hk]; push_cast
    have : (120 : ℤ) * (k : ℤ) + A = A + 24 * (5 * (k : ℤ)) := by ring
    rw [this, Int.add_mul_emod_self_left]
  have h5 : (m ^ 2) % 5 = A % 5 := by
    rw [← heq, hk]; push_cast
    have : (120 : ℤ) * (k : ℤ) + A = A + 5 * (24 * (k : ℤ)) := by ring
    rw [this, Int.add_mul_emod_self_left]
  have hA_bd := abs_le.mp hA2
  have hA_nz : A ≠ 0 := by intro h0; subst h0; simp at hA1
  omega

/-! ### 3. Modular Kernel Checkers for `8 ≤ n ≤ 34` (Squares & Cubes, Strictly Standard Axioms) -/

private def factModT3 : ℕ → ℕ → ℕ
  | 0, p => 1 % p
  | n + 1, p => ((n + 1) * factModT3 n p) % p

private lemma factModT3_eq (n p : ℕ) : factModT3 n p = Nat.factorial n % p := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [factModT3, Nat.factorial_succ, ih, Nat.mul_mod_mod]

private def powModT3 (a : ℕ) : ℕ → ℕ → ℕ
  | 0, p => 1 % p
  | e + 1, p => (a * powModT3 a e p) % p

private lemma powModT3_eq (a e p : ℕ) : powModT3 a e p = (a ^ e) % p := by
  induction e with
  | zero => rfl
  | succ k ih => simp only [powModT3, pow_succ', ih, Nat.mul_mod_mod]

private def checkSqAtPrime (p n : ℕ) (A : ℤ) : Bool :=
  (List.range p).all (fun x => (x * x) % p != Int.toNat (((factModT3 n p : ℤ) + A) % (p : ℤ)))

private def hasSqWitnessT3 (n : ℕ) (A : ℤ) : Bool :=
  ([37, 41, 43, 47, 53, 59] : List ℕ).any (fun p => checkSqAtPrime p n A)

private lemma sqWitness_of_checkT3 (p n : ℕ) (A : ℤ) (hp : Nat.Prime p) (hodd : Odd p)
    (hchk : checkSqAtPrime p n A = true) :
    IsSquareModWitness p ((Nat.factorial n : ℤ) + A) := by
  refine ⟨hp, hodd, ?_⟩
  intro x hx
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hmod_fact : ((Nat.factorial n : ℤ) + A) % (p : ℤ) = ((factModT3 n p : ℤ) + A) % (p : ℤ) := by
    rw [factModT3_eq n p]
    have h1 : ((Nat.factorial n % p : ℕ) : ℤ) = (Nat.factorial n : ℤ) % (p : ℤ) := by
      exact_mod_cast Int.natCast_emod (Nat.factorial n) p
    rw [h1, Int.add_emod, Int.add_emod ((Nat.factorial n : ℤ) % (p : ℤ)) A, Int.emod_emod]
  rw [hmod_fact] at hx
  set r : ℕ := Int.toNat (x % (p : ℤ))
  have hr_lt : r < p := by
    have := Int.emod_nonneg x (ne_of_gt hp_pos)
    have := Int.emod_lt_of_pos x hp_pos
    omega
  have hr_eq : (r : ℤ) = x % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hp_pos))
  have hsq_mod : (x ^ 2 : ℤ) % (p : ℤ) = (((r * r) % p : ℕ) : ℤ) := by
    rw [sq, Int.mul_emod, ← hr_eq]; norm_cast
  rw [hsq_mod] at hx
  have hB_nn : 0 ≤ ((factModT3 n p : ℤ) + A) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
  have hnat_eq : (r * r) % p = Int.toNat (((factModT3 n p : ℤ) + A) % (p : ℤ)) := by
    have h1 : (((r * r) % p : ℕ) : ℤ) =
        ((Int.toNat (((factModT3 n p : ℤ) + A) % (p : ℤ)) : ℕ) : ℤ) := by
      rw [hx, Int.toNat_of_nonneg hB_nn]
    exact_mod_cast h1
  unfold checkSqAtPrime at hchk
  rw [List.all_eq_true] at hchk
  have hne := hchk r (List.mem_range.mpr hr_lt)
  simp [hnat_eq] at hne

private lemma exists_sqWitness_8_to_34 (n : ℕ) (A : ℤ) (hn1 : 8 ≤ n) (hn2 : n ≤ 34)
    (hA : A = 1 ∨ A = 4 ∨ A = 9) :
    ∃ p : ℕ, IsSquareModWitness p ((Nat.factorial n : ℤ) + A) := by
  have hall : ∀ m ∈ Finset.Icc 8 34, ∀ B ∈ ({1, 4, 9} : Finset ℤ), hasSqWitnessT3 m B = true := by
    decide
  have htrue : hasSqWitnessT3 n A = true :=
    hall n (Finset.mem_Icc.mpr ⟨hn1, hn2⟩) A (by rcases hA with rfl | rfl | rfl <;> decide)
  unfold hasSqWitnessT3 at htrue
  rw [List.any_eq_true] at htrue
  obtain ⟨p, hp_mem, hchk⟩ := htrue
  have hprime_odd : Nat.Prime p ∧ Odd p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by decide⟩
  exact ⟨p, sqWitness_of_checkT3 p n A hprime_odd.1 hprime_odd.2 hchk⟩

private def checkCubeAtPrime (p n : ℕ) (σ : ℤ) : Bool :=
  let r := Int.toNat (((factModT3 n p : ℤ) + σ) % (p : ℤ))
  (r != 0) && (powModT3 r ((p - 1) / 3) p != 1)

private def hasCubeWitnessT3 (n : ℕ) (σ : ℤ) : Bool :=
  ([13, 19, 31, 37, 43, 61] : List ℕ).any (fun p => checkCubeAtPrime p n σ)

private lemma cubeWitness_of_checkT3 (p n : ℕ) (σ : ℤ) (hp : Nat.Prime p) (hodd : Odd p)
    (hdvd3 : 3 ∣ (p - 1)) (hchk : checkCubeAtPrime p n σ = true) :
    IsOddPowerModWitness p 3 ((Nat.factorial n : ℤ) + σ) := by
  unfold checkCubeAtPrime at hchk
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hmod_fact : ((Nat.factorial n : ℤ) + σ) % (p : ℤ) = ((factModT3 n p : ℤ) + σ) % (p : ℤ) := by
    rw [factModT3_eq n p]
    have h1 : ((Nat.factorial n % p : ℕ) : ℤ) = (Nat.factorial n : ℤ) % (p : ℤ) := by
      exact_mod_cast Int.natCast_emod (Nat.factorial n) p
    rw [h1, Int.add_emod, Int.add_emod ((Nat.factorial n : ℤ) % (p : ℤ)) σ, Int.emod_emod]
  set r : ℕ := Int.toNat (((factModT3 n p : ℤ) + σ) % (p : ℤ))
  have hr_cast : (r : ℤ) = ((Nat.factorial n : ℤ) + σ) % (p : ℤ) := by
    rw [hmod_fact]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp_pos))
  refine ⟨hp, hodd, by norm_num, hdvd3, ?_, ?_⟩
  · intro h0
    apply hchk.1
    have : (r : ℤ) = 0 := by rw [hr_cast, h0]
    exact_mod_cast this
  · have hpow_mod : ∀ (a : ℤ) (e : ℕ), (a ^ e) % (p : ℤ) = ((a % (p : ℤ)) ^ e) % (p : ℤ) := by
      intro a e
      induction e with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, Int.mul_emod, ih, Int.mul_emod ((a % (p : ℤ)) ^ k), Int.emod_emod]
    have hpow_z : (((Nat.factorial n : ℤ) + σ) ^ ((p - 1) / 3)) % (p : ℤ) =
        ((powModT3 r ((p - 1) / 3) p : ℕ) : ℤ) := by
      rw [powModT3_eq, hpow_mod, ← hr_cast]
      norm_cast
    rw [hpow_z]
    intro h1
    apply hchk.2
    exact_mod_cast h1

/-! ### 4. Exact Classification of `1 ≤ n ≤ 34` for Squares and Higher Powers -/

private lemma small_n_squares_classification (n : ℕ) (A : ℤ) (m : ℕ)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 34) (hA1 : 1 ≤ |A|) (hA2 : |A| ≤ 10) :
    (Nat.factorial n : ℤ) + A = (m : ℤ) ^ 2 ↔ (n, A, m) ∈ smallShiftSolutions := by
  constructor
  · intro heq
    by_cases hn7 : n ≤ 7
    · have hm_lt : m ≤ 72 := by
        have hfn : Nat.factorial n ≤ 5040 := by
          have : Nat.factorial n ≤ Nat.factorial 7 := Nat.factorial_le hn7
          have h7 : Nat.factorial 7 = 5040 := by decide
          omega
        have hA_bd := (abs_le.mp hA2).2
        have hsq : (m : ℤ) ^ 2 ≤ 5050 := by omega
        have hsq_nat : m * m ≤ 5050 := by nlinarith
        nlinarith
      have hA_bd := abs_le.mp hA2
      have hA_nz : A ≠ 0 := by intro h0; subst h0; simp at hA1
      have hcheck7 : ∀ n' ∈ Finset.Icc (1 : ℕ) 7,
          ∀ A' ∈ (Finset.Icc (-10 : ℤ) 10).erase 0,
          ∀ m' ∈ Finset.Icc (0 : ℕ) 72,
            (Nat.factorial n' : ℤ) + A' = (m' : ℤ) ^ 2 → (n', A', m') ∈ smallShiftSolutions := by
        decide
      exact hcheck7 n (Finset.mem_Icc.mpr ⟨hn1, hn7⟩)
        A (Finset.mem_erase.mpr ⟨hA_nz, Finset.mem_Icc.mpr hA_bd⟩)
        m (Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm_lt⟩) heq
    · have hn8 : 8 ≤ n := by omega
      have hA_filt : A = 1 ∨ A = 4 ∨ A = 9 := shift_mod24_mod5_filter n A (m : ℤ) (by omega) hA1 hA2 heq
      obtain ⟨p, hw⟩ := exists_sqWitness_8_to_34 n A hn8 hn2 hA_filt
      exact absurd heq (target4_modular_witness_soundness_and_qr_card.1 p _ hw (m : ℤ))
  · intro hmem
    unfold smallShiftSolutions at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

private def v2FactAux : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      let m := n + 1
      m / 2 + m / 4 + m / 8 + m / 16 + m / 32

private lemma v2FactAux_le (n : ℕ) (hn : n ≤ 34) :
    v2FactAux n ≤ (Nat.factorial n).factorization 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  cases n with
  | zero => simp [v2FactAux]
  | succ m =>
    rw [Nat.factorization_def _ Nat.prime_two,
      padicValNat_factorial (b := 6) (by
        have : Nat.log 2 (m + 1) ≤ Nat.log 2 34 := Nat.log_mono_right hn
        have h34 : Nat.log 2 34 = 5 := by decide
        omega)]
    have hico : Finset.Ico 1 6 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
    rw [hico]
    simp only [v2FactAux, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
      not_false_eq_true, pow_one]
    have h2 : (2 : ℕ) ^ 2 = 4 := rfl
    have h3 : (2 : ℕ) ^ 3 = 8 := rfl
    have h4 : (2 : ℕ) ^ 4 = 16 := rfl
    have h5 : (2 : ℕ) ^ 5 = 32 := rfl
    rw [h2, h3, h4, h5]
    omega

private lemma small_n_higher_powers_classification (n m k : ℕ) (σ : ℤ)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 34) (hm : 2 ≤ m) (hk : 2 ≤ k) (hσ : σ = 1 ∨ σ = -1) :
    (Nat.factorial n : ℤ) + σ = (m : ℤ) ^ k ↔
      (σ = 1 ∧ ((n = 4 ∧ m = 5 ∧ k = 2) ∨ (n = 5 ∧ m = 11 ∧ k = 2) ∨
        (n = 7 ∧ m = 71 ∧ k = 2))) := by
  constructor
  · intro heq
    have hred := target4_modular_witness_soundness_and_qr_card.2.2.2 _ m k hm hk heq
    rcases hred with ⟨u, hu, hu_sq⟩ | ⟨ℓ, u, hℓp, hℓ_odd, hu, hu_pow⟩
    · -- Square branch: use `small_n_squares_classification`
      have hσ1 : 1 ≤ |σ| := by rcases hσ with rfl | rfl <;> norm_num
      have hσ10 : |σ| ≤ 10 := by rcases hσ with rfl | rfl <;> norm_num
      have hmem := (small_n_squares_classification n σ u hn1 hn2 hσ1 hσ10).mp hu_sq
      unfold smallShiftSolutions at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      -- Filter out `u < 2` and `σ ∉ {1, -1}`
      have hcases : (n = 4 ∧ σ = 1 ∧ u = 5) ∨ (n = 5 ∧ σ = 1 ∧ u = 11) ∨
          (n = 7 ∧ σ = 1 ∧ u = 71) := by
        rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
      -- Since `m^k = p^2` with `p ∈ {5, 11, 71}` prime and `m ≥ 2, k ≥ 2`, must have `m = p ∧ k = 2`
      have hprime_sq : ∀ p : ℕ, Nat.Prime p → m ^ k = p ^ 2 → m = p ∧ k = 2 := by
        intro p hp hmk
        have hm_dvd : m ∣ p ^ 2 := ⟨m ^ (k - 1), by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]; exact hmk.symm⟩
        have hm_cases : m = 1 ∨ m = p ∨ m = p ^ 2 := by
          rw [Nat.dvd_prime_pow hp] at hm_dvd
          obtain ⟨j, hj, rfl⟩ := hm_dvd
          have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl | rfl <;> simp
        rcases hm_cases with h1 | hmp | hmp2
        · omega
        · subst hmp
          have hk2 : k = 2 := Nat.pow_right_injective hp.two_le hmk
          exact ⟨rfl, hk2⟩
        · subst hmp2
          rw [← pow_mul] at hmk
          have : 2 * k = 2 := Nat.pow_right_injective hp.two_le hmk
          omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hmk : m ^ k = 5 ^ 2 := by exact_mod_cast heq.symm.trans hu_sq
        obtain ⟨rfl, rfl⟩ := hprime_sq 5 (by norm_num) hmk
        exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · have hmk : m ^ k = 11 ^ 2 := by exact_mod_cast heq.symm.trans hu_sq
        obtain ⟨rfl, rfl⟩ := hprime_sq 11 (by norm_num) hmk
        exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · have hmk : m ^ k = 71 ^ 2 := by exact_mod_cast heq.symm.trans hu_sq
        obtain ⟨rfl, rfl⟩ := hprime_sq 71 (by norm_num) hmk
        exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    · -- Odd prime power branch: show contradiction for every `1 ≤ n ≤ 34`!
      exfalso
      have hℓ3 : 3 ≤ ℓ := by
        have h2 := hℓp.two_le
        by_contra hlt
        have : ℓ = 2 := by omega
        subst this
        exact Nat.not_odd_iff_even.mpr even_two hℓ_odd
      by_cases hn7 : n ≤ 7
      · -- `n! + σ ≤ 5041`, so `u^3 ≤ u^ℓ ≤ 5041` forces `u ≤ 17` and `ℓ ≤ 12`
        have hfn : Nat.factorial n ≤ 5040 := by
          have : Nat.factorial n ≤ Nat.factorial 7 := Nat.factorial_le hn7
          have h7 : Nat.factorial 7 = 5040 := by decide
          omega
        have huℓ_le : u ^ ℓ ≤ 5041 := by
          have : (u : ℤ) ^ ℓ ≤ 5041 := by rcases hσ with rfl | rfl <;> omega
          exact_mod_cast this
        have hu17 : u ≤ 17 := by
          have h3 : u ^ 3 ≤ u ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ3
          by_contra hgt
          have : 18 ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have : 18 ^ 3 = 5832 := by decide
          omega
        have hℓ12 : ℓ ≤ 12 := by
          have h2 : 2 ^ ℓ ≤ u ^ ℓ := Nat.pow_le_pow_left hu ℓ
          by_contra hgt
          have : 2 ^ 13 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : 2 ^ 13 = 8192 := by decide
          omega
        have hno : ∀ n' ∈ Finset.Icc (1 : ℕ) 7, ∀ u' ∈ Finset.Icc (2 : ℕ) 17,
            ∀ ℓ' ∈ Finset.Icc (3 : ℕ) 12,
            ∀ σ' ∈ ({1, -1} : Finset ℤ), (Nat.factorial n' : ℤ) + σ' ≠ (u' : ℤ) ^ ℓ' := by
          decide
        exact hno n (Finset.mem_Icc.mpr ⟨hn1, hn7⟩) u (Finset.mem_Icc.mpr ⟨hu, hu17⟩)
          ℓ (Finset.mem_Icc.mpr ⟨hℓ3, hℓ12⟩) σ (by rcases hσ with rfl | rfl <;> decide) hu_pow
      · -- `8 ≤ n ≤ 34`: by 2-adic lower bound `2^(v2FactAux n) ≤ u + 1`
        have hn8 : 8 ≤ n := by omega
        have h2v : 2 ^ v2FactAux n ≤ u + 1 :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (v2FactAux_le n hn2))
            (odd_power_two_adic_lower n u ℓ σ (by omega) hu hℓ_odd hσ hu_pow.symm)
        have hu_ge : 2 ^ v2FactAux n - 1 ≤ u := by omega
        have huℓ_le : u ^ ℓ ≤ Nat.factorial n + 1 := by
          have h1 : ((u ^ ℓ : ℕ) : ℤ) ≤ ((Nat.factorial n + 1 : ℕ) : ℤ) := by
            push_cast
            rcases hσ with rfl | rfl <;> linarith [hu_pow]
          exact_mod_cast h1
        by_cases hℓ5 : 5 ≤ ℓ
        · have h5_contra : ∀ m ∈ Finset.Icc 8 34, Nat.factorial m + 1 < (2 ^ v2FactAux m - 1) ^ 5 := by
            decide
          have hlt := h5_contra n (Finset.mem_Icc.mpr ⟨hn8, hn2⟩)
          have hge5 : (2 ^ v2FactAux n - 1) ^ 5 ≤ u ^ ℓ :=
            le_trans (Nat.pow_le_pow_left hu_ge 5) (Nat.pow_le_pow_right (by omega) hℓ5)
          omega
        · have hℓ_eq3 : ℓ = 3 := by obtain ⟨t, rfl⟩ := hℓ_odd; omega
          subst hℓ_eq3
          by_cases hsmall : n ∈ ({8, 9, 10, 12, 16} : Finset ℕ)
          · have h3_contra : ∀ m ∈ ({8, 9, 10, 12, 16} : Finset ℕ),
                Nat.factorial m + 1 < (2 ^ v2FactAux m - 1) ^ 3 := by decide
            have hlt := h3_contra n hsmall
            have hge3 : (2 ^ v2FactAux n - 1) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left hu_ge 3
            omega
          · -- Remaining 22 values of `n` eliminated by `cube_primes = [13, 19, 31, 37, 43, 61]`
            have hall_cube : ∀ m ∈ (Finset.Icc 8 34).filter (fun x => x ∉ ({8, 9, 10, 12, 16} : Finset ℕ)),
                ∀ s ∈ ({1, -1} : Finset ℤ), hasCubeWitnessT3 m s = true := by decide
            have htrue : hasCubeWitnessT3 n σ = true :=
              hall_cube n (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn8, hn2⟩, hsmall⟩)
                σ (by rcases hσ with rfl | rfl <;> decide)
            unfold hasCubeWitnessT3 at htrue
            rw [List.any_eq_true] at htrue
            obtain ⟨p, hp_mem, hchk⟩ := htrue
            have hprop : Nat.Prime p ∧ Odd p ∧ 3 ∣ (p - 1) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
              rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact ⟨by norm_num, by decide, by decide⟩
            have hw := cubeWitness_of_checkT3 p n σ hprop.1 hprop.2.1 hprop.2.2 hchk
            exact target4_modular_witness_soundness_and_qr_card.2.2.1 p 3 _ hw (u : ℤ) hu_pow
  · rintro ⟨rfl, (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)⟩ <;> decide

/-! ### 5. Assembly of Target 3 -/

/-- **Target 3 (Sec. 5 Eqs. (5.4)–(5.5), Sec. 6 Remark, Sec. 7.3 — Unconditional, Kernel-Checked).** -/
public theorem target3_higher_power_two_adic_and_small_n_exact :
    (∀ (n u ℓ : ℕ) (σ : ℤ), 8 ≤ n → n < 100000 → 2 ≤ u → Nat.Prime ℓ → Odd ℓ →
      (σ = 1 ∨ σ = -1) → (u : ℤ) ^ ℓ = (Nat.factorial n : ℤ) + σ → ℓ ≤ 43) ∧
    (∀ (n m : ℕ), 4 ≤ n → (Nat.factorial n : ℤ) - 1 ≠ (m : ℤ) ^ 2) ∧
    (∀ (n : ℕ) (A m : ℤ), 5 ≤ n → 1 ≤ |A| → |A| ≤ 10 →
      (Nat.factorial n : ℤ) + A = m ^ 2 → A = 1 ∨ A = 4 ∨ A = 9) ∧
    (∀ (n : ℕ) (A : ℤ) (m : ℕ), 1 ≤ n → n ≤ 34 → 1 ≤ |A| → |A| ≤ 10 →
      ((Nat.factorial n : ℤ) + A = (m : ℤ) ^ 2 ↔ (n, A, m) ∈ smallShiftSolutions)) ∧
    (∀ (n m k : ℕ) (σ : ℤ), 1 ≤ n → n ≤ 34 → 2 ≤ m → 2 ≤ k → (σ = 1 ∨ σ = -1) →
      ((Nat.factorial n : ℤ) + σ = (m : ℤ) ^ k ↔
        (σ = 1 ∧ ((n = 4 ∧ m = 5 ∧ k = 2) ∨ (n = 5 ∧ m = 11 ∧ k = 2) ∨
          (n = 7 ∧ m = 71 ∧ k = 2))))) :=
  ⟨two_adic_exponent_le_43,
   fact_sub_one_ne_sq,
   shift_mod24_mod5_filter,
   small_n_squares_classification,
   small_n_higher_powers_classification⟩

end BrocardFactorial
