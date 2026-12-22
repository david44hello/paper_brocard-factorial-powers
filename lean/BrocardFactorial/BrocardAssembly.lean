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
import BrocardFactorial.TwoAdicAndSmallCases
import BrocardFactorial.ModularWitnesses
import BrocardFactorial.ExplicitCutoffs
import BrocardFactorial.UniversalGap
import BrocardFactorial.PowerScaleGap
import Mathlib.Tactic

/-!
# Targets 10, 12, 13, 14 — End-to-End Assembly: Brocard's Problem, `n! ± 1 = m^k`, Erdős #936, All 20 Shifts, Base Cases `m ∈ {0, 1}`, and Asymptotic Powerful Gap

Proves `target10_brocard_generalized_powers_and_shift_classification`,
`target12_theorem14_universal_gap_and_full_cutoff`, `target13_theorem12_base_cases_zero_one`,
and `target14_theorem14_asymptotic_powerful_gap` from `BKLNWBounds chebyshevTheta`,
`EMW.EMWPrintedInput` (strictly printed `[OAI26emw]`), and (for Target 10 only)
`FiniteSweepWitnesses 35 100000000 35 100000`.
-/

namespace BrocardFactorial

private lemma factorial_log_ge_600 {n : ℕ} (hn : 100000000 ≤ n) :
    600 ≤ Real.log (Nat.factorial n : ℝ) := by
  have hT1 := target1_spectral_constants_and_simple_primes
  have hT2 := target2_telescoping_legendre_and_factorial_log
  have hlog2 : (6 : ℝ) / 10 < Real.log 2 := by
    have := hT1.2.2.2.2.2.2.2
    linarith
  have hn_ge8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 8 ≤ n by omega)
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    have : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [this, Real.log_pow]
    push_cast
    ring
  have hlogn : (18 : ℝ) / 10 < Real.log (n : ℝ) := by
    have hle : Real.log (8 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge8
    linarith
  have hfac := hT2.2.1 n (by omega)
  have hn_ge : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma pow_isThreeFull {u ℓ : ℕ} (hu : 2 ≤ u) (hℓ : 3 ≤ ℓ) : IsThreeFull (u ^ ℓ) := by
  refine ⟨Nat.one_le_pow ℓ u (by omega), ?_⟩
  intro p hp hdvd
  have hpu : p ∣ u := hp.dvd_of_dvd_pow hdvd
  have hmem : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩
  have hvu : 1 ≤ u.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  nlinarith

private lemma universal_gap_for_factorial
    (hSpec : SpectralCoverBounds (fun M => Real.log (simplePrimeProd M : ℝ)) tameLoss)
    {n : ℕ} {A : ℤ} (hn : 100000000 ≤ n) (hA : A ≠ 0) (hpos : 0 < (Nat.factorial n : ℤ) + A) :
    (QStar - 1 / 6) * Real.log (Nat.factorial n : ℝ) - tameLoss (Nat.factorial n) - 20 ≤
      Real.log (|A| : ℝ) +
        QStar * Real.log (simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + A)) : ℝ) := by
  have hT8 := target8_universal_gap_reduction_and_erdos_936
  have hfac2 : 2 ≤ Nat.factorial n := by
    have h2n : 2 ≤ n := by omega
    calc 2 = Nat.factorial 2 := by norm_num
      _ ≤ Nat.factorial n := Nat.factorial_le h2n
  have h600 : 600 ≤ Real.log (Nat.factorial n : ℝ) := factorial_log_ge_600 hn
  exact hT8.2.1 (Nat.factorial n) A hfac2 h600 hA hpos
    (hSpec.2.2 (Nat.factorial n) A hfac2 h600 hA hpos)

/-- **Target 10 (Theorems 1.1, 1.2, 1.4(2)–(4) — Complete End-to-End Reduction):**
Given `hBKLNW : BKLNWBounds chebyshevTheta` (`[BKLNW21]`),
`hEMW : EMW.EMWPrintedInput` (strictly printed `[OAI26emw]` local period rings and placewise
spectral inequality `(15.6)`; all bridging steps and `SpectralCoverBounds` are proved inside Lean),
and `hSweep : FiniteSweepWitnesses 35 100000000 35 100000` (Section 4 modular verifier):
1. **Theorem 1.1 (Brocard's Problem):** `n! + 1 = m²` (`n, m ≥ 1`) iff `(n, m) ∈ {(4,5), (5,11), (7,71)}`;
2. **Theorem 1.2 (Generalized Factorial Powers `n! ± 1 = m^k`, `n ≥ 1, m ≥ 2, k ≥ 2`):**
   `n! + 1 = m^k` iff `(n, m, k) ∈ {(4,5,2), (5,11,2), (7,71,2)}`, and `n! - 1 ≠ m^k`;
3. **Theorem 1.4(2)–(3) (Short Power-Scale Gap & Erdős #936 `a^n ± 1`):**
   `(n!)^{1/10000} < |M - n!|` for all `n ≥ 10^8` and powerful `M`, and
   `0 < (49/240) n log a - 191/2 ≤ log P(a^n ± 1)` for all `a ≥ 2, n ≥ 1000`;
4. **Theorem 1.4(4) (All 20 Shifts `1 ≤ |A| ≤ 10`):**
   `n! + A = m²` (`n ≥ 1, m ≥ 0`) iff `(n, A, m) ∈ smallShiftSolutions` (exact `17` triples). -/
public theorem target10_brocard_generalized_powers_and_shift_classification
    (hBKLNW : BKLNWBounds chebyshevTheta)
    (hEMW : EMW.EMWPrintedInput)
    (hSweep : FiniteSweepWitnesses 35 100000000 35 100000) :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (Nat.factorial n + 1 = m ^ 2 ↔
        (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71))) ∧
    (∀ n m k : ℕ, 1 ≤ n → 2 ≤ m → 2 ≤ k →
      (Nat.factorial n + 1 = m ^ k ↔
        (n = 4 ∧ m = 5 ∧ k = 2) ∨ (n = 5 ∧ m = 11 ∧ k = 2) ∨ (n = 7 ∧ m = 71 ∧ k = 2)) ∧
      (Nat.factorial n : ℤ) - 1 ≠ (m : ℤ) ^ k) ∧
    ((∀ n M : ℕ, 100000000 ≤ n → IsPowerful M →
        (Nat.factorial n : ℝ) ^ ((1 : ℝ) / 10000) < |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)|) ∧
      (∀ (a n : ℕ) (σ : ℤ), 2 ≤ a → 1000 ≤ n → (σ = 1 ∨ σ = -1) →
        0 < (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ∧
        (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ≤
          Real.log (simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) : ℝ))) ∧
    (∀ (n : ℕ) (A : ℤ) (m : ℕ), 1 ≤ n → 1 ≤ |A| → |A| ≤ 10 →
      ((Nat.factorial n : ℤ) + A = (m : ℤ) ^ 2 ↔ (n, A, m) ∈ smallShiftSolutions)) := by
  have hSpec := target11_derive_spectral_cover_bounds hEMW
  have hT1 := target1_spectral_constants_and_simple_primes
  have hT3 := target3_higher_power_two_adic_and_small_n_exact
  have hT4 := target4_modular_witness_soundness_and_qr_card
  have hT5 := target5_thm13_and_prop51_explicit_cutoffs hBKLNW hEMW
  have hT8 := target8_universal_gap_reduction_and_erdos_936
  have hT9 := target9_power_scale_gap_and_log_cutoff
  have hShiftAll : ∀ (n : ℕ) (A : ℤ) (m : ℕ), 1 ≤ n → 1 ≤ |A| → |A| ≤ 10 →
      ((Nat.factorial n : ℤ) + A = (m : ℤ) ^ 2 ↔ (n, A, m) ∈ smallShiftSolutions) := by
    intro n A m hn hA1 hA10
    by_cases h34 : n ≤ 34
    · exact hT3.2.2.2.1 n A m hn h34 hA1 hA10
    · constructor
      · intro heq
        exfalso
        have hA_ne : A ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hA1
          norm_num at hA1
        have hn_lt_max : (n : ℝ) < max (100000000 : ℝ) (1000 * Real.log (|A| : ℝ)) :=
          hT9.2.1 n A hA_ne
            (fun h1e8 => hT5.2.1 n (by omega))
            (fun h1e8 => (hT5.1 n (by omega)).2)
            (fun h1e8 hpos => universal_gap_for_factorial hSpec h1e8 hA_ne hpos)
            (Or.inr ⟨m, 2, le_rfl, heq⟩)
        have hA_small : 1000 * Real.log (|A| : ℝ) < (100000000 : ℝ) :=
          hT9.2.2 A hA1 hA10
        have hn_lt : (n : ℝ) < 100000000 := by
          rw [max_eq_left (le_of_lt hA_small)] at hn_lt_max
          exact hn_lt_max
        have hn_le : n ≤ 100000000 := by
          have : n < 100000000 := by exact_mod_cast hn_lt
          omega
        obtain ⟨p, hp⟩ := hSweep.1 A hA1 hA10 n (by omega) hn_le
        exact hT4.1 p _ hp (m : ℤ) heq
      · intro hmem
        exfalso
        simp only [smallShiftSolutions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
          ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
          ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
          ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
  have hBrocard : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (Nat.factorial n + 1 = m ^ 2 ↔
        (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71)) := by
    intro n m hn _
    have hiff := hShiftAll n 1 m hn (by norm_num) (by norm_num)
    have hcast : Nat.factorial n + 1 = m ^ 2 ↔ (Nat.factorial n : ℤ) + 1 = (m : ℤ) ^ 2 := by
      exact_mod_cast Iff.rfl
    rw [hcast, hiff]
    simp only [smallShiftSolutions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hGenPow : ∀ n m k : ℕ, 1 ≤ n → 2 ≤ m → 2 ≤ k →
      (Nat.factorial n + 1 = m ^ k ↔
        (n = 4 ∧ m = 5 ∧ k = 2) ∨ (n = 5 ∧ m = 11 ∧ k = 2) ∨ (n = 7 ∧ m = 71 ∧ k = 2)) ∧
      (Nat.factorial n : ℤ) - 1 ≠ (m : ℤ) ^ k := by
    intro n m k hn hm hk
    by_cases h34 : n ≤ 34
    · have hp1 := hT3.2.2.2.2 n m k 1 hn h34 hm hk (Or.inl rfl)
      have hm1 := hT3.2.2.2.2 n m k (-1) hn h34 hm hk (Or.inr rfl)
      constructor
      · have hcast : Nat.factorial n + 1 = m ^ k ↔ (Nat.factorial n : ℤ) + 1 = (m : ℤ) ^ k := by
          exact_mod_cast Iff.rfl
        rw [hcast, hp1]
        simp
      · intro heq
        have heq' : (Nat.factorial n : ℤ) + (-1) = (m : ℤ) ^ k := by linarith
        have hbad := hm1.mp heq'
        omega
    · have hno : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → (Nat.factorial n : ℤ) + σ ≠ (m : ℤ) ^ k := by
        intro σ hσ heq
        rcases hT4.2.2.2 ((Nat.factorial n : ℤ) + σ) m k hm hk heq with
          ⟨u, hu, hu2⟩ | ⟨ℓ, u, hℓp, hℓodd, hu, huℓ⟩
        · rcases hσ with rfl | rfl
          · have hnat : Nat.factorial n + 1 = u ^ 2 := by exact_mod_cast hu2
            have hbr := (hBrocard n u hn (by omega)).mp hnat
            rcases hbr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          · exact hT3.2.1 n u (by omega) (by linarith)
        · have hℓ3 : 3 ≤ ℓ := by
            have h2 := hℓp.two_le
            rcases hℓodd with ⟨t, ht⟩
            omega
          have hpos_val : 0 ≤ (Nat.factorial n : ℤ) + σ := by
            rw [huℓ]
            positivity
          have htoNat : Int.toNat ((Nat.factorial n : ℤ) + σ) = u ^ ℓ := by
            have : (Int.toNat ((Nat.factorial n : ℤ) + σ) : ℤ) = ((u ^ ℓ : ℕ) : ℤ) := by
              rw [Int.toNat_of_nonneg hpos_val, huℓ, Nat.cast_pow]
            exact_mod_cast this
          have h3full : IsThreeFull (Int.toNat ((Nat.factorial n : ℤ) + σ)) := by
            rw [htoNat]
            exact pow_isThreeFull hu hℓ3
          have hn100k : n < 100000 := hT5.2.2.2.2.2 n σ hσ h3full
          have hℓ43 : ℓ ≤ 43 := hT3.1 n u ℓ σ (by omega) hn100k hu hℓp hℓodd hσ huℓ.symm
          obtain ⟨p, hp⟩ := hSweep.2 σ hσ ℓ hℓp hℓ3 (by omega) n (by omega) (by omega)
          exact hT4.2.2.1 p ℓ _ hp (u : ℤ) huℓ
      constructor
      · constructor
        · intro heq
          exfalso
          exact hno 1 (Or.inl rfl) (by exact_mod_cast heq)
        · rintro (⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩) <;> omega
      · intro heq
        exact hno (-1) (Or.inr rfl) (by linarith)
  have hGapErdos :
      (∀ n M : ℕ, 100000000 ≤ n → IsPowerful M →
        (Nat.factorial n : ℝ) ^ ((1 : ℝ) / 10000) < |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)|) ∧
      (∀ (a n : ℕ) (σ : ℤ), 2 ≤ a → 1000 ≤ n → (σ = 1 ∨ σ = -1) →
        0 < (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ∧
        (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ≤
          Real.log (simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) : ℝ)) := by
    constructor
    · intro n M hn hM
      have hnotpow : ¬ IsPowerful (Nat.factorial n) := (hT5.1 n (by omega)).2
      have hT : tameLoss (Nat.factorial n) < 0.7416 * (n : ℝ) := hT5.2.1 n (by omega)
      have hne : M ≠ Nat.factorial n := fun h => hnotpow (h ▸ hM)
      set A : ℤ := (M : ℤ) - (Nat.factorial n : ℤ)
      have hA_ne : A ≠ 0 := by omega
      have hpos : 0 < (Nat.factorial n : ℤ) + A := by
        have hM1 := hM.1
        dsimp only [A]
        omega
      have htoNat : Int.toNat ((Nat.factorial n : ℤ) + A) = M := by
        dsimp only [A]
        omega
      have hgap := universal_gap_for_factorial hSpec hn hA_ne hpos
      rw [htoNat] at hgap
      have hgap' :
          (QStar - 1 / 6) * Real.log (Nat.factorial n : ℝ) - tameLoss (Nat.factorial n) - 20 ≤
            Real.log (|(M : ℤ) - (Nat.factorial n : ℤ)| : ℝ) +
              QStar * Real.log (simplePrimeProd M : ℝ) := by
        simpa [A, Int.cast_abs] using hgap
      have hchain := hT9.1 n M hn hM hT hnotpow hgap'
      exact lt_of_lt_of_le hchain.1 hchain.2
    · intro a n σ ha hn hσ
      have han2 : 2 ≤ a ^ n := by
        calc 2 ≤ a := ha
          _ = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      have h600 : 600 ≤ Real.log ((a ^ n : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
        have h1000 : 600 < 1000 * Real.log 2 := hT1.2.2.2.2.2.2.2
        have hloga : Real.log 2 ≤ Real.log (a : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast ha)
        have hn' : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hmul : (1000 : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log (a : ℝ) :=
          mul_le_mul hn' hloga (le_of_lt hlog2_pos) (by linarith)
        linarith
      have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have hpos : 0 < ((a ^ n : ℕ) : ℤ) + σ := by
        rcases hσ with rfl | rfl <;> omega
      have hgap := hT8.2.1 (a ^ n) σ han2 h600 hσ_ne hpos
        (hSpec.2.2 (a ^ n) σ han2 h600 hσ_ne hpos)
      have herd := hT8.2.2 a n σ ha hn hσ hgap
      exact ⟨herd.1, herd.2.1⟩
  exact ⟨hBrocard, hGenPow, hGapErdos, hShiftAll⟩

/-- **Target 12 (Theorem 1.4(1) / Prop. 3.2 & Full Theorem 1.4(2) — Reduction without Finite Sweep):**
Given `hBKLNW : BKLNWBounds chebyshevTheta` (`[BKLNW21]`) and `hEMW : EMW.EMWPrintedInput`
(strictly printed `[OAI26emw]`):
1. **Theorem 1.4(1) / Proposition 3.2 (Universal Gap Inequality, Eq. 3.3 / 1.11):**
   For every integer `X ≥ 2` with `log X ≥ 600` and every nonzero `A : ℤ` with `X + A > 0`,
   `(QStar - 1/6) log X - T_X - 20 ≤ log |A| + QStar log P(X + A)`;
2. **Theorem 1.4(2) Full Power-Scale Gap Chain (Eq. 1.9):**
   For every `n ≥ 10^8` and every powerful `M`,
   `(n!)^{1/10000} < (n!)^{Q* - 1/6} exp(-T(n) - 20) ≤ |M - n!|`;
3. **Theorem 1.4(2) Uniform Logarithmic Cutoff (Eq. 1.10):**
   For every `n : ℕ` and nonzero `A : ℤ`, if `|n! + A|` is powerful or `n! + A = m^k` (`k ≥ 2`),
   then `(n : ℝ) < max 10^8 (1000 log |A|)`. -/
public theorem target12_theorem14_universal_gap_and_full_cutoff
    (hBKLNW : BKLNWBounds chebyshevTheta)
    (hEMW : EMW.EMWPrintedInput) :
    (∀ (X : ℕ) (A : ℤ), 2 ≤ X → 600 ≤ Real.log (X : ℝ) → A ≠ 0 → 0 < (X : ℤ) + A →
      (QStar - 1 / 6) * Real.log (X : ℝ) - tameLoss X - 20 ≤
        Real.log (|A| : ℝ) + QStar * Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ)) ∧
    (∀ (n M : ℕ), 100000000 ≤ n → IsPowerful M →
      (Nat.factorial n : ℝ) ^ ((1 : ℝ) / 10000) <
        (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) ∧
      (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) ≤
        |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)|) ∧
    (∀ (n : ℕ) (A : ℤ), A ≠ 0 →
      (IsPowerful (Int.natAbs ((Nat.factorial n : ℤ) + A)) ∨
        ∃ m k : ℕ, 2 ≤ k ∧ (Nat.factorial n : ℤ) + A = (m : ℤ) ^ k) →
      (n : ℝ) < max (100000000 : ℝ) (1000 * Real.log (|A| : ℝ))) := by
  have hSpec := target11_derive_spectral_cover_bounds hEMW
  have hT5 := target5_thm13_and_prop51_explicit_cutoffs hBKLNW hEMW
  have hT8 := target8_universal_gap_reduction_and_erdos_936
  have hT9 := target9_power_scale_gap_and_log_cutoff
  refine ⟨?_, ?_, ?_⟩
  · intro X A hX2 hHX hAne hpos
    exact hT8.2.1 X A hX2 hHX hAne hpos (hSpec.2.2 X A hX2 hHX hAne hpos)
  · intro n M hn hM
    have hnotpow : ¬ IsPowerful (Nat.factorial n) := (hT5.1 n (by omega)).2
    have hT : tameLoss (Nat.factorial n) < 0.7416 * (n : ℝ) := hT5.2.1 n (by omega)
    have hne : M ≠ Nat.factorial n := fun h => hnotpow (h ▸ hM)
    set A : ℤ := (M : ℤ) - (Nat.factorial n : ℤ)
    have hA_ne : A ≠ 0 := by omega
    have hpos : 0 < (Nat.factorial n : ℤ) + A := by
      have hM1 := hM.1
      dsimp only [A]
      omega
    have htoNat : Int.toNat ((Nat.factorial n : ℤ) + A) = M := by
      dsimp only [A]
      omega
    have hgap := universal_gap_for_factorial hSpec hn hA_ne hpos
    rw [htoNat] at hgap
    have hgap' :
        (QStar - 1 / 6) * Real.log (Nat.factorial n : ℝ) - tameLoss (Nat.factorial n) - 20 ≤
          Real.log (|(M : ℤ) - (Nat.factorial n : ℤ)| : ℝ) +
            QStar * Real.log (simplePrimeProd M : ℝ) := by
      simpa [A, Int.cast_abs] using hgap
    exact hT9.1 n M hn hM hT hnotpow hgap'
  · intro n A hAne hpow
    exact hT9.2.1 n A hAne
      (fun hn => hT5.2.1 n (by omega))
      (fun hn => (hT5.1 n (by omega)).2)
      (fun hn hpos => universal_gap_for_factorial hSpec hn hAne hpos)
      hpow

/-- **Target 13 (Theorem 1.2 base-case addendum for `m ∈ {0, 1}` — Unconditional):**
For every `n ≥ 1`, `m ∈ {0, 1}`, and `k ≥ 2`, `n! + 1 ≠ m^k`, and `n! - 1 = m^k` holds
if and only if `(n, m) = (1, 0)` (`1! - 1 = 0^k`) or `(n, m) = (2, 1)` (`2! - 1 = 1^k`). -/
public theorem target13_theorem12_base_cases_zero_one :
    ∀ (n m k : ℕ), 1 ≤ n → m ≤ 1 → 2 ≤ k →
      Nat.factorial n + 1 ≠ m ^ k ∧
      ((Nat.factorial n : ℤ) - 1 = (m : ℤ) ^ k ↔ (n = 1 ∧ m = 0) ∨ (n = 2 ∧ m = 1)) := by
  intro n m k hn hm hk
  have hfac_ge1 : 1 ≤ Nat.factorial n := Nat.factorial_pos n
  have hmk_le1 : m ^ k ≤ 1 := by
    interval_cases m
    · rw [zero_pow (by omega)]; decide
    · rw [one_pow]
  constructor
  · omega
  · constructor
    · intro heq
      interval_cases m
      · rw [Nat.cast_zero, zero_pow (by omega)] at heq
        have hf1 : Nat.factorial n = 1 := by omega
        have hn1 : n = 1 := by
          by_contra hne
          have h2 : 2 ≤ n := by omega
          have := Nat.factorial_le h2
          have h2v : Nat.factorial 2 = 2 := by decide
          omega
        exact Or.inl ⟨hn1, rfl⟩
      · rw [Nat.cast_one, one_pow] at heq
        have hf2 : Nat.factorial n = 2 := by omega
        have hn2 : n = 2 := by
          by_contra hne
          rcases (show n = 1 ∨ 3 ≤ n by omega) with rfl | h3
          · norm_num [Nat.factorial] at hf2
          · have := Nat.factorial_le h3
            have h3v : Nat.factorial 3 = 6 := by decide
            omega
        exact Or.inr ⟨hn2, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp [Nat.factorial, zero_pow (by omega : k ≠ 0)]
      · simp [Nat.factorial]

/-- **Target 14 (Theorem 1.4(2) asymptotic exponent — Reduction without Finite Sweep):**
Given `hBKLNW : BKLNWBounds chebyshevTheta` and `hEMW : EMW.EMWPrintedInput`, as `n → ∞`,
every powerful integer `M` lies at distance at least `(n!)^{5/6 - √(5/8) - o(1)}` from `n!`. -/
public theorem target14_theorem14_asymptotic_powerful_gap
    (hBKLNW : BKLNWBounds chebyshevTheta)
    (hEMW : EMW.EMWPrintedInput) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ M : ℕ, IsPowerful M →
      (Nat.factorial n : ℝ) ^ (5 / 6 - Real.sqrt (5 / 8) - ε) ≤
        |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)| := by
  have hT1 := target1_spectral_constants_and_simple_primes
  have hT2 := target2_telescoping_legendre_and_factorial_log
  have hT5 := target5_thm13_and_prop51_explicit_cutoffs hBKLNW hEMW
  have hT12 := target12_theorem14_universal_gap_and_full_cutoff hBKLNW hEMW
  intro ε hε
  refine ⟨max 100000000 (Nat.ceil (Real.exp (1 + 1 / ε)) + 1), ?_⟩
  intro n hn M hM
  have hn1e8 : 100000000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_exp : Real.exp (1 + 1 / ε) < (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp (1 + 1 / ε)) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : Real.exp (1 + 1 / ε) ≤ (Nat.ceil (Real.exp (1 + 1 / ε)) : ℝ) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp (1 + 1 / ε)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hlogn : 1 + 1 / ε < Real.log (n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hn_exp
    rwa [Real.log_exp] at this
  have hT : tameLoss (Nat.factorial n) < 0.7416 * (n : ℝ) := hT5.2.1 n (by omega)
  have hH : (n : ℝ) * (Real.log (n : ℝ) - 1) < Real.log (Nat.factorial n : ℝ) :=
    hT2.2.1 n (by omega)
  have hn_r : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1e8
  have hT20 : tameLoss (Nat.factorial n) + 20 < (n : ℝ) := by linarith
  have hεH : (n : ℝ) < ε * Real.log (Nat.factorial n : ℝ) := by
    have h1 : 1 / ε < Real.log (n : ℝ) - 1 := by linarith
    have h2 : (n : ℝ) * (1 / ε) < (n : ℝ) * (Real.log (n : ℝ) - 1) :=
      mul_lt_mul_of_pos_left h1 (by linarith)
    have h3 : (n : ℝ) * (1 / ε) < Real.log (Nat.factorial n : ℝ) := h2.trans hH
    have h4 := mul_lt_mul_of_pos_left h3 hε
    have h5 : ε * ((n : ℝ) * (1 / ε)) = (n : ℝ) := by field_simp [hε.ne']
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hexp_le : (Nat.factorial n : ℝ) ^ (-ε) ≤ Real.exp (-tameLoss (Nat.factorial n) - 20) := by
    rw [Real.rpow_def_of_pos hfac_pos]
    apply Real.exp_le_exp.mpr
    linarith
  have hQ_eq : QStar - 1 / 6 = 5 / 6 - Real.sqrt (5 / 8) := by
    rw [hT1.2.1.1]; ring
  have hchain := (hT12.2.1 n M hn1e8 hM).2
  have hrpow_split :
      (Nat.factorial n : ℝ) ^ (5 / 6 - Real.sqrt (5 / 8) - ε) =
      (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * (Nat.factorial n : ℝ) ^ (-ε) := by
    rw [← Real.rpow_add hfac_pos, hQ_eq, sub_eq_add_neg]
  rw [hrpow_split]
  exact (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hfac_pos.le _)).trans hchain

end BrocardFactorial
