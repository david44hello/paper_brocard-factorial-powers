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

/-!
# Frozen Statement Challenge for `BrocardFactorial`

Exact theorem statements (`theorem ... := by sorry`) for all 14 headline targets
checked by Lake Comparator (`comparator.json`) for
*Brocard's (1876) Problem Solved: Only Three Solutions Exist*.

- **Targets 1–4, 6–9, and 13** are standalone unconditional Lean 4 + Mathlib theorems (strictly
  `[propext, Classical.choice, Quot.sound]`; Targets 8–9 are standalone implications taking the
  stated intermediate paper estimates as explicit premises).
- **Target 11** derives this paper's specialized `SpectralCoverBounds` (Props. 2.4, 3.1, 3.2)
  inside Lean from strictly printed `[OAI26emw]` (`EMW.EMWPrintedInput`) via `EMW.Assembly`,
  `CoverFieldTower`, and `LocalJetAndDefects`.
- **Targets 5, 10, 12, and 14** prove the headline reductions (Theorems 1.1, 1.2, 1.3(2)–(3),
  1.4(1)–(4), Prop. 3.1) given strictly external inputs: `BKLNWBounds chebyshevTheta` (`[BKLNW21]`),
  `EMW.EMWPrintedInput` (strictly printed `[OAI26emw]` local period rings and placewise spectral
  inequality `(15.6)`), and (for Target 10 only)
  `FiniteSweepWitnesses 35 100000000 35 100000` (Section 4 deterministic modular verifier). -/

@[expose] public section

namespace BrocardFactorial

open scoped BigOperators

/-! ### Target 1 — Exact Spectral Constants and Simple Prime Factor Algebra (Unconditional) -/

/-- **Target 1 (v4 Sec. 1 Eq. (1.2), Lem. A.2 Eq. (A.6), Prop. 3.1 Eq. (A.9), Prop. 3.2/Cor. 3.3 constants — Unconditional):**
1. `IsPowerful M ↔ 1 ≤ M ∧ simplePrimeProd M = 1`, `simplePrimeProd M ∣ M`, `1 ≤ simplePrimeProd M`,
   and `IsThreeFull M → IsPowerful M`;
2. Exact closed form `QStar = 1 - √(5/8)` and rational bounds `40/191 < QStar < 21/100`,
   `49/1146 < QStar - 1/6`, `49/240 < 1 - 1/(6 QStar)`, `1/QStar < 191/40`;
3. Exact closed form `QThree = (4 √(8/9) - 2)/7` and bounds `43/500 < QThree - 1/6`, `QThree < 1`;
4. Exact spectral constant ceilings for Prop. 3.2 & Cor. 3.3: `2 QStar - 1/12 < 1`,
   `10 + QStar(1 + 4 log 6) < 20`, `20 / QStar < 191/2`, `0 < (49/240) * 1000 * log 2 - 191/2`,
   and `600 < 1000 * log 2`. -/
theorem target1_spectral_constants_and_simple_primes :
    (∀ M : ℕ, (IsPowerful M ↔ 1 ≤ M ∧ simplePrimeProd M = 1) ∧
      simplePrimeProd M ∣ M ∧ 1 ≤ simplePrimeProd M ∧ (IsThreeFull M → IsPowerful M)) ∧
    (QStar = 1 - Real.sqrt (5 / 8) ∧
      (40 : ℝ) / 191 < QStar ∧ QStar < 21 / 100 ∧
      (49 : ℝ) / 1146 < QStar - 1 / 6 ∧
      (49 : ℝ) / 240 < 1 - 1 / (6 * QStar) ∧
      1 / QStar < 191 / 40) ∧
    (QThree = (4 * Real.sqrt (8 / 9) - 2) / 7 ∧
      (43 : ℝ) / 500 < QThree - 1 / 6 ∧ QThree < 1) ∧
    (2 * QStar - 1 / 12 < 1 ∧
      10 + QStar * (1 + 4 * Real.log 6) < 20 ∧
      20 / QStar < 191 / 2 ∧
      0 < (49 : ℝ) / 240 * 1000 * Real.log 2 - 191 / 2 ∧
      600 < 1000 * Real.log 2) := by
  sorry

/-! ### Target 2 — Telescoping Legendre Bound, Factorial Log, and Wild Valuations (Unconditional) -/

/-- **Target 2 (Theorem 1.3(1) / Lemma 4.3 Eq. (4.6), Eq. (4.8), Lemma 3.1, Cor. 6.2 — Unconditional):**
1. Exact telescoping Legendre upper bound `T(n) ≤ (11/12) θ(n) - (1/12) ∑_{r=2}^{12} θ(n/r)` (Eq. 1.5 / 4.6);
2. Factorial logarithm lower bound `n(log n - 1) < log(n!)` for all `n ≥ 2` (Eq. 4.8);
3. Exact harmonic sum `∑_{r=2}^{12} 1/r = 58301 / 27720 > 2.1032106` (Section 4.2);
4. Wild-prime Legendre lower bounds: `v₂(n!) ≥ 30` and `v₃(n!) ≥ 18` for `n ≥ 100` (Lemma 3.1),
   and `n ≤ 2 * v₂(n!)` for `n ≥ 8` (v4 Sec. 3.1);
5. Zero tame loss for high powers `T_{a^n} = 0` for `a ≥ 2, n ≥ 12` (Corollary 6.2). -/
theorem target2_telescoping_legendre_and_factorial_log :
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
    (∀ a n : ℕ, 2 ≤ a → 12 ≤ n → tameLoss (a ^ n) = 0) := by
  sorry

/-! ### Target 3 — 2-Adic Exponent Bound and Exact Kernel Classification for `1 ≤ n ≤ 34` (Unconditional) -/

/-- **Target 3 (Sec. 5 Eqs. (5.4)–(5.5), Sec. 6 Remark, Sec. 7.3 — Unconditional, Kernel-Checked):**
1. 2-adic odd-prime exponent bound `ℓ ≤ 43` whenever `8 ≤ n < 10^5` and `u^ℓ = n! ± 1` (`u ≥ 2`);
2. `n! - 1 ≠ m²` for all `n ≥ 4` and `m : ℕ` (`n! - 1 ≡ 3 mod 4`);
3. Mod-24 and mod-5 filter: for `n ≥ 5` and `1 ≤ |A| ≤ 10`, `n! + A = m²` forces `A ∈ {1, 4, 9}`;
4. Exact kernel classification for `1 ≤ n ≤ 34` across all `20` shifts `1 ≤ |A| ≤ 10`:
   `n! + A = m² ↔ (n, A, m) ∈ smallShiftSolutions` (exact `17` triples, including `0, 1` roots);
5. Exact kernel classification for `1 ≤ n ≤ 34`, `m ≥ 2`, `k ≥ 2`, `σ ∈ {1, -1}`:
   `n! + σ = m^k` iff `σ = 1` and `(n, m, k) ∈ {(4,5,2), (5,11,2), (7,71,2)}`. -/
theorem target3_higher_power_two_adic_and_small_n_exact :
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
          (n = 7 ∧ m = 71 ∧ k = 2))))) := by
  sorry

/-! ### Target 4 — Modular Prime-Witness Soundness and Quadratic-Residue Cardinality (Unconditional) -/

/-- **Target 4 (v4 Section 4 Eqs. (4.1)–(4.2) — Unconditional):**
1. Square modular witness soundness: `IsSquareModWitness p B → ∀ m : ℤ, B ≠ m²`;
2. Exact QR bitset equivalence and popcount cardinality `|Q_p| = (p + 1) / 2` for every odd prime `p` (Eq. 7.2);
3. Odd-power Fermat witness soundness: `IsOddPowerModWitness p ℓ B → ∀ m : ℤ, B ≠ m^ℓ` (Eq. 7.1);
4. Power reduction: every `m^k` (`m ≥ 2, k ≥ 2`) is either a square `u²` (`u ≥ 2`) or an odd prime
   power `u^ℓ` (`u ≥ 2`, `ℓ` odd prime). -/
theorem target4_modular_witness_soundness_and_qr_card :
    (∀ (p : ℕ) (B : ℤ), IsSquareModWitness p B → ∀ m : ℤ, B ≠ m ^ 2) ∧
    (∀ (p : ℕ), Nat.Prime p → Odd p →
      ((Finset.range ((p - 1) / 2 + 1)).image (fun x => (x ^ 2) % p)).card = (p + 1) / 2 ∧
      (∀ B : ℤ, (∃ x : ℤ, (x ^ 2 : ℤ) % (p : ℤ) = B % (p : ℤ)) ↔
        IsQuadResidueMod p (Int.toNat (B % (p : ℤ))))) ∧
    (∀ (p ℓ : ℕ) (B : ℤ), IsOddPowerModWitness p ℓ B → ∀ m : ℤ, B ≠ m ^ ℓ) ∧
    (∀ (B : ℤ) (m k : ℕ), 2 ≤ m → 2 ≤ k → B = (m : ℤ) ^ k →
      (∃ u : ℕ, 2 ≤ u ∧ B = (u : ℤ) ^ 2) ∨
      (∃ ℓ u : ℕ, Nat.Prime ℓ ∧ Odd ℓ ∧ 2 ≤ u ∧ B = (u : ℤ) ^ ℓ)) := by
  sorry

/-! ### Target 5 — Quantitative Cutoffs for Theorem 1.3 and Proposition 3.1 (Given `[BKLNW21]` & `[OAI26emw]`) -/

/-- **Target 5 (Lemma 2.1(1), Lemma 2.5, Theorem 1.3(2)–(3), Prop. 3.1 — Reduction):**
Given `hBKLNW : BKLNWBounds chebyshevTheta` and `hEMW : EMW.EMWPrintedInput`:
1. Lemma 2.1(1): every `n ≥ 100` admits a prime `p ∈ (n/2, n]` with `p > 3` and `v_p(n!) = 1`
   (in particular `¬ IsPowerful (Nat.factorial n)`);
2. Lemma 4.3 / v1.04 Lemma 3.5: `tameLoss (Nat.factorial n) < 0.7416 * n` for every `n ≥ 61000000`;
3. Theorem 1.3(2) Eqs. (1.6)–(1.7): explicit one-sign lower bound on `log P(n! + σ)` for `n ≥ 100`
   and strict positivity for `n ≥ 93000000`;
4. Theorem 1.3(3) & Prop. 3.1 cutoffs: powerful `n! + σ` forces `n < 93000000` (`< 10^8`);
   3-full `n! + σ` forces `n < 100000`. -/
theorem target5_thm13_and_prop51_explicit_cutoffs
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
  sorry

/-! ### Target 6 — Galois Orbit Split Ratios, Identity Frame `H_fr = I₂`, and Split Height (Unconditional) -/

/-- **Target 6 (Sec. 2.1–2.2 Eqs. (2.4), (2.7), Lemma 2.1(3), Prop. 2.2 — Unconditional):**
1. Primitive 12th root of unity identities: `ζ₁₂^12 = 1`, `ζ₁₂^6 = -1`, `ζ₁₂^3 = I`,
   `‖ζ₁₂‖ = 1`, `ζ₁₂⁻¹ - ζ₁₂ = -I` (unimodularity `det P₀ = -I`), and complex-conjugation
   row-swap symmetry `star (t + 1) = t⁻¹ (t + 1)` and `star (ζ₁₂ t + ζ₁₂⁻¹) = t⁻¹ (ζ₁₂ t + ζ₁₂⁻¹)`
   for every unit-modulus `t : ℂ`;
2. Distinctness of all `24` Galois-orbit split ratios `splitRatio24 z` whenever `‖z‖ = D^{-1/12}` (`D > 1`);
3. Exact `2 × 2` Hermitian identity frame matrix `H_fr = I₂` (diagonal sums `= 1`, off-diagonal `= 0`)
   for the `24` split ratios at reciprocal radii `M⁻¹` and `M` (`M > 0`);
4. Exact split height identity `(1/12) ∑_{p ∣ D} v_p(D) log p + (1/2) log(1 + D^{-1/6}) = (log D)/12 + (1/2) log(1 + D^{-1/6})`
   for every `D ≥ 1`. -/
theorem target6_galois_orbit_frame_and_split_height :
    (zeta12 ^ 12 = 1 ∧ zeta12 ^ 6 = -1 ∧ zeta12 ^ 3 = Complex.I ∧ ‖zeta12‖ = 1 ∧
      zeta12⁻¹ - zeta12 = -Complex.I ∧
      ∀ t : ℂ, ‖t‖ = 1 →
        star (t + 1) = t⁻¹ * (t + 1) ∧
        star (zeta12 * t + zeta12⁻¹) = t⁻¹ * (zeta12 * t + zeta12⁻¹)) ∧
    (∀ (D : ℝ) (z : ℂ), 1 < D → ‖z‖ = D ^ (-(1 : ℝ) / 12) →
      Function.Injective (splitRatio24 z)) ∧
    (∀ (M : ℝ) (z : ℂ), 0 < M → ‖z‖ = M⁻¹ →
      ((12 : ℂ)⁻¹ * ∑ i : Fin 24,
        (((‖splitRatio24 z i‖ ^ 2 / (‖splitRatio24 z i‖ ^ 2 + 1) : ℝ) : ℂ))) = 1 ∧
      ((12 : ℂ)⁻¹ * ∑ i : Fin 24,
        (((1 / (‖splitRatio24 z i‖ ^ 2 + 1) : ℝ) : ℂ))) = 1 ∧
      ((12 : ℂ)⁻¹ * ∑ i : Fin 24,
        splitRatio24 z i / (((‖splitRatio24 z i‖ ^ 2 + 1 : ℝ) : ℂ))) = 0) ∧
    (∀ D : ℕ, 1 ≤ D →
      (1 : ℝ) / 12 * ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * Real.log (p : ℝ) +
          (1 : ℝ) / 2 * Real.log (1 + (D : ℝ) ^ (-(1 : ℝ) / 6)) =
        Real.log (D : ℝ) / 12 + (1 : ℝ) / 2 * Real.log (1 + (D : ℝ) ^ (-(1 : ℝ) / 6))) := by
  sorry

/-! ### Target 7 — Local Jet Defects, Stability Margin, and Archimedean Ceilings (Unconditional) -/

/-- **Target 7 (v4 Sec. 2.1, Lem. 2.3, Lems. A.1–A.2, Props. 2.4/3.1/3.2 constants — Unconditional):**
1. Local jet-defect cases (Lemma 2.3): `Δ_p(r) = 0` for `(p > 3, r ≥ 12)`, `(p = 2, r ≥ 30)`,
   `(p = 3, r ≥ 18)`, and `Δ_p(r) = 1 - r/12` for `(p > 3, 1 ≤ r ≤ 11)`;
2. Wild-prime combined inactive bound `(5/2) log 2 + (3/2) log 3 < 4` (App. B Step 3);
3. Stability margin `ρ > RStar / 2` and `ρ > RThree / 2` for `H ≥ 363`, `D ≥ 1`, `W ≥ H/2` (Lemma A.1);
4. Archimedean constant ceilings `< 4` for Prop. 2.4 (Eq. 2.12) and Prop. 3.1 (Eq. A.10). -/
theorem target7_local_defect_and_stability_margin :
    ((∀ p r : ℕ, Nat.Prime p → 3 < p → 12 ≤ r → localDefect p r = 0) ∧
      (∀ r : ℕ, 30 ≤ r → localDefect 2 r = 0) ∧
      (∀ r : ℕ, 18 ≤ r → localDefect 3 r = 0) ∧
      (∀ p r : ℕ, Nat.Prime p → 3 < p → 1 ≤ r → r ≤ 11 →
        localDefect p r = 1 - (r : ℝ) / 12)) ∧
    ((5 : ℝ) / 2 * Real.log 2 + (3 : ℝ) / 2 * Real.log 3 < 4) ∧
    (∀ (H D W : ℝ), 363 ≤ H → 1 ≤ D → H / 2 ≤ W →
      RStar / 2 < (1 : ℝ) / 2 * W - (2 / Real.sqrt 3) *
        (H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2) ∧
      RThree / 2 < (1 : ℝ) / 2 * W - (2 / Real.sqrt 3) *
        (H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2)) ∧
    (Real.log (1 + (100 : ℝ) ^ (-10 : ℤ)) + 2 * Real.log 12 +
        Real.log (8 * bStar ^ 2 / 3) + 4 * (-0.9752 : ℝ) < 4 ∧
      Real.log (1 + (100 : ℝ) ^ (-10 : ℤ)) + 2 * Real.log 12 +
        Real.log 8 + 4 * (-0.962 : ℝ) < 4) := by
  sorry

/-! ### Target 8 — Universal Gap Algebraic Closure and Erdős #936 `a^n ± 1` (Unconditional) -/

/-- **Target 8 (v4 Proposition 3.2 algebraic closure, App. B Step 3 prime-loss inequality, Corollary 3.3 — Standalone Implications):**
1. App. B Step 3 inactive prime-loss bound for `p > 3` dividing `DU = (X/g) U` with `Coprime D U`;
2. Prop. 3.2 algebraic closure: for any `X ≥ 2` (`log X ≥ 600`) and nonzero `A` (`X + A > 0`),
   the combined Step-4 bound (6.6)+(6.8) (in the `log |A| ≤ log X / 10` regime) implies the
   universal gap inequality `log |A| + QStar log P(X + A) ≥ (QStar - 1/6) log X - T_X - 20` (Eq. 6.1 / 1.8);
3. Corollary 6.2 / Theorem 1.4(3): for any `a ≥ 2`, `n ≥ 1000`, `σ ∈ {1, -1}`, Eq. (6.1) at
   `(X, A) = (a^n, σ)` implies `0 < (49/240) n log a - 191/2 ≤ log P(a^n + σ)` (hence `¬ IsPowerful (a^n + σ)`). -/
theorem target8_universal_gap_reduction_and_erdos_936 :
    (∀ (p X g U : ℕ), Nat.Prime p → 3 < p → 1 ≤ X → 1 ≤ g → g ∣ X → 1 ≤ U →
      Nat.Coprime (X / g) U → p ∣ (X / g) * U →
      let r := Int.natAbs (((X / g).factorization p : ℤ) - (U.factorization p : ℤ))
      max (0 : ℝ) (1 - (r : ℝ) / 12) ≤
        (if p ∣ X then max (0 : ℝ) (1 - (X.factorization p : ℝ) / 12) else 0) +
        (g.factorization p : ℝ) / 12 + (U.factorization p : ℝ)) ∧
    (∀ (X : ℕ) (A : ℤ), 2 ≤ X → 600 ≤ Real.log (X : ℝ) → A ≠ 0 → 0 < (X : ℤ) + A →
      (Real.log (|A| : ℝ) ≤ Real.log (X : ℝ) / 10 →
        let g := Nat.gcd X A.natAbs
        let U := A.natAbs / g
        QStar * (Real.log (X : ℝ) - 2 * Real.log (g : ℝ) - 1 -
            Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ) - 4 * Real.log 6) ≤
          (Real.log (X : ℝ) - Real.log (g : ℝ)) / 6 + tameLoss X +
            Real.log (g : ℝ) / 12 + Real.log (U : ℝ) + 10) →
      (QStar - 1 / 6) * Real.log (X : ℝ) - tameLoss X - 20 ≤
        Real.log (|A| : ℝ) + QStar * Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ)) ∧
    (∀ (a n : ℕ) (σ : ℤ), 2 ≤ a → 1000 ≤ n → (σ = 1 ∨ σ = -1) →
      ((QStar - 1 / 6) * Real.log ((a ^ n : ℕ) : ℝ) - tameLoss (a ^ n) - 20 ≤
        Real.log (|σ| : ℝ) +
          QStar * Real.log (simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) : ℝ)) →
      0 < (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ∧
      (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ≤
        Real.log (simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) : ℝ) ∧
      ¬ IsPowerful (Int.toNat (((a ^ n : ℕ) : ℤ) + σ))) := by
  sorry

/-! ### Target 9 — Power-Scale Gap Around `n!` and Uniform Logarithmic Cutoff (Standalone Implications) -/

/-- **Target 9 (Theorem 1.4(2) Eqs. (1.9)–(1.10) and small-shift cutoff — Standalone Implications):**
1. Power-scale gap chain (Eq. 1.9): for `n ≥ 10^8` and powerful `M`, given `T(n) < 0.7416 n`,
   `¬ IsPowerful n!`, and Eq. (6.1) at `(n!, M - n!)`, we have the chain
   `(n!)^{1/10000} < (n!)^{Q* - 1/6} exp(-T(n) - 20) ≤ |M - n!|`;
2. Uniform logarithmic cutoff (Eq. 1.10): under the same hypotheses, whenever `A ≠ 0` and either
   `IsPowerful |n! + A|` or `n! + A = m^k` (`m ≥ 0, k ≥ 2`), `(n : ℝ) < max 10^8 (1000 log |A|)`;
3. Small-shift cutoff: `1 ≤ |A| ≤ 10 → 1000 log |A| < 10^8`. -/
theorem target9_power_scale_gap_and_log_cutoff :
    (∀ (n M : ℕ), 100000000 ≤ n → IsPowerful M →
      tameLoss (Nat.factorial n) < 0.7416 * (n : ℝ) →
      ¬ IsPowerful (Nat.factorial n) →
      ((QStar - 1 / 6) * Real.log (Nat.factorial n : ℝ) - tameLoss (Nat.factorial n) - 20 ≤
        Real.log (|(M : ℤ) - (Nat.factorial n : ℤ)| : ℝ) +
          QStar * Real.log (simplePrimeProd M : ℝ)) →
      (Nat.factorial n : ℝ) ^ ((1 : ℝ) / 10000) <
        (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) ∧
      (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) ≤
        |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)|) ∧
    (∀ (n : ℕ) (A : ℤ), A ≠ 0 →
      (100000000 ≤ n → tameLoss (Nat.factorial n) < 0.7416 * (n : ℝ)) →
      (100000000 ≤ n → ¬ IsPowerful (Nat.factorial n)) →
      (100000000 ≤ n → 0 < (Nat.factorial n : ℤ) + A →
        (QStar - 1 / 6) * Real.log (Nat.factorial n : ℝ) - tameLoss (Nat.factorial n) - 20 ≤
          Real.log (|A| : ℝ) +
            QStar * Real.log (simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + A)) : ℝ)) →
      (IsPowerful (Int.natAbs ((Nat.factorial n : ℤ) + A)) ∨
        ∃ m k : ℕ, 2 ≤ k ∧ (Nat.factorial n : ℤ) + A = (m : ℤ) ^ k) →
      (n : ℝ) < max (100000000 : ℝ) (1000 * Real.log (|A| : ℝ))) ∧
    (∀ A : ℤ, 1 ≤ |A| → |A| ≤ 10 → 1000 * Real.log (|A| : ℝ) < (100000000 : ℝ)) := by
  sorry

/-! ### Target 10 — Headline Assembly: Brocard's Problem, `n! ± 1 = m^k`, Erdős #936, and All 20 Shifts -/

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
theorem target10_brocard_generalized_powers_and_shift_classification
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
  sorry

/-! ### Target 11 — Derivation of `SpectralCoverBounds` from Strictly Printed `[OAI26emw]` Input -/

/-- **Target 11 (Sections 2–3, Props. 2.4, 3.1, 3.2 spectral step — Reduction from `[OAI26emw]`):**
Derives all three clauses of `SpectralCoverBounds (fun M => Real.log (simplePrimeProd M : ℝ)) tameLoss`
inside Lean from `EMW.EMWPrintedInput` (strictly printed `[OAI26emw]`) via `EMW.Assembly`,
`CoverFieldTower`, `LocalJetAndDefects`, and unconditional targets (`target1`, `target7`). -/
theorem target11_derive_spectral_cover_bounds
    (hEMW : EMW.EMWPrintedInput) :
    SpectralCoverBounds (fun M => Real.log (simplePrimeProd M : ℝ)) tameLoss := by
  sorry

/-! ### Target 12 — Full Theorem 1.4(1) Universal Gap and Theorem 1.4(2) Chain & Cutoff -/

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
theorem target12_theorem14_universal_gap_and_full_cutoff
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
  sorry

/-! ### Target 13 — Theorem 1.2 Base-Case Addendum (`m ∈ {0, 1}`, Unconditional) -/

/-- **Target 13 (Theorem 1.2 base-case addendum for `m ∈ {0, 1}` — Unconditional):**
For every `n ≥ 1`, `m ∈ {0, 1}`, and `k ≥ 2`, `n! + 1 ≠ m^k`, and `n! - 1 = m^k` holds
if and only if `(n, m) = (1, 0)` (`1! - 1 = 0^k`) or `(n, m) = (2, 1)` (`2! - 1 = 1^k`). -/
theorem target13_theorem12_base_cases_zero_one :
    ∀ (n m k : ℕ), 1 ≤ n → m ≤ 1 → 2 ≤ k →
      Nat.factorial n + 1 ≠ m ^ k ∧
      ((Nat.factorial n : ℤ) - 1 = (m : ℤ) ^ k ↔ (n = 1 ∧ m = 0) ∨ (n = 2 ∧ m = 1)) := by
  sorry

/-! ### Target 14 — Theorem 1.4(2) Asymptotic Powerful Gap Exponent -/

/-- **Target 14 (Theorem 1.4(2) asymptotic exponent — Reduction without Finite Sweep):**
Given `hBKLNW : BKLNWBounds chebyshevTheta` and `hEMW : EMW.EMWPrintedInput`, as `n → ∞`,
every powerful integer `M` lies at distance at least `(n!)^{5/6 - √(5/8) - o(1)}` from `n!`. -/
theorem target14_theorem14_asymptotic_powerful_gap
    (hBKLNW : BKLNWBounds chebyshevTheta)
    (hEMW : EMW.EMWPrintedInput) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ M : ℕ, IsPowerful M →
      (Nat.factorial n : ℝ) ^ (5 / 6 - Real.sqrt (5 / 8) - ε) ≤
        |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)| := by
  sorry

end BrocardFactorial
