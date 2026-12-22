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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Core Definitions and Parameterized Predicates for Brocard's Problem and Factorial Powers

Shared vocabulary for *Brocard's (1876) Problem Solved: Only Three Solutions Exist* (`v4`).

## Scope Discipline
- **Targets 1–4, 6–9, and 13** are standalone unconditional Lean 4 + Mathlib theorems (strictly
  `[propext, Classical.choice, Quot.sound]`; Target 13 uses only `[propext, Quot.sound]`):
  - Target 1 (Sec. 1, Lem. A.2, Prop. 3.1, Prop. 3.2/Cor. 3.3 constants): `IsPowerful` vs.
    `simplePrimeProd = 1`, exact closed forms `QStar = 1 - √(5/8) > 40/191`, `QStar - 1/6 > 49/1146`,
    `QThree - 1/6 > 43/500`, and all rational/logarithmic constant inequalities.
  - Target 2 (Thm. 1.3(1), Lem. 2.5, Lem. 2.3, Cor. 3.3): exact telescoping Legendre bound
    `T(n) ≤ (11/12) θ(n) - (1/12) ∑_{r=2}^{12} θ(n/r)`, `log(n!) > n(log n - 1)`, exact
    harmonic sum `58301/27720`, wild-prime bounds `v₂(n!) ≥ 30` and `v₃(n!) ≥ 18` (`n ≥ 100`),
    `n ≤ 2 v₂(n!)` (`n ≥ 8`), and `T_{a^n} = 0` (`a ≥ 2`, `n ≥ 12`).
  - Target 3 (Sec. 3.1, Prop. 4.1(1), Sec. 4): 2-adic odd-prime exponent bound `ℓ ≤ 43`
    (`8 ≤ n < 10^5`), `n! - 1 ≠ m²` (`n ≥ 4`), mod-24/mod-5 shift filter leaving `A ∈ {1, 4, 9}`,
    and exact kernel-checked classification of `1 ≤ n ≤ 34` across all `20` shifts `1 ≤ |A| ≤ 10`
    (`17` triples) and all higher powers `n! ± 1 = m^k` (`k ≥ 2`, `m ≥ 2`).
  - Target 4 (Sec. 4 Eqs. 4.1–4.2): unconditional soundness of modular square witnesses and
    Fermat odd-power witnesses, exact QR set characterization and cardinality `(p + 1) / 2`,
    and power reduction `m^k` (`m, k ≥ 2`) to square or odd prime power.
  - Target 6 (Sec. 2.1–2.2, Lem. 2.1(3), Prop. 2.2): unimodularity and conjugation symmetry of
    `P₀`, distinctness of the `24` explicit split ratios, exact `2 × 2` Hermitian identity frame
    `H_fr = I₂`, and exact scalar split-height identity `h_sp = H/12 + (1/2) log(1 + D^{-1/6})`
    (full Galois field tower, degree `24` for `E_cover D 1 σ` under a simple prime `p > 3`, and
    `Gal(E/F)` frame dichotomy are proved in `CoverFieldTower.lean` and `CoverConjugateFrame.lean`).
  - Target 7 (Sec. 2.1, Lem. 2.3, Lems. A.1–A.2, Prop. 3.1 constants): numerical local jet-defect
    case analysis (including `p = 2, 3`), wild-prime inactive bound `< 4`, numerical
    stability-margin lower bounds exceeding `R*/2` and `R₃/2` (`H ≥ 363`, `D ≥ 1`, `W ≥ H/2`;
    giving stability together with the line-concentration bound in `EMW/WedgeStability.lean`), and
    archimedean constant ceilings `< 4` (full `p`-adic Hensel contact, first-order
    square-zero derivative bounds, explicit `ℤ[√3]` flag bases, and `Lemma 15.12` transfer from
    ring/lift data are proved in `ActiveContact`, `FirstOrder`, `LocalJetAndDefects`,
    `PlacewiseFlags`, `IntegralFlags`, and `JetTransfer`).
  - Target 8 (Prop. 3.2 algebraic closure, App. B Step 3 prime-loss decomposition, Cor. 3.3):
    standalone implications deriving the universal gap inequality (3.3) from the combined Step-4
    spectral bound (B.5)+(B.7), the inactive prime-loss inequality for `p > 3` dividing `DU`, and
    Corollary 3.3 (`a^n ± 1` chain `0 < (49/240) n log a - 191/2 ≤ log P(a^n ± 1)` and
    `¬ IsPowerful (a^n ± 1)` for integers `a ≥ 2` and `n ≥ 1000`, for both signs).
  - Target 9 (Theorem 1.4(2) Eqs. 1.12–1.13): standalone implications deriving the power-scale
    gap chain `(n!)^{1/10000} < (n!)^{Q*-1/6} exp(-T(n)-20) ≤ |M - n!|`, uniform logarithmic
    cutoff `n < max(10^8, 1000 log |A|)`, and `1000 log |A| < 10^8` for `1 ≤ |A| ≤ 10`.
  - Target 13 (Theorem 1.2 base cases): unconditional classification of `n! ± 1 = m^k` for
    `n ≥ 1`, `m ∈ {0, 1}`, and `k ≥ 2`.
- **Target 11** derives `EMWExternalInput` (via `EMW.emwExternalInput_of_printed_emw` in
  `EMW/Assembly.lean`) and proves all three clauses of
  `SpectralCoverBounds (fun M => Real.log (simplePrimeProd M : ℝ)) tameLoss` inside Lean from
  `EMW.EMWPrintedInput` (`EMW/Defs.lean`), via `CoverFieldTower` and `LocalJetAndDefects`.
- **Targets 5, 12, and 14** are sweep-free quantitative reductions (Theorems 1.3(2)–(3), 1.4(1)–(2)
  including the asymptotic exponent `5/6 - √(5/8) - ε`, Props. 3.1–3.2) taking only two cited
  external inputs:
  1. `BKLNWBounds chebyshevTheta` (`[BKLNW21, Cor. 2.1 & Table 15]`: upper bound for `x ≥ 0` and
     lower bounds for real `x > 1`, `x > 5·10^6`);
  2. `EMW.EMWPrintedInput` (`EMW/Defs.lean`, existence of prime-indexed commutative rings,
     subfields, and lifts satisfying the displayed laws together with the placewise spectral
     height inequality eq. `(15.6)`, whose intended external realization is `[OAI26emw]`
     Lemma 2.7, Def. 2.8, §15.4, Theorem 3.5, Def. 3.6, Lemma 15.9).
- **Target 10** adds the Section 4 finite modular computer check
  `FiniteSweepWitnesses 35 100000000 35 100000` (used ONLY in Target 10; checked separately by
  `checks/brocard_cert_167.c`) to deduce Theorems 1.1, 1.2 (`m ≥ 2`), 1.4(2)–(4) (note that
  Theorem 1.4(3) / Erdős `#936` inside `BrocardAssembly.lean` does not use `FiniteSweepWitnesses`).
  Small-range / synthetic instances witnessing the three parameterized predicates in `Core.lean`
  are verified in `BrocardFactorial/ConsistencyWitnesses.lean` (none establishes
  `EMW.EMWPrintedInput`).
-/

namespace BrocardFactorial

@[expose] public section

noncomputable section

open scoped BigOperators

/-! ### 1. Simple Prime Factors, Powerful Numbers, Chebyshev `θ`, and Tame Loss `T_X` -/

/-- Product of simple prime divisors `P(M) = ∏_{p ‖ M} p` (Eq. 1.2; empty product `= 1`). -/
public def simplePrimeProd (M : ℕ) : ℕ :=
  ∏ p ∈ M.primeFactors.filter (fun p => M.factorization p = 1), p

/-- Positive powerful (`2`-full) integer predicate (`M ≥ 1` and `v_p(M) ≥ 2` for every `p ∣ M`). -/
public def IsPowerful (M : ℕ) : Prop :=
  1 ≤ M ∧ ∀ p : ℕ, Nat.Prime p → p ∣ M → 2 ≤ M.factorization p

/-- Positive `3`-full integer predicate (`M ≥ 1` and `v_p(M) ≥ 3` for every `p ∣ M`). -/
public def IsThreeFull (M : ℕ) : Prop :=
  1 ≤ M ∧ ∀ p : ℕ, Nat.Prime p → p ∣ M → 3 ≤ M.factorization p

/-- Chebyshev's first prime-counting function `θ(x) = ∑_{p ≤ x} log p`. -/
public def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, Real.log (p : ℝ)

/-- Tame pole loss `T_X = ∑_{p ∣ X} max(0, 1 - v_p(X) / 12) log p` (Eq. 1.3). -/
public def tameLoss (X : ℕ) : ℝ :=
  ∑ p ∈ X.primeFactors, max (0 : ℝ) (1 - (X.factorization p : ℝ) / 12) * Real.log (p : ℝ)

/-- Logarithmic weight of the powerful part `W(N) = log N - log P(N)` (Section 3.2). -/
public def powerfulLogWeight (N : ℕ) : ℝ :=
  Real.log (N : ℝ) - Real.log (simplePrimeProd N : ℝ)

/-! ### 2. Spectral Interval Constants (Sections 4.1 and 5) -/

/-- Second quadratic interval endpoint `b* = 1 + √(5/8)` (Eq. 4.1). -/
public def bStar : ℝ :=
  1 + Real.sqrt (5 / 8)

/-- Spectral denominator `R* = 8 b* / 3 - 1 / b*` (Eq. 4.1). -/
public def RStar : ℝ :=
  8 * bStar / 3 - 1 / bStar

/-- Active-place spectral numerator `J₂(b*) = 2 - 2 / b*` (Eq. 4.2). -/
public def J2Star : ℝ :=
  2 - 2 / bStar

/-- Spectral constant `Q* = J₂(b*) / R*` (Lemma 4.1, Eq. 4.3). -/
public def QStar : ℝ :=
  J2Star / RStar

/-- First quadratic interval denominator `R₃ = 7 / √3` for `b = √3` (Eq. 5.1). -/
public def RThree : ℝ :=
  7 / Real.sqrt 3

/-- Active-place numerator `J₃(√3) = (4/√3) √(8/9) - 2/√3` (Prop. 3.1, Eq. A.9). -/
public def J3Three : ℝ :=
  4 / Real.sqrt 3 * Real.sqrt (8 / 9) - 2 / Real.sqrt 3

/-- Spectral constant `Q₃ = J₃(√3) / R₃` for `3`-full values (Eq. 5.2). -/
public def QThree : ℝ :=
  J3Three / RThree

/-! ### 3. Section 2–3 Algebraic Geometry & Local Jet-Defect Vocabulary -/

/-- Primitive 12th root of unity `ζ₁₂ = exp(π i / 6)` (Eq. 2.2). -/
public def zeta12 : ℂ :=
  Complex.exp (Real.pi * Complex.I / 6)

/-- The `24` explicit split ratios `ζ₁₂^j z` and `ζ₁₂^j / z̄` (describing the full Galois orbit
of `[L(z)]` in the degree-`24` construction, Lemma 2.1(3)). -/
public def splitRatio24 (z : ℂ) (i : Fin 24) : ℂ :=
  if i.val < 12 then zeta12 ^ i.val * z else zeta12 ^ (i.val - 12) / star z

/-- Uniformizer normalized valuation `g₀(p) = 1/2` for `p ∈ {2, 3}` and `1` for `p > 3` (Eq. 3.1). -/
public def g0Val (p : ℕ) : ℝ :=
  if p = 2 ∨ p = 3 then 1 / 2 else 1

/-- Local pole jet defect `Δ_p(r) = max(0, g₀(p) + v_p(12) - r / 12)` (Eq. 3.6). -/
public def localDefect (p r : ℕ) : ℝ :=
  max (0 : ℝ) (g0Val p + ((Nat.factorization 12 p : ℕ) : ℝ) - (r : ℝ) / 12)

/-! ### 4. Section 4 Modular Witness Predicates and Exact Small-Shift Table -/

/-- Quadratic residue predicate `r mod p ∈ Q_p = {x² mod p : 0 ≤ x ≤ (p - 1) / 2}` (Eq. 7.2). -/
public def IsQuadResidueMod (p r : ℕ) : Prop :=
  ∃ x : ℕ, x ≤ (p - 1) / 2 ∧ (x ^ 2) % p = r % p

/-- Deterministic prime witness that integer `B` is not a square modulo odd prime `p`. -/
public def IsSquareModWitness (p : ℕ) (B : ℤ) : Prop :=
  Nat.Prime p ∧ Odd p ∧ ∀ x : ℤ, (x ^ 2 : ℤ) % (p : ℤ) ≠ B % (p : ℤ)

/-- Deterministic Fermat prime witness that integer `B` is not an `ℓ`-th power modulo `p` (Eq. 7.1). -/
public def IsOddPowerModWitness (p ℓ : ℕ) (B : ℤ) : Prop :=
  Nat.Prime p ∧ Odd p ∧ 1 ≤ ℓ ∧ ℓ ∣ (p - 1) ∧
    B % (p : ℤ) ≠ 0 ∧ (B ^ ((p - 1) / ℓ)) % (p : ℤ) ≠ 1

/-- Exact set of all `17` triples `(n, A, m)` (`n ≥ 1`, `1 ≤ |A| ≤ 10`, `m ≥ 0`) with `n! + A = m²` (Eq. 1.12). -/
public def smallShiftSolutions : Finset (ℕ × ℤ × ℕ) :=
  {(1, -1, 0), (1, 3, 2), (1, 8, 3), (2, -2, 0), (2, -1, 1), (2, 2, 2), (2, 7, 3),
   (3, -6, 0), (3, -5, 1), (3, -2, 2), (3, 3, 3), (3, 10, 4), (4, -8, 4), (4, 1, 5),
   (5, 1, 11), (6, 9, 27), (7, 1, 71)}

/-! ### 5. Explicit Parameterized External-Input Predicates -/

/-- Explicit Chebyshev bounds of `[BKLNW21, Cor. 2.1 & Table 15]` (applied to real arguments `x`).
Parameterized by `θ : ℝ → ℝ`; instantiated at `chebyshevTheta` in Targets 5, 10, 12, and 14. -/
public def BKLNWBounds (θ : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → θ x ≤ (1 + 1.93378e-8) * x) ∧
  (∀ x : ℝ, 1 < x → x * (1 - 1.2323 / Real.log x) < θ x) ∧
  (∀ x : ℝ, 5000000 < x → x * (1 - 0.010236 / Real.log x) < θ x)

/-- Specialized post-EMW spectral inequalities (Prop. 2.4 Eq. 2.12, the `+4` consequence
`Q₃ log N ≤ T(n) + H/6 + 4` of Prop. 3.1 Eq. A.10, and combined Prop. 3.2 Eqs. B.5 + B.7) for
the twelfth-root cover `z^{12} = -σ U / D` (realized via the splitting field `E / F` over
`F = ℚ(√3)` containing `K = ℚ(ζ₁₂)` in `CoverFieldTower.lean`, with `2 ≤ [E : F] ≤ 24` in
general and `[E : K] = 12`, `[E : F] = 24` when `U = 1` and `D` has a simple prime divisor
`p > 3`). Parameterized by `(P_log, T_fn)`; proved inside Lean at
`(fun M => Real.log (simplePrimeProd M : ℝ), tameLoss)` from `EMW.EMWPrintedInput` via
`EMW.Assembly` in `target11_derive_spectral_cover_bounds`. -/
public def SpectralCoverBounds (P_log T_fn : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 100 ≤ n → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    QStar * (Real.log ((Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ)) -
        P_log (Int.toNat ((Nat.factorial n : ℤ) + σ))) ≤
      Real.log (Nat.factorial n : ℝ) / 6 + T_fn (Nat.factorial n) + 4) ∧
  (∀ n : ℕ, 100 ≤ n → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    IsThreeFull (Int.toNat ((Nat.factorial n : ℤ) + σ)) →
    QThree * Real.log ((Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ)) ≤
      T_fn (Nat.factorial n) + Real.log (Nat.factorial n : ℝ) / 6 + 4) ∧
  (∀ (X : ℕ) (A : ℤ), 2 ≤ X → 600 ≤ Real.log (X : ℝ) → A ≠ 0 → 0 < (X : ℤ) + A →
    Real.log (|A| : ℝ) ≤ Real.log (X : ℝ) / 10 →
    let g := Nat.gcd X A.natAbs
    let U := A.natAbs / g
    QStar * (Real.log (X : ℝ) - 2 * Real.log (g : ℝ) - 1 -
        P_log (Int.toNat ((X : ℤ) + A)) - 4 * Real.log 6) ≤
      (Real.log (X : ℝ) - Real.log (g : ℝ)) / 6 + T_fn X +
        Real.log (g : ℝ) / 12 + Real.log (U : ℝ) + 10)

/-- Inclusive modular prime-witness existence predicate for squares on `[sqLo, sqHi]` across all
`20` shifts `1 ≤ |A| ≤ 10`, and for odd prime powers `3 ≤ ℓ ≤ 59` on `[powLo, powHi]` (`±1`).
Instantiated at `(35, 100000000, 35, 100000)` in Target 10 only (matching Section 4). -/
public def FiniteSweepWitnesses (sqLo sqHi powLo powHi : ℕ) : Prop :=
  (∀ (A : ℤ), 1 ≤ |A| → |A| ≤ 10 → ∀ n : ℕ, sqLo ≤ n → n ≤ sqHi →
    ∃ p : ℕ, IsSquareModWitness p ((Nat.factorial n : ℤ) + A)) ∧
  (∀ (σ : ℤ), (σ = 1 ∨ σ = -1) → ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ ≤ 59 →
    ∀ n : ℕ, powLo ≤ n → n ≤ powHi →
      ∃ p : ℕ, IsOddPowerModWitness p ℓ ((Nat.factorial n : ℤ) + σ))

end

end

end BrocardFactorial
