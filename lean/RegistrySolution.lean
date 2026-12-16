/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import BrocardFactorial
import Mathlib.Tactic

/-!
# Solution Module for `BrocardFactorialTarget`

Complete proof of `BrocardFactorialTarget.brocard_problem_and_factorial_powers_theorems` from the
`BrocardFactorial` library (zero custom axioms, zero open proofs).
-/

@[expose] public section

namespace BrocardFactorialTarget

open scoped BigOperators

theorem brocard_problem_and_factorial_powers_theorems :
    let simplePrimeProd : ℕ → ℕ :=
      fun M => ∏ p ∈ M.primeFactors.filter (fun p => M.factorization p = 1), p
    let isPowerful : ℕ → Prop :=
      fun M => 1 ≤ M ∧ ∀ p : ℕ, Nat.Prime p → p ∣ M → 2 ≤ M.factorization p
    let isThreeFull : ℕ → Prop :=
      fun M => 1 ≤ M ∧ ∀ p : ℕ, Nat.Prime p → p ∣ M → 3 ≤ M.factorization p
    let chebyshevTheta : ℝ → ℝ :=
      fun x => ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, Real.log (p : ℝ)
    let tameLoss : ℕ → ℝ :=
      fun X => ∑ p ∈ X.primeFactors, max (0 : ℝ) (1 - (X.factorization p : ℝ) / 12) * Real.log (p : ℝ)
    let bStar : ℝ := 1 + Real.sqrt (5 / 8)
    let RStar : ℝ := 8 * bStar / 3 - 1 / bStar
    let QStar : ℝ := (2 - 2 / bStar) / RStar
    let RThree : ℝ := 7 / Real.sqrt 3
    let QThree : ℝ := (4 / Real.sqrt 3 * Real.sqrt (8 / 9) - 2 / Real.sqrt 3) / RThree
    let zeta12 : ℂ := Complex.exp (Real.pi * Complex.I / 6)
    let splitRatio24 : ℂ → Fin 24 → ℂ :=
      fun z i => if i.val < 12 then zeta12 ^ i.val * z else zeta12 ^ (i.val - 12) / star z
    let g0Val : ℕ → ℝ := fun p => if p = 2 ∨ p = 3 then 1 / 2 else 1
    let localDefect : ℕ → ℕ → ℝ :=
      fun p r => max (0 : ℝ) (g0Val p + ((Nat.factorization 12 p : ℕ) : ℝ) - (r : ℝ) / 12)
    let smallShiftSolutions : Finset (ℕ × ℤ × ℕ) :=
      {(1, -1, 0), (1, 3, 2), (1, 8, 3), (2, -2, 0), (2, -1, 1), (2, 2, 2), (2, 7, 3),
       (3, -6, 0), (3, -5, 1), (3, -2, 2), (3, 3, 3), (3, 10, 4), (4, -8, 4), (4, 1, 5),
       (5, 1, 11), (6, 9, 27), (7, 1, 71)}
    let isSquareModWitness : ℕ → ℤ → Prop :=
      fun p B => Nat.Prime p ∧ Odd p ∧ ∀ x : ℤ, (x ^ 2 : ℤ) % (p : ℤ) ≠ B % (p : ℤ)
    let isOddPowerModWitness : ℕ → ℕ → ℤ → Prop :=
      fun p ℓ B => Nat.Prime p ∧ Odd p ∧ 1 ≤ ℓ ∧ ℓ ∣ (p - 1) ∧
        B % (p : ℤ) ≠ 0 ∧ (B ^ ((p - 1) / ℓ)) % (p : ℤ) ≠ 1
    let bklnwBounds : Prop :=
      (∀ x : ℝ, 0 ≤ x → chebyshevTheta x ≤ (1 + 1.93378e-8) * x) ∧
      (∀ x : ℝ, 1 < x → x * (1 - 1.2323 / Real.log x) < chebyshevTheta x) ∧
      (∀ x : ℝ, 5000000 < x → x * (1 - 0.010236 / Real.log x) < chebyshevTheta x)
    let finiteSweepWitnesses : Prop :=
      (∀ (A : ℤ), 1 ≤ |A| → |A| ≤ 10 → ∀ n : ℕ, 35 ≤ n → n ≤ 100000000 →
        ∃ p : ℕ, isSquareModWitness p ((Nat.factorial n : ℤ) + A)) ∧
      (∀ (σ : ℤ), (σ = 1 ∨ σ = -1) → ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ ≤ 59 →
        ∀ n : ℕ, 35 ≤ n → n ≤ 100000 →
          ∃ p : ℕ, isOddPowerModWitness p ℓ ((Nat.factorial n : ℤ) + σ))
    let emwLocalData : (∀ (p : ℕ) [Fact p.Prime], Set ℂ_[p]) → ℝ → ℝ → ℝ → ℝ → Prop :=
      fun Z q W L Hfin =>
        ∃ (S : Finset ℕ) (C loss pole : ℕ → ℝ),
          (∀ p ∈ S, Nat.Prime p) ∧
          (∀ (p : ℕ) [Fact p.Prime],
            let containsDirs : Subfield ℂ_[p] → Prop := fun K =>
              (∀ y : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] y ∈ K) ∧ (∀ t : ℂ_[p], t ^ 12 = 1 → t ∈ K)
            let integralChart : Subfield ℂ_[p] → ℂ_[p] → ℂ_[p] → ℂ_[p] → ℂ_[p] → Prop :=
              fun K a b c d => a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ d ∈ K ∧
                ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1 ∧ ‖a * d - b * c‖ = 1
            let activeTest : ℂ_[p] → ℝ → ℝ → Prop := fun z Cp qv =>
              qv * Cp ≤ Cp - g0Val p ∧
              ∃ t : ℂ_[p], t ^ 12 = 1 ∧ ‖z - t‖ = (p : ℝ) ^ (-Cp) ∧
                (∀ s : ℂ_[p], s ^ 12 = 1 → ‖z - s‖ = (p : ℝ) ^ (-Cp) → s = t) ∧
                ∀ K : Subfield ℂ_[p], containsDirs K →
                  ∀ a b c d : ℂ_[p], integralChart K a b c d → c * t + d = 0 →
                    ‖a * z + b‖ = 1 ∧ (c * z + d) / (a * z + b) ∈ K ∧
                      ‖(c * z + d) / (a * z + b)‖ = (p : ℝ) ^ (-Cp)
            let bracketBound : ℂ_[p] → ℝ → Prop := fun u lp =>
              ∀ (A B : Type) [CommRing A] [CommRing B]
                (i : A →+* B) (θ : B →+* ℂ_[p]) (ξ : A) (G : A → ℝ),
                i ξ ^ 2 = 0 → θ (i ξ) = 0 →
                (∀ x : B, i ξ * x = 0 → θ x = 0) →
                (∀ x : A, θ (i x) = 0 → ∃ w : A, x = ξ * w) →
                (∀ x, ‖θ (i x)‖ ≤ 1) → (∀ x, ‖θ (i x)‖ ≤ G x) →
                (∀ x y, G (x - y) ≤ max (G x) (G y)) →
                (∀ x y, G (x * y) = G x * G y) →
                G ξ = (p : ℝ) ^ (-g0Val p) →
                ∀ (v b : B) (Za : A), θ v = u → v = i Za + i ξ * b → G Za = ‖u‖ →
                  (∀ (n : ℕ) (x : ℚ_[p]), u ^ n = algebraMap ℚ_[p] ℂ_[p] x →
                    ∃ a, v ^ n = i a ∧ G a = ‖x‖) →
                  ‖θ b‖ ≤ (p : ℝ) ^ lp
            let defectClosure : Subfield ℂ_[p] → ℝ → (ℂ_[p] → Prop) → Prop := fun K lp P =>
              (∀ u ∈ K, ‖u‖ ≤ 1 → P u) ∧
              (∀ u, ‖u‖ ≤ 1 → (∃ n : ℕ, 0 < n ∧ ∃ x : ℚ_[p], u ^ n = algebraMap ℚ_[p] ℂ_[p] x) →
                bracketBound u lp → P u) ∧
              (∀ u v, P u → P v → P (u + v)) ∧ (∀ u v, P u → P v → P (u * v)) ∧
              (∀ u, P u → ‖u‖ = 1 → P u⁻¹)
            let inactiveTest : ℂ_[p] → ℝ → Prop := fun z lp =>
              ∃ x y : ℂ_[p], ((x = z ∧ y = 1) ∨ (x = 1 ∧ y = z⁻¹)) ∧ max ‖x‖ ‖y‖ = 1 ∧
                ∀ K : Subfield ℂ_[p], containsDirs K →
                  ∀ a b c d : ℂ_[p], integralChart K a b c d →
                    let r := a * x + b * y
                    let s := c * x + d * y
                    max ‖r‖ ‖s‖ = 1 ∧
                    ∀ P, defectClosure K lp P →
                      (‖r‖ = 1 → ‖s / r‖ ≤ 1 ∧ P (s / r)) ∧
                      (‖s‖ = 1 → ‖r / s‖ ≤ 1 ∧ P (r / s))
            0 ≤ C p ∧ 0 ≤ loss p ∧ 0 ≤ pole p ∧
            (p ∉ S → C p = 0 ∧ loss p = 0 ∧ pole p = 0) ∧
            (0 < C p → loss p = 0) ∧
            ∀ z ∈ Z p, Real.log (max ‖z‖ 1) = pole p * Real.log p ∧
              (0 < C p → activeTest z (C p) q) ∧ (C p = 0 → inactiveTest z (loss p))) ∧
          W = ∑ p ∈ S, C p * Real.log p ∧
          L = ∑ p ∈ S, loss p * Real.log p ∧
          Hfin = ∑ p ∈ S, pole p * Real.log p
    let emwExternalInput : Prop :=
      ∀ (E : Type) [Field E] [CharZero E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
        (ζ z : E) (k : ℕ) (M : ℝ) (Z : ∀ (p : ℕ) [Fact p.Prime], Set ℂ_[p])
        (q W L Hfin b Θ : ℝ),
        IsPrimitiveRoot ζ 12 → 2 ≤ k → Module.finrank ℚ E = 2 * k → z ≠ 0 → 4 ≤ M →
        (∀ ι : E →+* ℂ, ‖ι z‖ = M⁻¹) →
        (∀ (p : ℕ) [Fact p.Prime] (ι : E →+* ℂ_[p]), ι z ∈ Z p) →
        emwLocalData Z q W L Hfin → 1 / 2 ≤ q → q ≤ 1 →
        ((b = Real.sqrt 3 ∧ Θ = -0.962) ∨ (b = bStar ∧ Θ = -0.9752)) →
        let R := 8 * b / 3 - 1 / b
        let B := Real.log (8 * b ^ 2 / 3)
        let t := (2 / Real.sqrt 3) * Real.sqrt (q * (2 - q))
        let J := (4 / Real.sqrt 3) * Real.sqrt (q * (2 - q)) - 2 / b
        let hsp := Hfin + (1 / 2) * Real.log (1 + M ^ (-2 : ℤ))
        R / 2 < (1 / 2) * W - t * (hsp + (1 / 2) * Real.log 2) →
        J * W - R * L ≤ R * (2 * hsp + Real.log ((k : ℝ) / 2) + B + Real.log 12 + 4 * Θ) +
          (4 / M) * (t * W)
    -- (1) Unconditional spectral constants, telescoping Legendre bound, small-n kernel
    --     classification (1 ≤ n ≤ 34), modular witness soundness, Galois frame, and local jets
    (((∀ M : ℕ, (isPowerful M ↔ 1 ≤ M ∧ simplePrimeProd M = 1) ∧
        simplePrimeProd M ∣ M ∧ 1 ≤ simplePrimeProd M ∧ (isThreeFull M → isPowerful M)) ∧
      QStar = 1 - Real.sqrt (5 / 8) ∧ (40 : ℝ) / 191 < QStar ∧ QStar < 21 / 100 ∧
      (49 : ℝ) / 240 < 1 - 1 / (6 * QStar) ∧ 1 / QStar < 191 / 40 ∧
      QThree = (4 * Real.sqrt (8 / 9) - 2) / 7 ∧ (43 : ℝ) / 500 < QThree - 1 / 6) ∧
     ((∀ n : ℕ, 1 ≤ n →
        tameLoss (Nat.factorial n) ≤ (11 : ℝ) / 12 * chebyshevTheta (n : ℝ) -
          (1 : ℝ) / 12 * ∑ r ∈ Finset.Icc (2 : ℕ) 12, chebyshevTheta ((n : ℝ) / (r : ℝ))) ∧
      (∀ n : ℕ, 2 ≤ n → (n : ℝ) * (Real.log (n : ℝ) - 1) < Real.log (Nat.factorial n : ℝ)) ∧
      (∑ r ∈ Finset.Icc (2 : ℕ) 12, ((r : ℝ)⁻¹)) = 58301 / 27720 ∧
      (∀ n : ℕ, 100 ≤ n →
        30 ≤ (Nat.factorial n).factorization 2 ∧ 18 ≤ (Nat.factorial n).factorization 3) ∧
      (∀ a n : ℕ, 2 ≤ a → 12 ≤ n → tameLoss (a ^ n) = 0)) ∧
     ((∀ (n u ℓ : ℕ) (σ : ℤ), 8 ≤ n → n < 100000 → 2 ≤ u → Nat.Prime ℓ → Odd ℓ →
        (σ = 1 ∨ σ = -1) → (u : ℤ) ^ ℓ = (Nat.factorial n : ℤ) + σ → ℓ ≤ 43) ∧
      (∀ (n m : ℕ), 4 ≤ n → (Nat.factorial n : ℤ) - 1 ≠ (m : ℤ) ^ 2) ∧
      (∀ (n : ℕ) (A m : ℤ), 5 ≤ n → 1 ≤ |A| → |A| ≤ 10 →
        (Nat.factorial n : ℤ) + A = m ^ 2 → A = 1 ∨ A = 4 ∨ A = 9) ∧
      (∀ (n : ℕ) (A : ℤ) (m : ℕ), 1 ≤ n → n ≤ 34 → 1 ≤ |A| → |A| ≤ 10 →
        ((Nat.factorial n : ℤ) + A = (m : ℤ) ^ 2 ↔ (n, A, m) ∈ smallShiftSolutions)) ∧
      (∀ (n m k : ℕ) (σ : ℤ), 1 ≤ n → n ≤ 34 → 2 ≤ m → 2 ≤ k → (σ = 1 ∨ σ = -1) →
        ((Nat.factorial n : ℤ) + σ = (m : ℤ) ^ k ↔
          σ = 1 ∧ ((n = 4 ∧ m = 5 ∧ k = 2) ∨ (n = 5 ∧ m = 11 ∧ k = 2) ∨ (n = 7 ∧ m = 71 ∧ k = 2))))) ∧
     ((∀ (p : ℕ) (B : ℤ), isSquareModWitness p B → ∀ m : ℤ, B ≠ m ^ 2) ∧
      (∀ (p : ℕ), Nat.Prime p → Odd p →
        ((Finset.range ((p - 1) / 2 + 1)).image (fun x => (x ^ 2) % p)).card = (p + 1) / 2) ∧
      (∀ (p ℓ : ℕ) (B : ℤ), isOddPowerModWitness p ℓ B → ∀ m : ℤ, B ≠ m ^ ℓ) ∧
      (∀ (B : ℤ) (m k : ℕ), 2 ≤ m → 2 ≤ k → B = (m : ℤ) ^ k →
        (∃ u : ℕ, 2 ≤ u ∧ B = (u : ℤ) ^ 2) ∨
        (∃ ℓ u : ℕ, Nat.Prime ℓ ∧ Odd ℓ ∧ 2 ≤ u ∧ B = (u : ℤ) ^ ℓ))) ∧
     ((∀ (D : ℝ) (z : ℂ), 1 < D → ‖z‖ = D ^ (-(1 : ℝ) / 12) → Function.Injective (splitRatio24 z)) ∧
      (∀ (M : ℝ) (z : ℂ), 0 < M → ‖z‖ = M⁻¹ →
        ((12 : ℂ)⁻¹ * ∑ i : Fin 24, (((‖splitRatio24 z i‖ ^ 2 / (‖splitRatio24 z i‖ ^ 2 + 1) : ℝ) : ℂ))) = 1 ∧
        ((12 : ℂ)⁻¹ * ∑ i : Fin 24, (((1 / (‖splitRatio24 z i‖ ^ 2 + 1) : ℝ) : ℂ))) = 1 ∧
        ((12 : ℂ)⁻¹ * ∑ i : Fin 24, splitRatio24 z i / (((‖splitRatio24 z i‖ ^ 2 + 1 : ℝ) : ℂ))) = 0) ∧
      (∀ p r : ℕ, Nat.Prime p → 3 < p → 12 ≤ r → localDefect p r = 0) ∧
      (∀ r : ℕ, 30 ≤ r → localDefect 2 r = 0) ∧ (∀ r : ℕ, 18 ≤ r → localDefect 3 r = 0) ∧
      (∀ (H D W : ℝ), 363 ≤ H → 1 ≤ D → H / 2 ≤ W →
        RStar / 2 < (1 : ℝ) / 2 * W - (2 / Real.sqrt 3) *
          (H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2) ∧
        RThree / 2 < (1 : ℝ) / 2 * W - (2 / Real.sqrt 3) *
          (H / 12 + (1 : ℝ) / 2 * Real.log (1 + D ^ (-(1 : ℝ) / 6)) + (1 : ℝ) / 2 * Real.log 2)))) ∧
    -- (2) In-Lean derivation of specialized SpectralCoverBounds from generic EMWExternalInput
    (emwExternalInput →
      (∀ n : ℕ, 100 ≤ n → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        QStar * (Real.log ((Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ)) -
            Real.log (simplePrimeProd (Int.toNat ((Nat.factorial n : ℤ) + σ)) : ℝ)) ≤
          Real.log (Nat.factorial n : ℝ) / 6 + tameLoss (Nat.factorial n) + 4) ∧
      (∀ n : ℕ, 100 ≤ n → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        isThreeFull (Int.toNat ((Nat.factorial n : ℤ) + σ)) →
        QThree * Real.log ((Int.toNat ((Nat.factorial n : ℤ) + σ) : ℝ)) ≤
          tameLoss (Nat.factorial n) + Real.log (Nat.factorial n : ℝ) / 6 + 4) ∧
      (∀ (X : ℕ) (A : ℤ), 2 ≤ X → 600 ≤ Real.log (X : ℝ) → A ≠ 0 → 0 < (X : ℤ) + A →
        Real.log (|A| : ℝ) ≤ Real.log (X : ℝ) / 10 →
        let g := Nat.gcd X A.natAbs
        let U := A.natAbs / g
        QStar * (Real.log (X : ℝ) - 2 * Real.log (g : ℝ) - 1 -
            Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ) - 4 * Real.log 6) ≤
          (Real.log (X : ℝ) - Real.log (g : ℝ)) / 6 + tameLoss X +
            Real.log (g : ℝ) / 12 + Real.log (U : ℝ) + 10)) ∧
    -- (3) Sweep-free analytic theorems: Thms. 1.3(2)-(3), 1.4(1)-(3), Props. 3.1-3.2, Cor. 3.3
    (bklnwBounds → emwExternalInput →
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
        isPowerful (Int.toNat ((Nat.factorial n : ℤ) + σ)) → n < 93000000) ∧
      (∀ n : ℕ, ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        isThreeFull (Int.toNat ((Nat.factorial n : ℤ) + σ)) → n < 100000) ∧
      (∀ (X : ℕ) (A : ℤ), 2 ≤ X → 600 ≤ Real.log (X : ℝ) → A ≠ 0 → 0 < (X : ℤ) + A →
        (QStar - 1 / 6) * Real.log (X : ℝ) - tameLoss X - 20 ≤
          Real.log (|A| : ℝ) + QStar * Real.log (simplePrimeProd (Int.toNat ((X : ℤ) + A)) : ℝ)) ∧
      (∀ (n M : ℕ), 100000000 ≤ n → isPowerful M →
        (Nat.factorial n : ℝ) ^ ((1 : ℝ) / 10000) <
          (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) ∧
        (Nat.factorial n : ℝ) ^ (QStar - 1 / 6) * Real.exp (-tameLoss (Nat.factorial n) - 20) ≤
          |((M : ℤ) - (Nat.factorial n : ℤ) : ℝ)|) ∧
      (∀ (n : ℕ) (A : ℤ), A ≠ 0 →
        (isPowerful (Int.natAbs ((Nat.factorial n : ℤ) + A)) ∨
          ∃ m k : ℕ, 2 ≤ k ∧ (Nat.factorial n : ℤ) + A = (m : ℤ) ^ k) →
        (n : ℝ) < max (100000000 : ℝ) (1000 * Real.log (|A| : ℝ))) ∧
      (∀ (a n : ℕ) (σ : ℤ), 2 ≤ a → 1000 ≤ n → (σ = 1 ∨ σ = -1) →
        0 < (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ∧
        (49 : ℝ) / 240 * (n : ℝ) * Real.log (a : ℝ) - 191 / 2 ≤
          Real.log (simplePrimeProd (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)) : ℝ) ∧
        ¬ isPowerful (Int.toNat (((a ^ n : ℕ) : ℤ) + σ)))) ∧
    -- (4) End-to-end resolution: Thm. 1.1 (Brocard), Thm. 1.2 (n! ± 1 = m^k), Thm. 1.4(4) (20 shifts)
    (bklnwBounds → emwExternalInput → finiteSweepWitnesses →
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (Nat.factorial n + 1 = m ^ 2 ↔
          (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71))) ∧
      (∀ n m k : ℕ, 1 ≤ n → 2 ≤ m → 2 ≤ k →
        (Nat.factorial n + 1 = m ^ k ↔
          (n = 4 ∧ m = 5 ∧ k = 2) ∨ (n = 5 ∧ m = 11 ∧ k = 2) ∨ (n = 7 ∧ m = 71 ∧ k = 2)) ∧
        (Nat.factorial n : ℤ) - 1 ≠ (m : ℤ) ^ k) ∧
      (∀ (n : ℕ) (A : ℤ) (m : ℕ), 1 ≤ n → 1 ≤ |A| → |A| ≤ 10 →
        ((Nat.factorial n : ℤ) + A = (m : ℤ) ^ 2 ↔ (n, A, m) ∈ smallShiftSolutions))) := by
  intro simplePrimeProd isPowerful isThreeFull chebyshevTheta tameLoss bStar RStar QStar RThree
    QThree zeta12 splitRatio24 g0Val localDefect smallShiftSolutions isSquareModWitness
    isOddPowerModWitness bklnwBounds finiteSweepWitnesses emwLocalData emwExternalInput
  have toEMW : emwExternalInput → BrocardFactorial.EMWExternalInput := by
    intro hEMW
    dsimp only [BrocardFactorial.EMWExternalInput]
    intro E _ _ _ _ ζ z k M Z q W L Hfin b Θ hζ hk hdim hz hM harch hZ hLoc hq1 hq2 hb hstab
    refine hEMW E ζ z k M Z q W L Hfin b Θ hζ hk hdim hz hM harch hZ ?_ hq1 hq2 hb hstab
    rcases hLoc with ⟨S, C, loss, pole, hSp, hP, hW, hL, hH⟩
    refine ⟨S, C, loss, pole, hSp, fun p _ => ?_, hW, hL, hH⟩
    obtain ⟨hC0, hL0, hP0, hnot, hpos, hZp⟩ := hP p
    refine ⟨hC0, hL0, hP0, hnot, hpos, fun z' hz' => ?_⟩
    obtain ⟨hpole, hact, hinact⟩ := hZp z' hz'
    refine ⟨hpole, hact, fun hCz => ?_⟩
    obtain ⟨x, y, hxy, hmax, hK⟩ := hinact hCz
    refine ⟨x, y, hxy, hmax, fun K hdir a b c d hchart => ?_⟩
    obtain ⟨hrmax, hPcl⟩ := hK K hdir a b c d hchart
    refine ⟨hrmax, fun P hcl => hPcl P ⟨hcl.1, fun u hu hpow hBB => hcl.2.1 u hu hpow ?_,
      hcl.2.2.1, hcl.2.2.2.1, hcl.2.2.2.2⟩⟩
    intro A B _ _ i θ ξ G hsq hev hann hgen hint hcon hsub hmul hpar v b' Za hθv hv hGZ hlift
    exact hBB A B ⟨i, θ, ξ, G, hsq, hev, hann, hgen, hint, hcon, hsub, hmul, hpar⟩ v b' Za hθv hv hGZ hlift
  have hT1 := BrocardFactorial.target1_spectral_constants_and_simple_primes
  have hT2 := BrocardFactorial.target2_telescoping_legendre_and_factorial_log
  have hT3 := BrocardFactorial.target3_higher_power_two_adic_and_small_n_exact
  have hT4 := BrocardFactorial.target4_modular_witness_soundness_and_qr_card
  have hT6 := BrocardFactorial.target6_galois_orbit_frame_and_split_height
  have hT7 := BrocardFactorial.target7_local_defect_and_stability_margin
  have hT8 := BrocardFactorial.target8_universal_gap_reduction_and_erdos_936
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ⟨hT1.1, hT1.2.1.1, hT1.2.1.2.1, hT1.2.1.2.2.1, hT1.2.1.2.2.2.2.1, hT1.2.1.2.2.2.2.2,
      hT1.2.2.1.1, hT1.2.2.1.2.1⟩
  · exact ⟨hT2.1, hT2.2.1, hT2.2.2.1.1, hT2.2.2.2.1, hT2.2.2.2.2.2⟩
  · exact hT3
  · exact ⟨hT4.1, fun p hp hodd => (hT4.2.1 p hp hodd).1, hT4.2.2.1, hT4.2.2.2⟩
  · exact ⟨hT6.2.1, hT6.2.2.1, hT7.1.1, hT7.1.2.1, hT7.1.2.2.1, hT7.2.2.1⟩
  · intro hEMW
    exact BrocardFactorial.target11_derive_spectral_cover_bounds (toEMW hEMW)
  · intro hBKLNW hEMW
    have hE := toEMW hEMW
    have hT5 := BrocardFactorial.target5_thm13_and_prop51_explicit_cutoffs hBKLNW hE
    have hT12 := BrocardFactorial.target12_theorem14_universal_gap_and_full_cutoff hBKLNW hE
    refine ⟨hT5.2.1, hT5.2.2.1, hT5.2.2.2.1, hT5.2.2.2.2.1, hT5.2.2.2.2.2,
      hT12.1, hT12.2.1, hT12.2.2, ?_⟩
    intro a n σ ha hn hσ
    have han2 : 2 ≤ a ^ n :=
      le_trans ha (le_trans (pow_one a).symm.le (Nat.pow_le_pow_right (by omega) (by omega)))
    have h600 : 600 ≤ Real.log ((a ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      have h1000 : 600 < 1000 * Real.log 2 := hT1.2.2.2.2.2.2.2
      have hloga : Real.log 2 ≤ Real.log (a : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast ha)
      have hn' : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul : (1000 : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log (a : ℝ) :=
        mul_le_mul hn' hloga (Real.log_pos (by norm_num)).le (by linarith)
      linarith
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hpos : 0 < ((a ^ n : ℕ) : ℤ) + σ := by rcases hσ with rfl | rfl <;> omega
    exact hT8.2.2 a n σ ha hn hσ (hT12.1 (a ^ n) σ han2 h600 hσ_ne hpos)
  · intro hBKLNW hEMW hSweep
    have hT10 := BrocardFactorial.target10_brocard_generalized_powers_and_shift_classification
      hBKLNW (toEMW hEMW) hSweep
    exact ⟨hT10.1, hT10.2.1, hT10.2.2.2⟩

end BrocardFactorialTarget
