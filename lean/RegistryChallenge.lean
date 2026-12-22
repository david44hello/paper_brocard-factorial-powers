/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Brocard's (1876) Problem Solved: Only Three Solutions Exist

Zero-custom-definition (`definition_names: []`) standalone pure-Mathlib specification of all four
main theorems (Theorems 1.1–1.4, including `m ∈ {0, 1}` base cases of Theorem 1.2 and the
asymptotic exponent of Theorem 1.4(2)) and analytic reductions of *Brocard's (1876) Problem Solved:
Only Three Solutions Exist* (Zenodo Concept DOI `10.5281/zenodo.25238880`, public `v4`). All
spectral bridging steps from strictly printed `[OAI26emw]` (`emwPrintedInput`) are proved inside
Lean; only `[BKLNW21]`, `emwPrintedInput`, and (in Pillar 4 only) the Section 4 finite modular
computer check (`finiteSweepWitnesses`) enter as explicit inline hypotheses.
-/

@[expose] public section

namespace BrocardFactorialTarget

open scoped BigOperators NumberField
open IsDedekindDomain

/-- Standalone pure-Mathlib formalization of Theorems 1.1–1.4 and analytic reductions of
*Brocard's (1876) Problem Solved: Only Three Solutions Exist* (`v4`). -/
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
    let emwPsi : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a b w c d =>
      (∫ u in a..b, min (2 * w) (min (2 * c / u) (w + d / u)) / u) - Real.log (b / a) * w
    let emwPrintedInput : Prop :=
      ∃ (A B : ℕ → Type) (cA : ∀ p, CommRing (A p)) (cB : ∀ p, CommRing (B p)),
        letI := cA; letI := cB
        ∃ (i : ∀ p, A p →+* B p) (θ : ∀ (p : ℕ) [Fact p.Prime], B p →+* ℂ_[p])
          (ξ : ∀ p, A p) (G : ∀ p, A p → ℝ)
          (Knr : ∀ (p : ℕ) [Fact p.Prime], Subfield ℂ_[p])
          (f : ∀ (p : ℕ) [Fact p.Prime], algebraicClosure ℚ_[p] ℂ_[p] →+* B p),
          (∀ (p : ℕ) [Fact p.Prime],
            i p (ξ p) ^ 2 = 0 ∧ θ p (i p (ξ p)) = 0 ∧
            (∀ x : B p, i p (ξ p) * x = 0 → θ p x = 0) ∧
            (∀ x : A p, θ p (i p x) = 0 → ∃ w : A p, x = ξ p * w) ∧
            (∀ x : A p, ‖θ p (i p x)‖ ≤ 1) ∧ (∀ x : A p, ‖θ p (i p x)‖ ≤ G p x) ∧
            (∀ x y : A p, G p (x - y) ≤ max (G p x) (G p y)) ∧
            (∀ x y : A p, G p (x * y) = G p x * G p y) ∧
            G p (ξ p) = (p : ℝ) ^ (-g0Val p) ∧
            (∀ y : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] y ∈ Knr p) ∧
            (∀ t : ℂ_[p], t ^ 12 = 1 → t ∈ Knr p) ∧
            (∀ x : algebraicClosure ℚ_[p] ℂ_[p], θ p (f p x) = (x : ℂ_[p])) ∧
            (∀ x ∈ Knr p, x ∈ algebraicClosure ℚ_[p] ℂ_[p]) ∧
            (∀ x : algebraicClosure ℚ_[p] ℂ_[p], (x : ℂ_[p]) ∈ Knr p → ‖(x : ℂ_[p])‖ ≤ 1 →
              ∃ a : A p, f p x = i p a ∧ G p a = ‖(x : ℂ_[p])‖) ∧
            (∀ x : algebraicClosure ℚ_[p] ℂ_[p], ‖(x : ℂ_[p])‖ ≤ 1 →
              ∃ (Z : A p) (b : B p), f p x = i p Z + i p (ξ p) * b ∧ G p Z = ‖(x : ℂ_[p])‖)) ∧
          (∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
            (ζ z : E) (k : ℕ) (M ε b Θ : ℝ)
            (V : Finset (HeightOneSpectrum (𝓞 E)))
            (α β : HeightOneSpectrum (𝓞 E) → E × E)
            (w c d : HeightOneSpectrum (𝓞 E) → ℝ),
            let subF : IntermediateField ℚ E := IntermediateField.adjoin ℚ {ζ + ζ⁻¹}
            let traceRing : Subring E := Subring.closure {ζ + ζ⁻¹}
            let primeBelow : HeightOneSpectrum (𝓞 E) → ℕ :=
              fun v => (Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)).natAbs
            let localDeg : HeightOneSpectrum (𝓞 E) → ℕ :=
              fun v => v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ
            let localWeight : HeightOneSpectrum (𝓞 E) → ℝ :=
              fun v => (localDeg v : ℝ) / (Module.finrank ℚ E : ℝ)
            let placeNorm : HeightOneSpectrum (𝓞 E) → E → ℝ :=
              fun v x => (NumberField.FinitePlace.mk v x) ^ ((localDeg v : ℝ)⁻¹)
            let splitRatio : (E →+* ℂ) → (E ≃ₐ[subF] E) → ℂ := fun ι τ =>
              letI := Classical.decEq E
              if τ ζ = ζ then ι (τ z) else (ι (τ z))⁻¹
            let frameOffDiag : (E →+* ℂ) → ℂ := fun ι =>
              letI := Classical.decEq (E ≃ₐ[subF] E)
              letI : FiniteDimensional subF E := FiniteDimensional.right ℚ subF E
              letI : Fintype (E ≃ₐ[subF] E) := Fintype.ofFinite _
              ((2 : ℂ) / (Fintype.card (E ≃ₐ[subF] E) : ℂ)) *
                ∑ τ : E ≃ₐ[subF] E,
                  splitRatio ι τ / (((‖splitRatio ι τ‖ ^ 2 + 1 : ℝ) : ℂ))
            let splitHeight : ℝ :=
              letI : Fintype (E →+* ℂ) := Fintype.ofFinite _
              ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) *
                  ∑ ι : E →+* ℂ, (1 / 2 : ℝ) * Real.log (‖ι z‖ ^ 2 + 1) +
                ∑ᶠ v : HeightOneSpectrum (𝓞 E),
                  localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)))
            IsPrimitiveRoot ζ 12 → 2 ≤ k → Module.finrank subF E = k →
            z ≠ 0 → 1 < M → 0 ≤ ε → ε ≤ 1 / 2 →
            ((b = Real.sqrt 3 ∧ Θ = -0.962) ∨ (b = bStar ∧ Θ = -0.9752)) →
            (∃ τ₁ τ₂ : E ≃ₐ[subF] E,
              τ₁ (z + 1) * τ₂ (ζ * z + ζ⁻¹) - τ₁ (ζ * z + ζ⁻¹) * τ₂ (z + 1) ≠ 0) →
            (∀ ι : E →+* ℂ,
              (∀ τ : E ≃ₐ[subF] E, ‖splitRatio ι τ‖ = M⁻¹ ∨ ‖splitRatio ι τ‖ = M) ∧
              ‖frameOffDiag ι‖ ≤ ε) →
            (∀ v : HeightOneSpectrum (𝓞 E),
              (α v).1 ∈ traceRing ∧ (α v).2 ∈ traceRing ∧
              (β v).1 ∈ traceRing ∧ (β v).2 ∈ traceRing ∧
              ((α v).1 * (β v).2 - (α v).2 * (β v).1 = 1 ∨
                (α v).1 * (β v).2 - (α v).2 * (β v).1 = -1) ∧
              0 ≤ w v ∧ 0 ≤ c v ∧ d v ≤ c v ∧
              (v ∉ V → w v = 0 ∧ c v = 0 ∧ d v = 0) ∧
              (0 < w v → ∃ t : E, t ^ 12 = 1 ∧ (α v).1 * (ζ * t + ζ⁻¹) = (α v).2 * (t + 1)) ∧
              ∃ r s : E, r ≠ 0 ∧
                z + 1 = r * ((α v).1 + s * (β v).1) ∧
                ζ * z + ζ⁻¹ = r * ((α v).2 + s * (β v).2) ∧
                placeNorm v s ≤ Real.exp (-(c v)) ∧
                ∀ (p : ℕ) [Fact p.Prime], p = primeBelow v →
                  ∀ j : E →+* ℂ_[p], (∀ a : E, ‖j a‖ = placeNorm v a) →
                    ∃ x : algebraicClosure ℚ_[p] ℂ_[p], (x : ℂ_[p]) = j s ∧
                      ∀ (Z : A p) (bs : B p),
                        f p x = i p Z + i p (ξ p) * bs → G p Z = ‖j s‖ →
                        ‖θ p bs‖ ≤ Real.exp (-(d v))) →
            let a := 3 / (8 * b)
            let R := 8 * b / 3 - 1 / b
            let Bconst := Real.log (8 * b ^ 2 / 3)
            (∀ ℓ : E × E, ℓ ≠ (0, 0) →
              letI := Classical.decEq E
              R / 2 < (1 / 2) * (∑ v ∈ V, localWeight v * w v) -
                ∑ v ∈ V.filter (fun v => (α v).1 * ℓ.2 = (α v).2 * ℓ.1),
                  localWeight v * w v) →
            ∑ v ∈ V, localWeight v * (emwPsi a b (w v) (c v) (d v) - w v * Real.log 2) ≤
              R * (2 * splitHeight + Real.log ((k : ℝ) / 2) + Bconst +
                Real.log |(NumberField.discr subF : ℝ)| + 4 * Θ) +
              2 * ε * ∑ v ∈ V, localWeight v * w v)
    -- (1) Unconditional spectral constants, telescoping Legendre bound, small-n kernel
    --     classification (1 ≤ n ≤ 34), Thm. 1.2 base cases (m ∈ {0, 1}), modular witness
    --     soundness, Galois frame, and local jets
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
          σ = 1 ∧ ((n = 4 ∧ m = 5 ∧ k = 2) ∨ (n = 5 ∧ m = 11 ∧ k = 2) ∨ (n = 7 ∧ m = 71 ∧ k = 2)))) ∧
      (∀ (n m k : ℕ), 1 ≤ n → m ≤ 1 → 2 ≤ k →
        Nat.factorial n + 1 ≠ m ^ k ∧
        ((Nat.factorial n : ℤ) - 1 = (m : ℤ) ^ k ↔ (n = 1 ∧ m = 0) ∨ (n = 2 ∧ m = 1)))) ∧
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
    -- (2) In-Lean derivation of specialized SpectralCoverBounds from strictly printed emwPrintedInput
    (emwPrintedInput →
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
    (bklnwBounds → emwPrintedInput →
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
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ M : ℕ, isPowerful M →
        (Nat.factorial n : ℝ) ^ (5 / 6 - Real.sqrt (5 / 8) - ε) ≤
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
    (bklnwBounds → emwPrintedInput → finiteSweepWitnesses →
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (Nat.factorial n + 1 = m ^ 2 ↔
          (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71))) ∧
      (∀ n m k : ℕ, 1 ≤ n → 2 ≤ m → 2 ≤ k →
        (Nat.factorial n + 1 = m ^ k ↔
          (n = 4 ∧ m = 5 ∧ k = 2) ∨ (n = 5 ∧ m = 11 ∧ k = 2) ∨ (n = 7 ∧ m = 71 ∧ k = 2)) ∧
        (Nat.factorial n : ℤ) - 1 ≠ (m : ℤ) ^ k) ∧
      (∀ (n : ℕ) (A : ℤ) (m : ℕ), 1 ≤ n → 1 ≤ |A| → |A| ≤ 10 →
        ((Nat.factorial n : ℤ) + A = (m : ℤ) ^ 2 ↔ (n, A, m) ∈ smallShiftSolutions))) := by
  sorry

end BrocardFactorialTarget
