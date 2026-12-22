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
public import BrocardFactorial.JetTransfer
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Definitions and Printed `[OAI26emw]` Input Statement

Defines the concrete number-field objects appearing in `[OAI26emw]` (pp. 10–17 & 160–166):
- Base subfields `subF E ζ = ℚ(ζ + ζ⁻¹)` (`≅ ℚ(√3)`) and `subK E ζ = ℚ(ζ)` inside a finite
  Galois extension `E / ℚ` containing a primitive `12`-th root of unity `ζ`;
- Finite places `v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)`,
  rational prime `primeBelow v`, local degree `localDeg v = e_v * f_v`, normalized weight
  `localWeight v = (e_v * f_v) / [E : ℚ]`, and normalized absolute value `placeNorm v`
  (satisfying `placeNorm v p = p⁻¹`);
- Conjugate split ratios `splitRatio`, Hermitian frame off-diagonal entry `frameOffDiag`,
  split height `splitHeight` (`[OAI26emw, Definition 15.7]`), and local spectral score `emwPsi`
  (`[OAI26emw, Definition 3.4]`);
- `EMWPrintedInput`: states the existence of prime-indexed commutative rings, subfields, and lifts
  at each prime `p` satisfying the displayed algebraic, evaluation, containment, and lift laws
  together with the placewise spectral height inequality (`Theorem 3.5`, `Def. 3.6`, `Lemma 15.9`,
  eq. `(15.6)`) for those same data. The intended external realization of the local packages is the
  canonical period-ring and unramified-compositum construction of `[OAI26emw]` (`Lemma 2.7`,
  `Def. 2.8`, `§15.4`, unpublished preprint, not peer-reviewed).
-/

@[expose] public section

namespace BrocardFactorial
namespace EMW

noncomputable section

open scoped BigOperators NumberField
open IsDedekindDomain

/-! ### 1. Subfields `F = ℚ(ζ + ζ⁻¹)` and `K = ℚ(ζ)` -/

/-- The subfield `F = ℚ(ζ + ζ⁻¹) ⊆ E` (quadratic and isomorphic to `ℚ(√3)` when `ζ` is a primitive `12`-th root of unity, as in `EMW/FieldSetup.lean`). -/
def subF (E : Type) [Field E] [CharZero E] (ζ : E) : IntermediateField ℚ E :=
  IntermediateField.adjoin ℚ {ζ + ζ⁻¹}

/-- The subfield `K = ℚ(ζ) ⊆ E` (cyclotomic and isomorphic to `ℚ(ζ₁₂)` when `ζ` is a primitive `12`-th root of unity, as in `EMW/FieldSetup.lean`). -/
def subK (E : Type) [Field E] [CharZero E] (ζ : E) : IntermediateField ℚ E :=
  IntermediateField.adjoin ℚ {ζ}

/-- The row vector `L(z) = (z + 1, ζ z + ζ⁻¹) ∈ E²` in `[OAI26emw, §15.2]`. -/
def rowL {E : Type} [Field E] (ζ z : E) : E × E :=
  (z + 1, ζ * z + ζ⁻¹)

/-! ### 2. Finite Places, Normalized Degrees, and Normalized Absolute Values -/

/-- The rational prime `p` below a finite place `v` of `E`. -/
def primeBelow {E : Type} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) : ℕ :=
  (Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)).natAbs

/-- The local degree `e_v * f_v = [E_v : ℚ_p]` at a finite place `v` of `E`. -/
def localDeg {E : Type} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) : ℕ :=
  v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ

/-- The normalized local degree weight `n_v = [E_v : ℚ_p] / [E : ℚ]` (`[OAI26emw, Def. 2.10]`). -/
def localWeight {E : Type} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) : ℝ :=
  (localDeg v : ℝ) / (Module.finrank ℚ E : ℝ)

/-- The absolute value `|·|_v` on `E` normalized so that `|p|_v = p⁻¹` (`[OAI26emw, p. 14]`). -/
def placeNorm {E : Type} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (x : E) : ℝ :=
  (NumberField.FinitePlace.mk v x) ^ ((localDeg v : ℝ)⁻¹)

/-! ### 3. Conjugate Split Ratios, Hermitian Frame, Split Height, and Spectral Score -/

/-- The split ratio `t_τ` of `ι(τ(L(z)))` relative to `P₀(ι(ζ))` (`[OAI26emw, Def. 15.5]`). -/
def splitRatio {E : Type} [Field E] [CharZero E] (ζ z : E) (ι : E →+* ℂ)
    (τ : E ≃ₐ[subF E ζ] E) : ℂ :=
  letI := Classical.decEq E
  if τ ζ = ζ then ι (τ z) else (ι (τ z))⁻¹

/-- The off-diagonal entry of the Hermitian frame matrix `H_fr` (`[OAI26emw, Lemma 15.9]`). -/
def frameOffDiag {E : Type} [Field E] [CharZero E] [FiniteDimensional ℚ E]
    (ζ z : E) (ι : E →+* ℂ) : ℂ :=
  letI := Classical.decEq (E ≃ₐ[subF E ζ] E)
  letI : FiniteDimensional (subF E ζ) E := FiniteDimensional.right ℚ (subF E ζ) E
  letI : Fintype (E ≃ₐ[subF E ζ] E) := Fintype.ofFinite _
  ((2 : ℂ) / (Fintype.card (E ≃ₐ[subF E ζ] E) : ℂ)) *
    ∑ τ : E ≃ₐ[subF E ζ] E,
      splitRatio ζ z ι τ / (((‖splitRatio ζ z ι τ‖ ^ 2 + 1 : ℝ) : ℂ))

/-- The split height `h_sp([L(z)])` (`[OAI26emw, Definition 15.7]`), summed over all complex
embeddings and all finite places of `E`. -/
def splitHeight (E : Type) [Field E] [NumberField E] (ζ z : E) : ℝ :=
  letI : Fintype (E →+* ℂ) := Fintype.ofFinite _
  ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) *
      ∑ ι : E →+* ℂ, (1 / 2 : ℝ) * Real.log (‖ι z‖ ^ 2 + 1) +
    ∑ᶠ v : HeightOneSpectrum (𝓞 E),
      localWeight v * Real.log (max (placeNorm v (z + 1)) (placeNorm v (ζ * z + ζ⁻¹)))

/-- Local spectral score `Ψ_v` on frequency interval `[a, b]` (`[OAI26emw, Definition 3.4]`). -/
def emwPsi (a b w c d : ℝ) : ℝ :=
  (∫ u in a..b, min (2 * w) (min (2 * c / u) (w + d / u)) / u) - Real.log (b / a) * w

/-! ### 4. Printed `[OAI26emw]` External Input -/

/-- Prime-indexed package of commutative rings, subfield, and lifts at prime `p` bundling
`JetRing`, `ContainsDirections`, and `LocalLifts` (no algebraic `IsLocalRing` condition is
imposed). Its intended external realization is the canonical local period ring and unramified
compositum over `F₀ = ℚ_p(√3)` in `[OAI26emw, Lemma 2.7, Def. 2.8, §15.4]`; the abstract
interface records only the displayed ring, evaluation, containment, and lift laws. -/
structure LocalPeriodPackage (p : ℕ) [Fact p.Prime] where
  A : Type
  B : Type
  [commRingA : CommRing A]
  [commRingB : CommRing B]
  J : JetRing p A B
  Knr : Subfield ℂ_[p]
  hKnr : ContainsDirections Knr
  T : LocalLifts J Knr

attribute [instance] LocalPeriodPackage.commRingA LocalPeriodPackage.commRingB

/-- External `[OAI26emw]` input interface (unpublished preprint, not peer-reviewed):
1. Existence of an abstract `LocalPeriodPackage p` (commutative rings `A, B`, `JetRing`, subfield
   `Knr` satisfying `ContainsDirections`, and `LocalLifts`) at every prime `p`, whose intended
   external realization is the canonical local period-ring and unramified-compositum construction
   of `[OAI26emw, Lemma 2.7, Definition 2.8, §15.4]`;
2. Placewise spectral height inequality (`[OAI26emw, Theorem 3.5, Definition 3.6, Lemma 15.9, eq.
   (15.6)]`) stated for those same local packages `P p`, for any totally imaginary Galois number
   field `E / ℚ` containing `F = ℚ(ζ + ζ⁻¹)` and `K = ℚ(ζ)` with `k = [E : F] ≥ 2`, any nonzero
   `z ∈ E` with `rank T_{L(z)} = 2`, archimedean split-ratio moduli `M^{±1}` (`M > 1`), and
   Hermitian frame off-diagonal bound `ε ∈ [0, 1/2]`, and any placewise integral flag bases,
   weights, proximity bounds, and first-order jet bounds in those same packages `P p` satisfying
   `Definition 3.2` (including the stability margin `ρ > R/2`).

Zero prime-indexed `EMWLocalData` reduction, zero Galois-coset deduction, zero split-height
evaluation, zero `Lemma 15.8` wedge reduction, and zero `Lemma 15.10` score-integral evaluation
are assumed here: all of those steps are proved in Lean. -/
public def EMWPrintedInput : Prop :=
  ∃ (P : ∀ (p : ℕ) [Fact p.Prime], LocalPeriodPackage p),
    ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
      (ζ z : E) (k : ℕ) (M ε b Θ : ℝ)
      (V : Finset (HeightOneSpectrum (𝓞 E)))
      (α β : HeightOneSpectrum (𝓞 E) → E × E)
      (w c d : HeightOneSpectrum (𝓞 E) → ℝ),
      IsPrimitiveRoot ζ 12 →
      2 ≤ k →
      Module.finrank (subF E ζ) E = k →
      z ≠ 0 →
      1 < M →
      0 ≤ ε → ε ≤ 1 / 2 →
      ((b = Real.sqrt 3 ∧ Θ = -0.962) ∨ (b = bStar ∧ Θ = -0.9752)) →
      -- Rank 2 of conjugate matrix T_{L(z)} (Def. 3.2(i))
      (∃ τ₁ τ₂ : E ≃ₐ[subF E ζ] E,
        τ₁ (z + 1) * τ₂ (ζ * z + ζ⁻¹) - τ₁ (ζ * z + ζ⁻¹) * τ₂ (z + 1) ≠ 0) →
      -- Archimedean split-ratio moduli M^{±1} and Hermitian frame bound ε (Lemma 15.9)
      (∀ (ι : E →+* ℂ),
        (∀ τ : E ≃ₐ[subF E ζ] E, ‖splitRatio ζ z ι τ‖ = M⁻¹ ∨ ‖splitRatio ζ z ι τ‖ = M) ∧
        ‖frameOffDiag ζ z ι‖ ≤ ε) →
      -- Finite-place arithmetic data (Def. 3.2(ii)–(iii))
      (∀ v : HeightOneSpectrum (𝓞 E),
        (α v).1 ∈ traceRing ζ ∧ (α v).2 ∈ traceRing ζ ∧
        (β v).1 ∈ traceRing ζ ∧ (β v).2 ∈ traceRing ζ ∧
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
              ∃ x : LocalAlg p, (x : ℂ_[p]) = j s ∧
                ∀ (Z : (P p).A) (bs : (P p).B),
                  (P p).T.f x = (P p).J.i Z + (P p).J.i (P p).J.ξ * bs →
                  (P p).J.G Z = ‖j s‖ →
                  ‖(P p).J.θ bs‖ ≤ Real.exp (-(d v))) →
      let a := 3 / (8 * b)
      let R := 8 * b / 3 - 1 / b
      let B := Real.log (8 * b ^ 2 / 3)
      -- Stability margin ρ > R / 2 (Def. 3.2(ii))
      (∀ ℓ : E × E, ℓ ≠ (0, 0) →
        letI := Classical.decEq E
        R / 2 < (1 / 2) * (∑ v ∈ V, localWeight v * w v) -
          ∑ v ∈ V.filter (fun v => (α v).1 * ℓ.2 = (α v).2 * ℓ.1),
            localWeight v * w v) →
      -- Printed spectral height inequality eq. (15.6) summed over finite places
      ∑ v ∈ V, localWeight v * (emwPsi a b (w v) (c v) (d v) - w v * Real.log 2) ≤
        R * (2 * splitHeight E ζ z + Real.log ((k : ℝ) / 2) + B +
          Real.log |(NumberField.discr (subF E ζ) : ℝ)| + 4 * Θ) +
        2 * ε * ∑ v ∈ V, localWeight v * w v

end
end EMW
end BrocardFactorial
