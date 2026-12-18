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

/-!
# Brocard's (1876) Problem Solved: Only Three Solutions Exist

Zero-custom-definition (`definition_names: []`) standalone pure-Mathlib specification of the main
theorems and analytic reductions of *Brocard's (1876) Problem Solved: Only Three Solutions Exist*
(Zenodo Concept DOI `10.5281/zenodo.25238880`, v1.11 numbering):

1. **Unconditional Spectral, Galois-Frame, Local-Jet, and Modular Foundations (§§1–4, Thm. 1.3(1),
   Prop. 2.2, Lems. 2.3 & 2.5, Lems. A.1–A.2, Prop. 4.1(1)):** Simple prime-factor algebra and
   closed-form constants `Q* = 1 - √(5/8) > 40/191`, `Q₃ = (4√(8/9) - 2)/7`; telescoping Legendre
   bound `T(n) ≤ (11/12) θ(n) - (1/12) ∑_{r=2}^{12} θ(n/r)` and `n(log n - 1) < log(n!)`; 2-adic
   exponent bound `ℓ ≤ 43`, mod-24/mod-5 filter, and exact kernel classification of `1 ≤ n ≤ 34`
   across all 20 shifts `1 ≤ |A| ≤ 10` (`17` triples) and all `n! ± 1 = m^k` (`m, k ≥ 2`);
   modular witness soundness and exact QR cardinality `(p + 1) / 2`; 24 distinct Galois-orbit split
   ratios, Hermitian identity frame `H_fr = I₂`, local jet defects, and stability margins
   `ρ > R*/2, R₃/2`. (The scalar split-height prime-valuation identity of Prop. 2.2(1) Eq. (2.8)
   is proved as part of the supporting development in `BrocardFactorial.GaloisFrame` rather than
   stated as a conjunct in the compared theorem below.)
2. **In-Lean Derivation of Specialized `SpectralCoverBounds` (Props. 2.4, 3.1, 3.2):** Derives all
   three specialized twelfth-root cover inequalities (Eq. (2.12), non-strict Eq. (A.10), combined
   Eqs. (B.5)+(B.7)) from the external `[OAI26emw]` spectral corollary `emwExternalInput` (which
   requires a primitive twelfth root of unity in `E` and `p`-adic twelfth-root local conditions,
   while remaining independent of the factorial construction).
3. **Sweep-Free Analytic Theorems (Thms. 1.3(2)–(3), 1.4(1)–(3), Props. 3.1–3.2, Cor. 3.3):** Given
   only explicit Chebyshev bounds (`[BKLNW21]`) and `emwExternalInput` (zero finite sweep):
   explicit one-sign lower bound on `log P(n! ± 1)` (`n ≥ 100`), cutoffs `n < 9.3 × 10^7` (powerful)
   and `n < 10^5` (3-full), universal gap inequality (1.11)/(3.3), full power-scale gap chain
   `(n!)^{1/10000} < (n!)^{Q*-1/6} exp(-T(n)-20) ≤ |M - n!|` for `n ≥ 10^8` and positive powerful
   integers `M`, uniform logarithmic cutoff `n < max(10^8, 1000 log |A|)` for nonzero `A` with
   `|n! + A|` powerful or `n! + A = m^k` (`m` natural, `k ≥ 2`), and Erdős #936 bound
   `log P(a^n ± 1) ≥ (49/240) n log a - 191/2 > 0`.
4. **End-to-End Resolution (Thms. 1.1, 1.2, 1.4(4), Prop. 4.1):** Adding the external finite modular
   witnesses on `35 ≤ n ≤ 10^8` (squares, 20 shifts) and `35 ≤ n ≤ 10^5` (odd prime powers
   `3 ≤ ℓ ≤ 59`) yields the complete classification of Brocard's problem `n! + 1 = m²`, generalized
   factorial powers `n! ± 1 = m^k` (`m, k ≥ 2`), and all 20 shifted-square equations `n! + A = m²`.
-/

@[expose] public section

namespace BrocardFactorialTarget

open scoped BigOperators

/-- Standalone pure-Mathlib formalization of the unconditional foundations, specialized spectral
cover derivation, sweep-free analytic bounds, and end-to-end Brocard, generalized factorial power,
and shifted-square classifications of *Brocard's (1876) Problem Solved: Only Three Solutions Exist*
(v1.11: Theorems 1.1–1.4, Propositions 2.2, 2.4, 3.1, 3.2, 4.1, Corollary 3.3, Lemmas 2.1, 2.3,
2.5, A.1, A.2). -/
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
  sorry

end BrocardFactorialTarget
