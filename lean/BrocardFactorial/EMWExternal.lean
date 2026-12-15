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

public import BrocardFactorial.LocalConditions
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Strictly External `[OAI26emw]` Generic Spectral Corollary Interface

States `EMWExternalInput`, a generic corollary of `[OAI26emw]` (`Lemma 2.7`, `Definition 2.8`,
`Definitions 3.2–3.4`, `Theorem 3.5`, `Definition 3.6`, `Section 15.2`, `Section 15.3`,
`Lemmas 15.8–15.10`, `Definition 15.11`, and `Lemma 15.12`, pp. 10–17 & 160–166), NOT a verbatim
statement of Theorem 3.5 alone.

It applies to an arbitrary totally imaginary finite Galois extension `E / ℚ` containing a
primitive `12`-th root of unity `ζ` (so `F = ℚ(√3) ⊆ K = ℚ(ζ₁₂) ⊆ E`, `2 D_F = log 12`, and
`[E : F] = k ≥ 2`) and an arbitrary nonzero global element `z : E` with archimedean split-ratio
norm `‖ι z‖ = M⁻¹` (`M ≥ 4`) at every complex embedding and uniform finite-place local data
`EMWLocalData`.

## External Translation Boundary (Outside Lean)
The translation from the cited `[OAI26emw]` results to `EMWExternalInput` remains outside Lean:
1. Existence and properties of the unramified compositum `F₀nr` (`§15.2`) and ramified Witt /
   canonical first-order lifts in `A_{F₀}` and `D_{F₀}` (`Lemma 2.7`, `Def. 2.8`, `Def. 15.11`,
   `Lemma 15.12`);
2. `rank T_λ = 2` from the two reciprocal split-ratio moduli `M^{±1}` (`M ≥ 4 > 1`) across the
   two `Gal(E/F)` cosets, split height `h_sp = Hfin + (1/2) log(1 + M⁻²)` via normalized local
   degree weights `∑_{v ∣ p} n_v = 1`, and off-diagonal frame bound `ε = 2 / M ≤ 1 / 2`
   (`§15.3`, `Lemma 15.9`);
3. Representative-independent global flag choices (`Def. 3.2–3.4`, `Lemma 15.8`, `Lemma 15.10`) —
   supported in Lean by `PlacewiseFlags.lean` (coherence across embeddings of a place),
   `IntegralFlags.lean` (explicit global primitive determinant-one `ℤ[ζ + ζ⁻¹]` flag bases for
   all twelve directions), and `JetTransfer.lean` (transfer of `Lemma 15.12` first-order bounds
   and `Def. 3.2(iii)` realization from the ring/lift data).

Zero factorial-specific, `12`-th-power-cover (`z^{12} = -σ U / D`), `tameLoss`, or
`simplePrimeProd` assumptions appear in this module.
-/

namespace BrocardFactorial

@[expose] public section

noncomputable section

/-- Generic corollary of `[OAI26emw]` (`Lemma 2.7`, `Def. 2.8`, `Def. 3.2–3.4`, `Theorem 3.5`,
`Def. 3.6`, `§15.2–15.3`, `Lemmas 15.8–15.10`, `Def. 15.11`, `Lemma 15.12`, pp. 10–17 & 160–166)
for any totally imaginary Galois number field `E / ℚ` containing a primitive `12`-th root of unity
`ζ` (`[E : F] = k ≥ 2`) and any nonzero `z : E` with `‖ι z‖ = M⁻¹` (`M ≥ 4`) at every complex
embedding and finite-place local data `EMWLocalData`. The interval weight multiplier `t` enters
only the line-concentration stability margin (`Lemma 15.8`) and the frame-error term
`(4 / M) * (t * W)` (`Lemma 15.9` with `ε = 2 / M ≤ 1 / 2`). -/
public def EMWExternalInput : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (ζ z : E) (k : ℕ) (M : ℝ)
    (Z : ∀ (p : ℕ) [Fact p.Prime], Set ℂ_[p])
    (q W L Hfin b Θ : ℝ),
    IsPrimitiveRoot ζ 12 →
    2 ≤ k →
    Module.finrank ℚ E = 2 * k →
    z ≠ 0 →
    4 ≤ M →
    (∀ ι : E →+* ℂ, ‖ι z‖ = M⁻¹) →
    (∀ (p : ℕ) [Fact p.Prime] (ι : E →+* ℂ_[p]), ι z ∈ Z p) →
    EMWLocalData Z q W L Hfin →
    1 / 2 ≤ q → q ≤ 1 →
    ((b = Real.sqrt 3 ∧ Θ = -0.962) ∨ (b = bStar ∧ Θ = -0.9752)) →
    let R := 8 * b / 3 - 1 / b
    let B := Real.log (8 * b ^ 2 / 3)
    let t := (2 / Real.sqrt 3) * Real.sqrt (q * (2 - q))
    let J := (4 / Real.sqrt 3) * Real.sqrt (q * (2 - q)) - 2 / b
    let hsp := Hfin + (1 / 2) * Real.log (1 + M ^ (-2 : ℤ))
    R / 2 < (1 / 2) * W - t * (hsp + (1 / 2) * Real.log 2) →
    J * W - R * L ≤
      R * (2 * hsp + Real.log ((k : ℝ) / 2) + B + Real.log 12 + 4 * Θ) +
      (4 / M) * (t * W)

end

end

end BrocardFactorial
