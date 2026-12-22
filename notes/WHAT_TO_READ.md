# What to Read — `BrocardFactorial`

Guide for readers auditing the Lean 4 formalization (`33` modules under `lean/BrocardFactorial/`, including `8` in `EMW/`) of *Brocard's (1876) Problem Solved: Only Three Solutions Exist* (`v4`).

## 1. Statement Lock and Scope Map

Start with these four files to inspect every definition, exact target statement, and scope boundary:

1. `lean/BrocardFactorial/Core.lean` — shared mathematical definitions and parameterized predicates `BKLNWBounds`, `FiniteSweepWitnesses`, and `SpectralCoverBounds` (`SpectralCoverBounds` is proved inside Lean by Target 11).
2. `lean/BrocardFactorial/EMW/Defs.lean` — concrete number-field objects (`subF`, `subK`, `primeBelow`, `localDeg`, `localWeight`, `placeNorm`, `splitRatio`, `frameOffDiag`, `splitHeight`, `emwPsi`) and the external input interface `EMW.EMWPrintedInput` (existence of prime-indexed commutative rings, subfields, and lifts at each prime `p` satisfying the displayed laws together with the placewise spectral height inequality eq. `(15.6)` for those same data; intended external realization: `[OAI26emw]` Lemma 2.7, Def. 2.8, §15.4, Thm. 3.5, Def. 3.6, Lemma 15.9, unpublished December 14, 2026 preprint, not peer-reviewed).
3. `comparator/Challenge.lean` — exact frozen theorem statements (`theorem ... := by sorry`) for all 14 headline targets (`target1`–`target14`).
4. `notes/CLAIM_MAP.tsv` and `notes/PAPER_ANCHORS.md` — target-by-target mapping to `v4` manuscript anchors (plus crosswalk to earlier research-draft labels), scope class, and scope limits.

## 2. Bridging from `EMW.EMWPrintedInput` to `SpectralCoverBounds` (Target 11)

- `lean/BrocardFactorial/EMW/FieldSetup.lean` (`subF_finrank`, `finrank_over_subF`, `abs_discr_subF`, `traceRing_mem_subF_and_integral`, `exists_aut_conj_zeta`): constructs `F = ℚ(ζ + ζ⁻¹)` inside any finite Galois `E / ℚ` with `IsPrimitiveRoot ζ 12`, proves `[F : ℚ] = 2`, `[E : F] = k`, `|discr F| = 12` (`2 D_F = log 12`), integrality of `traceRing ζ`, and existence of `τ₀ ∈ Gal(E/F)` with `τ₀ ζ = ζ⁻¹`.
- `lean/BrocardFactorial/EMW/GaloisCosets.lean` (`rank_two_of_uniform_arch_norm`, `splitRatio_moduli_and_frameOffDiag_le`): `rank T_{L(z)} = 2` (counting conjugates with multiplicity) and Hermitian frame off-diagonal bound `‖frameOffDiag‖ ≤ 2 / M` for `M > 1` (specialized to `≤ 1/2` under `M ≥ 4` in `EMW/Assembly.lean`).
- `lean/BrocardFactorial/EMW/PlacesAndNorms.lean` (`primeBelow_prime`, `localDeg_pos`, `sum_localWeight_over_prime`, `exists_padic_embedding_inducing`, `placeNorm_props`, `log_product_formula`): finite places `HeightOneSpectrum (𝓞 E)`, `∑_{v ∣ p} n_v = 1`, `p`-adic embedding inducing each place via `spectralNorm_unique_field_norm_ext`, and logarithmic product formula.
- `lean/BrocardFactorial/EMW/SplitHeight.lean` (`placeNorm_rowL_eq_max`, `splitHeight_eq_Hfin_add`): unimodularity of `P₀` and exact evaluation `splitHeight E ζ z = Hfin + (1/2) log(1 + M⁻²)`.
- `lean/BrocardFactorial/EMW/ScoreIntegral.lean` (`emwPsi_inactive`, `weight_mult_bounds`, `emwPsi_active`): exact evaluation of `[OAI26emw, Def. 3.4 & Lemma 15.10]` integrals for inactive (`R * d`) and active (`J * c`) places.
- `lean/BrocardFactorial/EMW/WedgeStability.lean` (`wedge_line_concentration`, `stability_margin_lower_bound`): proof of `[OAI26emw, Lemma 15.8]` from the product formula.
- `lean/BrocardFactorial/EMW/Assembly.lean` (`emwExternalInput_of_printed_emw`): combines the six `EMW/` proof modules and `JetTransfer.realize_place` to prove `EMWExternalInput` from `EMW.EMWPrintedInput`.
- `lean/BrocardFactorial/CoverFieldTower.lean`, `CoverConjugateFrame.lean`, `ActiveContact.lean`, `FirstOrder.lean`, `PrimeWeights.lean`, `LocalConditions.lean`, `PoleWeights.lean`, `LocalJetAndDefects.lean`, `PlacewiseFlags.lean`, `IntegralFlags.lean`, `JetTransfer.lean`, `DeriveSpectralCoverBounds.lean` (`target11_derive_spectral_cover_bounds`): cover tower, `p`-adic Hensel contact and first-order jet bounds, integral flags, and derivation of all three `SpectralCoverBounds` clauses from `EMW.EMWPrintedInput`.

## 3. Pure Analytic, Combinatorial, and Kernel-Checked Core (Targets 1–4, 6–9, 13)

- `lean/BrocardFactorial/SpectralConstants.lean` (`target1`), `LegendreTelescoping.lean` (`target2`), `TwoAdicAndSmallCases.lean` (`target3`), `ModularWitnesses.lean` (`target4`), `GaloisFrame.lean` (`target6`), `LocalStability.lean` (`target7`), `UniversalGap.lean` (`target8`), `PowerScaleGap.lean` (`target9`), and `BrocardAssembly.lean` (`target13`: unconditional `m ∈ {0, 1}, k ≥ 2` base cases for Theorem 1.2).
- `lean/BrocardFactorial/ConsistencyWitnesses.lean` — verifies non-vacuity of the three parameterized predicates in `Core.lean` (`witness_bklnw_bounds`, `witness_spectral_cover_bounds`, `witness_finite_sweep_35`).

## 4. End-to-End Reductions (Targets 5, 10, 12, and 14) & Section 4 Computer Check

- **Sweep-free reductions (`target5`, `target11`, `target12`, `target14` — do NOT use `FiniteSweepWitnesses`):**
  - `lean/BrocardFactorial/ExplicitCutoffs.lean` (`target5`): Theorem 1.3(2)–(3), Lemma 2.1(1) prime existence in `(n/2, n]` (`n ≥ 100`), `T(n) < 0.7416 n` (`n ≥ 6.1 × 10^7`), and Prop. 3.1 cutoffs `n < 9.3 × 10^7` (powerful) and `n < 10^5` (3-full) from `BKLNWBounds chebyshevTheta` and `EMW.EMWPrintedInput`.
  - `lean/BrocardFactorial/BrocardAssembly.lean` (`target12`, `target14`): Theorem 1.4(1) universal gap, explicit Theorem 1.4(2) power-scale gap chain and uniform logarithmic cutoff (`m ≥ 0, k ≥ 2`), and Theorem 1.4(2) asymptotic exponent `5/6 - √(5/8) - ε` from `BKLNWBounds` and `EMW.EMWPrintedInput` (without `FiniteSweepWitnesses`).
- **Target 10 ONLY uses `FiniteSweepWitnesses 35 100000000 35 100000` (`lean/BrocardFactorial/BrocardAssembly.lean`):**
  - The finite modular sweeps on `35 ≤ n ≤ 10^8` (all 20 shifts `1 ≤ |A| ≤ 10`) and `35 ≤ n ≤ 10^5` (16 odd primes `3 ≤ ℓ ≤ 59`, `±1`) are **checked by computer** via `checks/brocard_cert_167.c`, with the saved zero-survivor transcript in `checks/brocard_cert_167_output.txt`.
  - Target 10's end-to-end classifications of Theorems 1.1, 1.2 (`m ≥ 2`), and 1.4(4) are **proved given that check** (plus the two cited inputs; note that Theorem 1.4(3) / Erdős `#936` for `a ≥ 2, n ≥ 1000` in `BrocardAssembly.lean` does not use `FiniteSweepWitnesses`, and `1 ≤ n ≤ 34` is checked unconditionally inside Lean's kernel in Target 3).

## 5. Modeling Notes and Alternative Proof Routes

- **Specialization of `[OAI26emw]`:** `EMW.EMWPrintedInput` specializes `[OAI26emw]`'s general statement to totally imaginary Galois fields `E / ℚ` containing `F = ℚ(√3) ⊂ K = ℚ(ζ₁₂)` with a uniform prime-indexed family of abstract local packages `LocalPeriodPackage p` (satisfiable externally by the canonical period rings and unramified compositum `K^nr = F₀(μ₁₂)` of `[OAI26emw, Lemma 2.7, Def. 2.8, §15.4]`, since `K / F` is unramified at every finite place). `JetRing.G` is specified as a multiplicative ultrametric seminorm with `G ξ = p^{-g₀(p)}`.
- **Two alternative proof routes used in Lean:**
  1. In `EMW/Assembly.lean`, the factorial applications use the uniform Hermitian frame off-diagonal bound `ε = 2 / M ≤ 1 / 2` (rather than the paper's exact symmetry `ε = 0`), absorbing the small residual `(4 / M)(t W)` inside `DeriveSpectralCoverBounds.lean`.
  2. In `ExplicitCutoffs.lean`, existence of a prime in `(n/2, n]` for `n ≥ 100` (Lemma 2.1(1)) is derived directly from `BKLNWBounds chebyshevTheta` rather than Bertrand's postulate.

## 6. Axiom and Integrity Verification

- `lean/PrintAxioms.lean` prints the exact axiom list for all 14 targets, `EMW.emwExternalInput_of_printed_emw`, key `EMW/` and Galois/local-jet exports, and the 3 `Core.lean` consistency witnesses (`[propext, Classical.choice, Quot.sound]`; `target13`: `[propext, Quot.sound]`).
- `notes/FROZEN_STATEMENTS_SHA256SUMS` freezes the statement-lock files.
