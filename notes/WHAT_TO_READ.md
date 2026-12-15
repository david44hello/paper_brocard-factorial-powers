# What to Read — `BrocardFactorial`

Guide for readers auditing the Lean 4 formalization of
*Resolution of Brocard's Problem, Complete Classification of Generalized Factorial Powers $n! \pm 1 = m^k$, Quantitative Simple Prime Factors of $n! \pm 1$ and $a^n \pm 1$, and Power-Scale Gaps Around Factorials*.

## 1. Statement Lock and Scope Map

Start with these four files to inspect every definition, exact target statement, and scope boundary:

1. `lean/BrocardFactorial/Core.lean` — shared mathematical definitions and the external-input predicates `BKLNWBounds` and `FiniteSweepWitnesses` (plus the target predicate `SpectralCoverBounds`, now proved inside Lean by Target 11).
2. `lean/BrocardFactorial/EMWExternal.lean` — the strictly external generic `[OAI26emw]` corollary `EMWExternalInput` (zero factorial or degree-12 cover assumptions; uses `EMWLocalData` from `LocalConditions.lean`).
3. `comparator/Challenge.lean` — exact frozen theorem statements (`theorem ... := by sorry`) for all 12 headline targets (`target1`–`target12`).
4. `notes/CLAIM_MAP.tsv` and `notes/PAPER_ANCHORS.md` — target-by-target mapping to research-manuscript anchors, scope class, scope limits, and equation mapping to journal draft `paper_167_v1.04.pdf`.

## 2. Galois Cover, Local `p`-Adic Jet Defects, and Derivation of `SpectralCoverBounds` (Target 11)

- `lean/BrocardFactorial/CoverFieldTower.lean` (`exists_cover_galois_field`, `E_cover_finrank_eq_24_of_simple_prime`, `E_cover_galois_and_totally_imaginary`): constructs the totally imaginary Galois tower `ℚ ⊆ ℚ(√3) ⊆ ℚ(ζ₁₂) ⊆ E = ℚ(ζ₁₂, z)` of degree `2k` (`2 ≤ k ≤ 24`; exact `k = 24` for `U = 1` and a prime `p > 3` with `v_p(D) = 1` via minimal degree, rational norm/valuation parity, and square classification), uniform archimedean norm `(D/U)^{-1/12}`, and `p`-adic equation transport. Target 11 uses only `2 ≤ k ≤ 24`.
- `lean/BrocardFactorial/CoverConjugateFrame.lean` (`splitRatio_dichotomy_and_rank_two`, `exact_split_height_coprime`): `Gal(E/F)` coset dichotomy `M⁻¹` vs `M`, nonzero `2 × 2` conjugate determinant (`rank T_λ = 2`), Hermitian frame bounds (diagonal `= 1`, off-diagonal `≤ 2/M`, and exact `0` at `k = 24`), and coprime split height.
- `lean/BrocardFactorial/ActiveContact.lean`, `FirstOrder.lean`, `PrimeWeights.lean`, `LocalConditions.lean`, `PoleWeights.lean`, `LocalJetAndDefects.lean` (`cover_local_data`, `cover_loss_le`, `factorial_local_weights`, `contact_le_log`, `contact_lower`): `p`-adic Hensel active contact (including wild primes `p = 2, 3`), square-zero first-order derivative/pole defect bounds, and inactive loss summation.
- `lean/BrocardFactorial/PlacewiseFlags.lean`, `IntegralFlags.lean`, `JetTransfer.lean` (`active_place_direction`, `inactive_place_coordinate`, `direction_basis`, `realize_place`): supporting local proofs for placewise embedding coherence, explicit global primitive determinant-one `ℤ[ζ + ζ⁻¹]` flag bases, and `Lemma 15.12` first-order transfer from ring/lift data (do not alter Target 11's external input `EMWExternalInput`).
- `lean/BrocardFactorial/DeriveSpectralCoverBounds.lean` (`target11_derive_spectral_cover_bounds`): proves all three clauses of `SpectralCoverBounds` (Eqs. 4.4, 5.3, and combined 6.6 + 6.8) from `EMWExternalInput` using `2^524 < 100!`, frame error `≤ 0.29`, and archimedean subtotal `< 3.69 < 4`.

## 3. Pure Analytic, Combinatorial, and Kernel-Checked Core (Targets 1–4, 6–9)

- `lean/BrocardFactorial/SpectralConstants.lean` (`target1`), `LegendreTelescoping.lean` (`target2`), `TwoAdicAndSmallCases.lean` (`target3`), `ModularWitnesses.lean` (`target4`), `GaloisFrame.lean` (`target6`), `LocalStability.lean` (`target7`), `UniversalGap.lean` (`target8`), `PowerScaleGap.lean` (`target9`).
- `lean/BrocardFactorial/ConsistencyWitnesses.lean` — verifies consistency of parameterized predicates (`witness_bklnw_bounds`, `witness_spectral_cover_bounds`, `witness_finite_sweep_35`).

## 4. End-to-End Reductions (Targets 5, 10, and 12)

- `lean/BrocardFactorial/ExplicitCutoffs.lean` (`target5`): Theorem 1.3(2)–(3), Lemma 2.1(1) prime existence in `(n/2, n]`, full `v1.04` Lemma 3.5 `T(n) < 0.7416 n` (`n ≥ 6.1 × 10^7`), and Prop. 5.1 cutoffs `n < 9.3 × 10^7` and `n < 10^5` from `BKLNWBounds chebyshevTheta` and `EMWExternalInput`.
- `lean/BrocardFactorial/BrocardAssembly.lean` (`target10`, `target12`): headline assembly of Theorems 1.1, 1.2 (`m ≥ 2`), 1.4(2)–(4) (Target 10, with `FiniteSweepWitnesses`), plus full Theorem 1.4(1) universal gap for all `X` and full Theorem 1.4(2) chain + logarithmic cutoff (Target 12, without `FiniteSweepWitnesses`).

## 5. Axiom and Integrity Verification

- `lean/PrintAxioms.lean` prints the exact axiom list for all 12 targets, selected Galois/local-jet exports, and the 3 `Core.lean` consistency witnesses (`[propext, Classical.choice, Quot.sound]`; none of the 3 consistency samples establishes `EMWExternalInput`).
- `notes/FROZEN_STATEMENTS_SHA256SUMS` freezes the statement-lock files.
