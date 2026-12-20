# Brocard's (1876) Problem Solved: Only Three Solutions Exist

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (First version: December 15, 2026 UTC; This version: December 20, 2026 UTC; wording update, mathematics and Lean source unchanged from `v3`)  
**Preprint:** [Zenodo (`v4`): 10.5281/zenodo.25455362](https://doi.org/10.5281/zenodo.25455362) · [Zenodo (`v3`): 10.5281/zenodo.25434338](https://doi.org/10.5281/zenodo.25434338) · [Zenodo (`v1`): 10.5281/zenodo.25238881](https://doi.org/10.5281/zenodo.25238881) · [Zenodo (latest version): 10.5281/zenodo.25238880](https://doi.org/10.5281/zenodo.25238880) · [Hexagon: 2612.02373](https://hexagonmath.org/2612.02373)  
**Palomar Registry (v1):** [PALOMAR-2026-12-19-000329](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000329&version=1)  
**Lean 4 formalization:** https://github.com/david44hello/paper_brocard-factorial-powers/tree/v1.11/lean

## Abstract

We solve Brocard's 1876 problem, posed independently by Ramanujan in 1913: the only pairs of positive integers $`(n, m)`$ satisfying $`n! + 1 = m^2`$ are $`(4, 5)`$, $`(5, 11)`$, and $`(7, 71)`$. Earlier searches checked $`n \le 10^9`$. Using a twelfth-root construction over $`\mathbb{Q}(\sqrt{3})`$ isolating one sign in the quadratic spectral height method, we bound the product of prime factors of multiplicity one in $`n! \pm 1`$. This forces $`n < 9.3 \times 10^7`$ whenever $`n! \pm 1`$ is powerful (every prime factor divides it at least twice), overlapping the verified range, confirmed independently to $`10^8`$. When every prime factor has multiplicity at least three, we obtain $`n < 10^5`$, classifying $`n! \pm 1 = m^k`$ ($`k \ge 2`$). The method gives explicit cutoffs for Erdős's 1976 problem on powerful values of $`2^n \pm 1`$ and $`n! \pm 1`$, proves $`|M - n!| > (n!)^{1/10000}`$ for powerful $`M \ge 1`$ and $`n \ge 10^8`$, and classifies $`n! + A = m^2`$ for all twenty nonzero integers $`1 \le |A| \le 10`$. The main results are verified in Lean.

## Preprint & Verification Files

- `paper/brocard_problem_solved_v4.pdf` — Preprint manuscript (`v4`, 20 pages; MD5 `92850eac22f5dfeada457b551e35cd56`). The initial `v1` release remains preserved at tag [`v1.11`](https://github.com/david44hello/paper_brocard-factorial-powers/tree/v1.11).
- `paper/brocard_problem_solved_v4.tex` — Complete standalone LaTeX source for `v4` (MD5 `1609f0db35bcacc8fbee6a5914f2fdd8`).
- `checks/brocard_cert_167.c` — Deterministic zero-float C modular prime-witness verifier (Section 4, Proposition 4.1(2)–(3), Appendix C Table 2).
- `checks/brocard_cert_167_output.txt` — Recorded verification transcript (`35 ≤ n ≤ 10^8` for all twenty shifts `1 ≤ |A| ≤ 10`, and `35 ≤ n ≤ 10^5` for `16` odd primes `3 ≤ ℓ ≤ 59`).
- `lean/`, `comparator/`, `notes/` — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode) formalization and Lake Comparator challenge (`12` statement-locked headline targets + `3` consistency witnesses).
- `CITATION.cff` — Citation metadata (CFF 1.2.0).
- `SHA256SUMS` — SHA-256 checksums for preprint, C verifier, and root metadata files.

---

## Lean 4 Formalization (`BrocardFactorial`)

All **12 statement-locked headline targets**, supporting Galois/local-jet modules, and **3 `Core.lean` consistency witnesses** compile in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode) with **zero errors**, **zero warnings**, **zero custom axioms**, and **strictly standard axioms** (`[propext, Classical.choice, Quot.sound]`).

*(Note on numbering: the Paper Anchor column below uses the exact section, theorem, proposition, lemma, and equation numbering of `paper/paper_167_v1.11.pdf`. Internal comments inside the frozen `lean/` and `notes/` files preserve the original statement-locked labels unchanged so `notes/FROZEN_STATEMENTS_SHA256SUMS` remains byte-identical.)*

### Overview of Targets (12 / 12)

| # | Theorem | Paper Anchor (`v1.11`) | Scope Class | Summary |
|---:|---|---|---|---|
| 1 | `target1_spectral_constants_and_simple_primes` | §1 (1.2), Thm. 1.3(2), Lem. A.2 (A.6), Prop. 3.1 (A.9), Prop. 3.2, Cor. 3.3 | Unconditional | `IsPowerful ↔ 1 ≤ M ∧ simplePrimeProd M = 1`, exact closed forms `Q* = 1 - √(5/8) > 40/191`, `Q₃ = (4√(8/9) - 2)/7`, `Q₃ - 1/6 > 43/500`, and logarithmic constant bounds |
| 2 | `target2_telescoping_legendre_and_factorial_log` | Thm. 1.3(1) (1.8), Lem. 2.5 (2.13), (2.15), Lem. 2.3, App. A, §3.1, Cor. 3.3 | Unconditional | Exact telescoping Legendre bound `T(n) ≤ (11/12) θ(n) - (1/12) ∑_{r=2}^{12} θ(n/r)`, `n(log n - 1) < log(n!)`, harmonic sum `58301/27720`, `v₂(n!) ≥ 30, v₃(n!) ≥ 18` (`n ≥ 100`), `n ≤ 2 v₂(n!)` (`n ≥ 8`), `T_{a^n} = 0` (`n ≥ 12`) |
| 3 | `target3_higher_power_two_adic_and_small_n_exact` | §3.1 (3.1)–(3.2), Prop. 4.1(1), (1.15), end of §4 | Unconditional | 2-adic odd-prime exponent bound `ℓ ≤ 43` (`8 ≤ n < 10^5`), `n! - 1 ≠ m²` (`n ≥ 4`), mod-24/mod-5 filter (`A ∈ {1,4,9}`), and exact kernel-checked classification of `1 ≤ n ≤ 34` across all `20` shifts (`17` triples) and all `n! ± 1 = m^k` (`m, k ≥ 2`) |
| 4 | `target4_modular_witness_soundness_and_qr_card` | §4 (4.1)–(4.2), §3.1 | Unconditional | Soundness of `IsSquareModWitness` and `IsOddPowerModWitness` (Fermat in `ZMod p`), exact QR characterization & cardinality `(p + 1) / 2`, and power reduction `m^k` to square or odd prime power |
| 5 | `target5_thm13_and_prop51_explicit_cutoffs` | Lem. 2.1(1), Lem. 2.5 (2.14), Thm. 1.3(2)–(3) (1.9)–(1.10), Prop. 3.1 | Quantitative reduction | Given `BKLNWBounds chebyshevTheta` and `EMWExternalInput`: prime in `(n/2, n]` (`¬ IsPowerful n!`), `T(n) < 0.7416 n` (`n ≥ 6.1 × 10^7`), Eqs. (1.9)–(1.10), and cutoffs `n < 9.3 × 10^7` (powerful) and `n < 10^5` (3-full) |
| 6 | `target6_galois_orbit_frame_and_split_height` | §§2.1–2.2 (2.3)–(2.4), Lem. 2.1(3), Prop. 2.2 (2.8) | Unconditional | `ζ₁₂` identities, `det P₀ = -i`, conjugation row-swap symmetry, injectivity of the `24` explicit split ratios, exact `2 × 2` Hermitian identity frame `H_fr = I₂`, and scalar split-height sum (2.8) |
| 7 | `target7_local_defect_and_stability_margin` | §2.1 (2.5), Lem. 2.3, Lems. A.1–A.2 (A.1), (A.4), (A.7), Prop. 3.1 (A.10), App. B Step 3 | Unconditional | Local jet-defect case analysis (`p > 3`, `p = 2`, `p = 3`), wild-prime inactive bound `(5/2) log 2 + (3/2) log 3 < 4`, stability margins `ρ > R*/2, R₃/2`, and archimedean ceilings `< 4` |
| 8 | `target8_universal_gap_reduction_and_erdos_936` | Prop. 3.2 (3.3), App. B Steps 3–4 (B.5) & (B.7), Cor. 3.3 (3.4), Thm. 1.4(3) (1.14) | Unconditional (implications) | Inactive prime-loss inequality for `p > 3, p ∣ (X/g)U`, derivation of Eq. (3.3) from combined (B.5)+(B.7), and Corollary 3.3 chain `0 < (49/240) n log a - 191/2 ≤ log P(a^n ± 1)` |
| 9 | `target9_power_scale_gap_and_log_cutoff` | Thm. 1.4(2) (1.12)–(1.13), §3.2 | Unconditional (implications) | Power-scale gap chain `(n!)^{1/10000} < (n!)^{Q*-1/6} exp(-T(n)-20) ≤ \|M - n!\|`, uniform logarithmic cutoff `n < max(10^8, 1000 log \|A\|)`, and `1000 log \|A\| < 10^8` for `1 ≤ \|A\| ≤ 10` (takes `T(n) < 0.7416 n`, `¬ IsPowerful n!`, and Eq. (3.3) as explicit premises) |
| 10 | `target10_brocard_generalized_powers_and_shift_classification` | Thms. 1.1 (1.7), 1.2 (`m ≥ 2`), 1.4(2)–(4) (1.12), (1.14)–(1.15), Prop. 4.1, App. C Table 2 | Quantitative reduction | End-to-end assembly of Brocard's problem (`n! + 1 = m²`), generalized factorial powers (`n! ± 1 = m^k`, `m ≥ 2`), short power-scale gap & Erdős #936 (`a^n ± 1`), and exact `17` triples across all `20` shifts `1 ≤ \|A\| ≤ 10` from strictly external inputs |
| 11 | `target11_derive_spectral_cover_bounds` | Prop. 2.4 (2.12), Prop. 3.1 via (A.10), Prop. 3.2 via (B.5)+(B.7) | Quantitative reduction | Derives all three specialized `SpectralCoverBounds` clauses inside Lean from generic external `EMWExternalInput` via `CoverFieldTower` (`2 ≤ k ≤ 24` Galois tower), `LocalJetAndDefects` (`p`-adic Hensel & first-order defects), `2^524 < 100!`, frame error `≤ 0.29`, and archimedean subtotal `< 3.69 < 4` |
| 12 | `target12_theorem14_universal_gap_and_full_cutoff` | Thm. 1.4(1)–(2) (1.11)–(1.13), Prop. 3.2 (3.3), §3.2, App. B | Quantitative reduction | Explicit universal gap inequality (1.11)/(3.3) for all `X ≥ 2, log X ≥ 600`, full power-scale gap chain (1.12), and uniform logarithmic cutoff (1.13) from `BKLNWBounds` and `EMWExternalInput` (no finite sweep; informal asymptotic `o(1)` prose remains outside the Lean target) |

### Scope Boundaries and External Inputs

This paper's specialized spectral inequalities (`SpectralCoverBounds`: Proposition 2.4 Eq. (2.12), the non-strict form of Eq. (A.10) in Proposition 3.1, and combined Eqs. (B.5)+(B.7) in Proposition 3.2) are **proved inside Lean** (`target11_derive_spectral_cover_bounds`) via `CoverFieldTower.lean`, `ActiveContact.lean`, `FirstOrder.lean`, `PrimeWeights.lean`, `LocalConditions.lean`, `PoleWeights.lean`, `LocalJetAndDefects.lean`, and `DeriveSpectralCoverBounds.lean`. Supporting Galois-frame and local-coherence results (`CoverConjugateFrame.lean`, `PlacewiseFlags.lean`, `IntegralFlags.lean`, and `JetTransfer.lean`) are also formally proved in the library alongside Target 11 (strengthening the translation boundary without being transitively imported by Target 11, which uses `CoverFieldTower.lean` and the `2/M` allowance in `EMWExternalInput`).

The headline reductions (`target5`, `target10`, `target11`, `target12`) depend ONLY on three strictly external inputs:

1. **`BKLNWBounds chebyshevTheta`** (`Core.lean`) — explicit Chebyshev bounds of Broadbent–Kadiri–Lumley–Ng–Wilk (Cor. 2.1 and Table 15 at real `x > 1` and `x > 5 × 10^6`).
2. **`EMWExternalInput`** (`EMWExternal.lean`) — a generic corollary of the cited quadratic spectral height framework with **zero** factorial or degree-12 cover assumptions. The existence of the unramified compositum, ramified Witt/canonical lifts (`JetRing`/`LocalLifts`), and the generic spectral inequality itself remain outside Lean.
3. **`FiniteSweepWitnesses 35 100000000 35 100000`** (`Core.lean`, used by `target10` only) — existence of inclusive modular prime witnesses on $`35 \le n \le 10^8`$ (all $`20`$ shifts $`1 \le |A| \le 10`$) and $`35 \le n \le 10^5`$ ($`16`$ odd primes $`3 \le \ell \le 59`$, $`\sigma = \pm 1`$), checked separately by `checks/brocard_cert_167.c` (Section 4, Proposition 4.1, Appendix C Table 2). The soundness of both witness types is proved unconditionally in Target 4, and the entire small range $`1 \le n \le 34`$ is classified unconditionally inside the Lean kernel in Target 3.

Small-range consistency witnesses are proved in `lean/BrocardFactorial/ConsistencyWitnesses.lean`. Detailed per-target scope disclosures live in `notes/CLAIM_MAP.tsv` (checked with `lake comparator` using `nanoda 0.4.32`; Palomar tag `v2.02` registered as `PALOMAR-2026-12-19-000329`; the trivial `m ∈ {0, 1}` base cases of Theorem 1.2 lie outside Target 10).

### How to Verify

From the repository root (note: native `leanchecker` replay peaks around `7.51 GiB` RAM at `LEAN_NUM_THREADS=2`):

```bash
sha256sum -c notes/FROZEN_STATEMENTS_SHA256SUMS && (cd lean && lake build BrocardFactorial && lake env lean PrintAxioms.lean && LEAN_NUM_THREADS=2 lake env leanchecker --verbose BrocardFactorial)
```

To verify definitional declaration-type equality between `comparator/Challenge.lean` and the compiled `BrocardFactorial` library with Lake Comparator, assemble a comparator workspace containing `comparator/Challenge.lean`, `comparator/comparator.json`, `comparator/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `lean/BrocardFactorial.lean`, and `lean/BrocardFactorial/`, and run:

```bash
lake --no-cache comparator --config=comparator.json
```

To reproduce the independent deterministic modular prime-witness sweep (`checks/`):

```bash
gcc -O3 checks/brocard_cert_167.c -o brocard_cert_167 && ./brocard_cert_167
```

---

## Rights and Licensing

- **Preprint manuscript (`paper/brocard_problem_solved_v4.pdf`, `paper/brocard_problem_solved_v4.tex`):** All rights reserved. Copyright (c) 2026 Dave Goel.
- **Lean 4 formalization, Comparator files, notes, and C verifier (`lean/`, `comparator/`, `notes/`, `checks/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0. See [lean/LICENSE](lean/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (40 files: PDF, source archive, lean/, comparator/, supplemental files) | RFC 3161 (DigiCert): `2026-12-20 15:48:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
