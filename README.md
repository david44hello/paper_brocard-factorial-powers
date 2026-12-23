# Brocard's (1876) Problem Solved: Only Three Solutions Exist

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Paper Edition:** `v6` (First version: December 15, 2026 UTC; `v6`: December 23, 2026 UTC)  
**Master Record:** [mathpreprints.org/CYVNV.KFLXK](https://mathpreprints.org/CYVNV.KFLXK)  
**Preprint:** [Zenodo (`v6`): 10.5281/zenodo.25547727](https://doi.org/10.5281/zenodo.25547727) · [Zenodo (`v5`): 10.5281/zenodo.25522554](https://doi.org/10.5281/zenodo.25522554) · [Zenodo (`v4`): 10.5281/zenodo.25455362](https://doi.org/10.5281/zenodo.25455362) · [Zenodo (`v3`): 10.5281/zenodo.25434338](https://doi.org/10.5281/zenodo.25434338) · [Zenodo (`v1`): 10.5281/zenodo.25238881](https://doi.org/10.5281/zenodo.25238881) · [Zenodo (latest version): 10.5281/zenodo.25238880](https://doi.org/10.5281/zenodo.25238880) · [Hexagon: 2612.02373](https://hexagonmath.org/2612.02373)  
**Historical Links (earlier `v1.11` / `v4` Lean edition):** [Palomar Registry (`v1`): PALOMAR-2026-12-19-000329](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000329&version=1) · [Archived `v1.11` Lean tree](https://github.com/david44hello/paper_brocard-factorial-powers/tree/v1.11/lean)  
**Current Lean 4 Formalization (this revision):** `lean/` (`33` modules under `lean/BrocardFactorial/`, including `8` in `EMW/`, covering `14` statement-locked headline targets)

## Abstract

We solve Brocard's 1876 problem, posed independently by Ramanujan in 1913: the only pairs of positive integers $`(n, m)`$ satisfying $`n! + 1 = m^2`$ are $`(4, 5)`$, $`(5, 11)`$, and $`(7, 71)`$. Earlier searches checked $`n \le 10^9`$. Using a twelfth-root construction over $`\mathbb{Q}(\sqrt{3})`$ isolating one sign in the quadratic spectral height method, we bound the product of prime factors of multiplicity one in $`n! \pm 1`$. This forces $`n < 9.3 \times 10^7`$ whenever $`n! \pm 1`$ is powerful (every prime factor divides it at least twice), overlapping the verified range, confirmed independently to $`10^8`$. When every prime factor has multiplicity at least three, we obtain $`n < 10^5`$, classifying $`n! \pm 1 = m^k`$ ($`k \ge 2`$). The method gives explicit cutoffs for Erdős's 1976 problem on powerful values of $`2^n \pm 1`$ and $`n! \pm 1`$, proves $`|M - n!| > (n!)^{1/10000}`$ for powerful $`M \ge 1`$ and $`n \ge 10^8`$, and classifies $`n! + A = m^2`$ across $`1 \le |A| \le 10`$ for all twenty nonzero integers.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_brocard-factorial-powers/tree/v6/lean (checked with lake comparator using nanoda 0.4.32). 9 of 14 checked statements (Targets 1-4, 6-9, and 13, including Theorem 1.3(1), the m in {0, 1} base cases of Theorem 1.2, Proposition 2.2, the local defect and stability bounds, witness soundness, and 1 <= n <= 34) are proved unconditionally, and 5 (Targets 5, 10, 11, 12, and 14) are proved from two cited external results (Broadbent-Kadiri-Lumley-Ng-Wilk 2021, Corollary 2.1 and Table 15, and the prime-indexed commutative rings, subfield and lift data, and placewise spectral height inequality (15.6) of OpenAI, unpublished December 14, 2026 preprint, not peer-reviewed) plus one computer search of our own (Target 10 only), all passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Proposition 2.4, Proposition 3.1, Proposition 3.2, Theorem 1.3(2)-(3), and Theorem 1.4(1)-(2) (including the asymptotic exponent 5/6 - sqrt(5/8) - eps, Targets 5, 11, 12, and 14), as well as Theorem 1.4(3) (Target 8 combined with Target 11, assembled sweep-free inside Target 10), are proved from those two cited results only. Theorem 1.1, Theorem 1.2 (m >= 2), and Theorem 1.4(4) (Target 10 only) are proved from those two cited results together with the Section 4 modular prime-witness computer search on 35 <= n <= 10^8 (twenty shifts) and 35 <= n <= 10^5 (sixteen odd primes), not checked by Lean and archived as a transcript in checks/.

## Preprint & Verification Files

- `paper/brocard_problem_solved_v6.pdf` — Preprint manuscript (`v6`, 20 pages; MD5 `787b3e76e356c4b9c0d6ab76ab1c0f01`). The initial `v1` release remains preserved at historical tag [`v1.11`](https://github.com/david44hello/paper_brocard-factorial-powers/tree/v1.11).
- `paper/brocard_problem_solved_v6.tex` — Complete standalone LaTeX source for `v6` (MD5 `f258a4d6d87794c75db44e3dd23ecd54`).
- `checks/brocard_cert_167_output.txt` — Recorded zero-survivor verification transcript (`35 ≤ n ≤ 10^8` for all twenty shifts `1 ≤ |A| ≤ 10`, and `35 ≤ n ≤ 10^5` for `16` odd primes `3 ≤ ℓ ≤ 59`, zero survivors; the historical C verifier remains archived at prior tags `v1.11`–`v4`).
- `lean/`, `comparator/`, `notes/` — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode) formalization (`33` modules under `lean/BrocardFactorial/`) and Lake Comparator challenge (`14` statement-locked headline targets + `3` consistency witnesses).
- `CITATION.cff` — Citation metadata (CFF 1.2.0).
- `SHA256SUMS` — SHA-256 checksums for preprint, verification transcript, and root metadata files.

---

## Lean 4 Formalization (`BrocardFactorial`)

All **14 statement-locked headline targets**, the `8`-module `EMW/` spectral bridge, supporting Galois/local-jet modules (`33` modules total under `lean/BrocardFactorial/`), and **3 `Core.lean` consistency witnesses** compile in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode) with zero errors and no custom Lean axioms.

*(Numbering note: the Paper Anchor column below uses the exact section, theorem, proposition, lemma, and equation numbering of `paper/brocard_problem_solved_v6.pdf` (unchanged from `v4`). See `notes/PAPER_ANCHORS.md` for the full crosswalk to earlier research-draft labels.)*

### Overview of Targets (14 / 14)

| # | Theorem | Paper Anchor (`v6`) | Scope Class | Summary |
|---:|---|---|---|---|
| 1 | `target1_spectral_constants_and_simple_primes` | §1 (1.2), Thm. 1.3(2), Lem. A.2 (A.6), Prop. 3.1 (A.9), Prop. 3.2, Cor. 3.3 | Unconditional | `IsPowerful ↔ 1 ≤ M ∧ simplePrimeProd M = 1`, exact closed forms `Q* = 1 - √(5/8) > 40/191`, `Q₃ = (4√(8/9) - 2)/7`, `Q₃ - 1/6 > 43/500`, and logarithmic constant bounds |
| 2 | `target2_telescoping_legendre_and_factorial_log` | Thm. 1.3(1) (1.8), Lem. 2.5 (2.13), (2.15), Lem. 2.3, App. A, §3.1, Cor. 3.3 | Unconditional | Exact telescoping Legendre bound `T(n) ≤ (11/12) θ(n) - (1/12) ∑_{r=2}^{12} θ(n/r)`, `n(log n - 1) < log(n!)`, harmonic sum `58301/27720`, `v₂(n!) ≥ 30, v₃(n!) ≥ 18` (`n ≥ 100`), `n ≤ 2 v₂(n!)` (`n ≥ 8`), `T_{a^n} = 0` (`a ≥ 2, n ≥ 12`) |
| 3 | `target3_higher_power_two_adic_and_small_n_exact` | §3.1 (3.1)–(3.2), Prop. 4.1(1), (1.15), end of §4 | Unconditional | 2-adic odd-prime exponent bound `ℓ ≤ 43` (`8 ≤ n < 10^5`), `n! - 1 ≠ m²` (`n ≥ 4`), mod-24/mod-5 filter (`A ∈ {1,4,9}`), and exact kernel-checked classification of `1 ≤ n ≤ 34` across all `20` shifts (`17` triples) and all `n! ± 1 = m^k` (`m, k ≥ 2`) |
| 4 | `target4_modular_witness_soundness_and_qr_card` | §4 (4.1)–(4.2), §3.1 | Unconditional | Soundness of `IsSquareModWitness` and `IsOddPowerModWitness` (Fermat in `ZMod p`), exact QR characterization & cardinality `(p + 1) / 2`, and power reduction `m^k` (`m, k ≥ 2`) to square or odd prime power |
| 5 | `target5_thm13_and_prop51_explicit_cutoffs` | Lem. 2.1(1), Lem. 2.5 (2.14), Thm. 1.3(2)–(3) (1.9)–(1.10), Prop. 3.1 | Quantitative reduction (sweep-free) | Given `BKLNWBounds chebyshevTheta` and `EMW.EMWPrintedInput`: prime in `(n/2, n]` (`¬ IsPowerful n!`, `n ≥ 100`), `T(n) < 0.7416 n` (`n ≥ 6.1 × 10^7`), Eqs. (1.9)–(1.10), and cutoffs `n < 9.3 × 10^7` (powerful) and `n < 10^5` (3-full) |
| 6 | `target6_galois_orbit_frame_and_split_height` | §§2.1–2.2 (2.3)–(2.4), Lem. 2.1(3), Prop. 2.2 (2.8) | Unconditional | `ζ₁₂` identities, `det P₀ = -i`, conjugation row-swap symmetry, injectivity of the `24` explicit split ratios, exact `2 × 2` Hermitian identity frame `H_fr = I₂`, and scalar split-height sum (2.8) |
| 7 | `target7_local_defect_and_stability_margin` | §2.1 (2.5), Lem. 2.3, Lems. A.1–A.2 (A.1), (A.4), (A.7), Prop. 3.1 (A.10), App. B Step 3 | Unconditional | Local jet-defect case analysis (`p > 3`, `p = 2`, `p = 3`), wild-prime inactive bound `(5/2) log 2 + (3/2) log 3 < 4`, stability margins `ρ > R*/2, R₃/2`, and archimedean ceilings `< 4` |
| 8 | `target8_universal_gap_reduction_and_erdos_936` | Prop. 3.2 (3.3), App. B Steps 3–4 (B.5) & (B.7), Cor. 3.3 (3.4), Thm. 1.4(3) (1.14) | Unconditional (implications) | Inactive prime-loss inequality for `p > 3, p ∣ (X/g)U`, derivation of Eq. (3.3) from combined (B.5)+(B.7), and Corollary 3.3 chain `0 < (49/240) n log a - 191/2 ≤ log P(a^n ± 1)` and `¬ IsPowerful (a^n ± 1)` for integers `a ≥ 2` and `n ≥ 1000`, for both signs |
| 9 | `target9_power_scale_gap_and_log_cutoff` | Thm. 1.4(2) (1.12)–(1.13), §3.2 | Unconditional (implications) | Power-scale gap chain `(n!)^{1/10000} < (n!)^{Q*-1/6} exp(-T(n)-20) ≤ \|M - n!\|`, uniform logarithmic cutoff `n < max(10^8, 1000 log \|A\|)` (`m ≥ 0, k ≥ 2`), and `1000 log \|A\| < 10^8` for `1 ≤ \|A\| ≤ 10` |
| 10 | `target10_brocard_generalized_powers_and_shift_classification` | Thms. 1.1 (1.7), 1.2 (`m ≥ 2`), 1.4(2)–(4) (1.12), (1.14)–(1.15), Prop. 4.1, App. C Table 2 | Proved given cited inputs + §4 computer check | End-to-end assembly of Brocard's problem (`n! + 1 = m²`), generalized factorial powers (`n! ± 1 = m^k`, `m, k ≥ 2`), short power-scale gap & Erdős `#936` (`a ≥ 2, n ≥ 1000`, both signs; sweep-free inside `BrocardAssembly.lean`), and exact `17` triples across all `20` shifts `1 ≤ \|A\| ≤ 10` from the two cited inputs plus `FiniteSweepWitnesses` (Target 10 only) |
| 11 | `target11_derive_spectral_cover_bounds` | Prop. 2.4 (2.12), Prop. 3.1 via (A.10), Prop. 3.2 via (B.5)+(B.7) | Quantitative reduction (sweep-free) | Derives `EMWExternalInput` and all three specialized `SpectralCoverBounds` clauses inside Lean from `EMW.EMWPrintedInput` via `EMW.Assembly`, `CoverFieldTower`, and `LocalJetAndDefects` |
| 12 | `target12_theorem14_universal_gap_and_full_cutoff` | Thm. 1.4(1)–(2) (1.11)–(1.13), Prop. 3.2 (3.3), §3.2, App. B | Quantitative reduction (sweep-free) | Explicit universal gap inequality (1.11)/(3.3) for all `X ≥ 2, log X ≥ 600`, full power-scale gap chain (1.12), and uniform logarithmic cutoff (1.13) (`m ≥ 0, k ≥ 2`) from `BKLNWBounds` and `EMW.EMWPrintedInput` (no finite sweep) |
| 13 | `target13_theorem12_base_cases_zero_one` | Thm. 1.2 (`m ∈ {0, 1}` base cases) | Unconditional | Exact classification of `n! ± 1 = m^k` for `n ≥ 1`, `m ∈ {0, 1}`, `k ≥ 2`: `1! - 1 = 0^k` and `2! - 1 = 1^k` only |
| 14 | `target14_theorem14_asymptotic_powerful_gap` | Thm. 1.4(2) asymptotic exponent | Quantitative reduction (sweep-free) | For every `ε > 0`, eventually `\|M - n!\| ≥ (n!)^{5/6 - √(5/8) - ε}` for all positive powerful `M`, from `BKLNWBounds` and `EMW.EMWPrintedInput` (no finite sweep) |

### Scope Boundaries, Cited Results, and Separate Computer Check

Both the prime-indexed spectral interface (`EMWExternalInput`, proved in `EMW/Assembly.lean` via `EMW/FieldSetup.lean`, `EMW/GaloisCosets.lean`, `EMW/PlacesAndNorms.lean`, `EMW/SplitHeight.lean`, `EMW/ScoreIntegral.lean`, `EMW/WedgeStability.lean`, and `JetTransfer.lean`) and this paper's specialized spectral inequalities (`SpectralCoverBounds`, proved in `target11_derive_spectral_cover_bounds`) are **proved inside Lean**.

The analytic reductions (`target5`, `target11`, `target12`, `target14`) depend only on **two cited external results** stated as explicit hypotheses:

1. **`BKLNWBounds chebyshevTheta`** (`Core.lean`) — explicit Chebyshev bounds of Broadbent–Kadiri–Lumley–Ng–Wilk (Cor. 2.1 and Table 15, `k = 1` at real `x > 1` and `x > 5 × 10^6`).
2. **`EMW.EMWPrintedInput`** (`EMW/Defs.lean`) — existence of prime-indexed commutative rings, subfields, and lifts at each prime `p` satisfying the displayed algebraic, evaluation, containment, and lift laws together with the placewise spectral height inequality eq. `(15.6)` for those same data summed over actual finite places `v : HeightOneSpectrum (𝓞 E)`. Its intended external realization is `[OAI26emw]` (`Lemma 2.7`, `Def. 2.8`, `§15.4`, `Theorem 3.5`, `Def. 3.6`, `Lemma 15.9`, unpublished December 14, 2026 preprint, not peer-reviewed and not proved in Lean here). All prime-sum, Galois-coset, split-height, wedge/stability (`Lemma 15.8`), score-integral (`Lemma 15.10`), and transfer (`Lemma 15.12`) steps are proved inside Lean.

Separately, **only `target10`** takes one additional hypothesis representing the paper's Section 4 finite computation:

3. **`FiniteSweepWitnesses 35 100000000 35 100000`** (`Core.lean`, **Target 10 only**; Targets `1–9` and `11–14` do NOT need it) — inclusive modular prime-witness existence on $`35 \le n \le 10^8`$ (all $`20`$ shifts $`1 \le |A| \le 10`$) and $`35 \le n \le 10^5`$ ($`16`$ odd primes $`3 \le \ell \le 59`$, $`\sigma = \pm 1`$). This range is **checked by computer** via the Section 4 deterministic modular prime-witness sweep (archived in prior release tags `v1.11`–`v4`) with saved transcript `checks/brocard_cert_167_output.txt` (Section 4, Proposition 4.1, Appendix C Table 2), and the finite-range classifications in `target10` are **proved given that check**. The soundness of both witness types is proved unconditionally in Target 4, and the small range $`1 \le n \le 34`$ is classified unconditionally inside the Lean kernel in Target 3.

Small-range consistency witnesses are proved in `lean/BrocardFactorial/ConsistencyWitnesses.lean`. Detailed per-target scope disclosures live in `notes/CLAIM_MAP.tsv` and the accompanying reading guide in `notes/`.

### How to Verify

From the repository root (note: native `leanchecker` replay peaks around `7.51 GiB` RAM at `LEAN_NUM_THREADS=2`):

```bash
sha256sum -c notes/FROZEN_STATEMENTS_SHA256SUMS && (cd lean && lake build BrocardFactorial && lake env lean PrintAxioms.lean && LEAN_NUM_THREADS=2 lake env leanchecker --verbose BrocardFactorial)
```

To verify definitional declaration-type equality between `comparator/Challenge.lean` and the compiled `BrocardFactorial` library with Lake Comparator, assemble a comparator workspace containing `comparator/Challenge.lean`, `comparator/comparator.json`, `comparator/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `lean/BrocardFactorial.lean`, and `lean/BrocardFactorial/`, and run:

```bash
lake --no-cache comparator --config=comparator.json
```

To verify the pinned Section 4 computer-check transcript records all `22` square passes and all `16` odd-prime passes with zero survivors:

```bash
sha256sum -c SHA256SUMS && grep -q "Total higher-power survivors (n in \[35, 10\^5\], 3 <= ell <= 59): 0" checks/brocard_cert_167_output.txt && test "$(grep -c 'tested=99999966 eliminated=99999966 survivors=0' checks/brocard_cert_167_output.txt)" -eq 22 && ! grep -q "SURVIVOR" checks/brocard_cert_167_output.txt && grep -q "^ALL_CHECKS_COMPLETE$" checks/brocard_cert_167_output.txt && echo "ZERO_SURVIVORS_OK"
```

---

## Rights and Licensing

- **Preprint manuscript (`paper/brocard_problem_solved_v6.pdf`, `paper/brocard_problem_solved_v5.tex`):** All rights reserved. Copyright (c) 2026 Dave Goel.
- **Lean 4 formalization, Comparator files, notes, and verification transcript (`lean/`, `comparator/`, `notes/`, `checks/`):** Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0. See [lean/LICENSE](lean/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_brocard-factorial-powers/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_brocard-factorial-powers/tree/main/timestamps/v4/SHA256SUMS.txt) (40 files: PDF, source archive, lean/, comparator/, supplemental files) | RFC 3161 (DigiCert): `2026-12-20 15:48:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_brocard-factorial-powers/tree/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_brocard-factorial-powers/tree/main/timestamps/v5/SHA256SUMS.txt) (46 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 11:26:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981169** (`2026-12-22 11:31:36 UTC`)
- **`v6`** — [`timestamps/v6/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_brocard-factorial-powers/tree/main/timestamps/v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v6/SHA256SUMS.txt`](https://github.com/david44hello/paper_brocard-factorial-powers/tree/main/timestamps/v6/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 00:28:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981252** (`2026-12-23 00:38:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

