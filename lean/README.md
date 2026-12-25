<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-19-000329](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000329&version=2).**

All main theorems of the paper are proved, given cited theorems from the literature and named external computer checks (both listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_brocard-factorial-powers/
<!-- LIVE-LINKS-END -->

<!-- Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see LICENSE. -->
# Brocard's Problem and Generalized Factorial Powers (Lean 4.35.0)

Standalone Lean `v4.35.0` / Mathlib `v4.35.0` formalization—with a zero-custom-definition pure-Mathlib compared statement (`RegistryChallenge.lean`)—of all four main theorems and analytic reductions of *Brocard's (1876) Problem Solved: Only Three Solutions Exist* ([Concept DOI `10.5281/zenodo.25238880`](https://doi.org/10.5281/zenodo.25238880), public `v6`; numbering unchanged from `v4`).

Theorem numbers as in version 6 of the paper.

## Scope, Cited External Results, and Computer Check

- **Unconditional in Lean (no external inputs):** Pillar 1 (`9` of `14` component targets: `Targets 1–4`, `6–9`, `13`, covering Theorem 1.3(1), Theorem 1.2 `m ∈ {0, 1}` base cases, Proposition 2.2(2) frame identity, local jet-defect vanishing and stability bounds, witness soundness, and `1 ≤ n ≤ 34`), plus the full `8`-module `EMW/` spectral bridge deriving `EMWExternalInput` and `SpectralCoverBounds` (Pillar 2 / `Target 11`) inside Lean from `EMW.EMWPrintedInput`.
- **Two cited external results (explicit theorem hypotheses, not custom Lean axioms):**
  1. **`BKLNWBounds chebyshevTheta`** (`bklnwBounds` in `RegistryChallenge.lean`, `BrocardFactorial/Core.lean`) — explicit Chebyshev bounds of Broadbent, Kadiri, Lumley, Ng, and Wilk (2021), *Math. Comp.*, Corollary 2.1 and Table 15 (`k = 1` at `x > 1` and `x > 5 × 10^6`). Used in Pillars 3 and 4 (`Targets 5, 10, 12, 14`).
  2. **`EMW.EMWPrintedInput`** (`emwPrintedInput` in `RegistryChallenge.lean`, `BrocardFactorial/EMW/Defs.lean`) — existence of prime-indexed commutative rings, subfields, and lifts at each prime `p` satisfying the displayed algebraic, evaluation, containment, and lift laws together with the placewise spectral height inequality eq. `(15.6)` summed over actual finite places `v : HeightOneSpectrum (𝓞 E)`. Intended external realization: OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions* (unpublished December 14, 2026 preprint, pinned at `github:openai/math@d8a83e95f2`, not peer-reviewed and not proved in Lean here). Used in Pillars 2, 3, and 4 (`Targets 5, 10, 11, 12, 14`).
  *(Propositions 2.4, 3.1, 3.2, Theorem 1.3(2)–(3), and Theorem 1.4(1)–(3) — including the asymptotic exponent `5/6 - √(5/8) - ε` and Erdős #936 — are proved from these two cited results only, sweep-free.)*
- **One external computer check (Pillar 4 / `Target 10` only):**
  3. **`FiniteSweepWitnesses 35 100000000 35 100000`** (`finiteSweepWitnesses` in `RegistryChallenge.lean`, `BrocardFactorial/Core.lean`) — modular prime-witness existence on `35 ≤ n ≤ 10^8` (all `20` shifts `1 ≤ |A| ≤ 10`) and `35 ≤ n ≤ 10^5` (`16` odd primes `3 ≤ ℓ ≤ 59`, `σ = ±1`). Checked by computer via the Section 4 deterministic C verifier with recorded zero-survivor transcript in `../checks/brocard_cert_167_output.txt` (not checked inside Lean; witness soundness and `1 ≤ n ≤ 34` are proved unconditionally in Lean). Used solely to assemble the end-to-end finite classifications of Theorem 1.1, Theorem 1.2 (`m ≥ 2`), and Theorem 1.4(4).

## Quick Verification

From this `lean/` directory (with Lean `v4.35.0` via `elan` and Mathlib `v4.35.0` fetched):

```bash
bash scripts/check.sh
```

This checks:
1. `sha256sum -c FROZEN_STATEMENTS_SHA256SUMS` (frozen statements, proof modules, claim map, axiom probe, and comparator config).
2. `python3 -B scripts/audit.py --scan` (zero forbidden constructs across all `.lean` files; sole intentional `sorry` in `RegistryChallenge.lean`).
3. `lake build BrocardFactorial RegistrySolution RegistryChallenge` (cold compilation in `module` mode).
4. `python3 -B scripts/audit.py` (`lake env lean PrintAxioms.lean` confirming all 31 mapped declarations depend strictly on `[propext, Classical.choice, Quot.sound]`).

## Independent Kernel Replay

To replay compiled `.olean` modules through native `leanchecker` and full-export checkers:

```bash
bash scripts/kernel_replay.sh
```

## Layout

- `RegistryChallenge.lean` — Zero-custom-definition pure-Mathlib target theorem `BrocardFactorialTarget.brocard_problem_and_factorial_powers_theorems` (sole intentional `sorry`).
- `RegistrySolution.lean` — Complete proof of `BrocardFactorialTarget.brocard_problem_and_factorial_powers_theorems` from `BrocardFactorial`.
- `comparator.json` — Comparator specification (`definition_names: []`, `enable_nanoda: true`, standard axioms only).
- `BrocardFactorial/` — Pure-Mathlib proof library (`33` modules covering unconditional foundations, the `8`-module `EMW/` directory bridging `EMW.EMWPrintedInput`, Galois cover tower, `p`-adic local jets, in-Lean `SpectralCoverBounds` derivation, sweep-free analytic cutoffs, universal gap, asymptotic exponent, and end-to-end Brocard assembly).
- `CLAIM_MAP.tsv`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS`, `formalization.yaml`, `WHAT_TO_READ.md`.

Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see LICENSE.
