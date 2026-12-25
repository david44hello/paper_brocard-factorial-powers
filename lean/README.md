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

Standalone Lean `v4.35.0` / Mathlib `v4.35.0` formalization—with a zero-custom-definition pure-Mathlib compared statement (`RegistryChallenge.lean`)—of all four main theorems and analytic reductions of *Brocard's (1876) Problem Solved: Only Three Solutions Exist* ([Concept DOI `10.5281/zenodo.25238880`](https://doi.org/10.5281/zenodo.25238880), public `v4`).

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
