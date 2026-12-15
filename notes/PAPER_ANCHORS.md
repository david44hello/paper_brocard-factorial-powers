# Paper Reference Anchor Table (`BrocardFactorial`)

This lookup table maps the research-manuscript equation and statement numbers cited in
`notes/CLAIM_MAP.tsv` and module docstrings (from `PROOF_BROCARD_FACTORIAL_POWERS_167_v2.00.md`,
SHA-256 `791cdad8`) to the journal paper draft (`paper_167_v1.04.pdf`, `489187d2`, preserving
the `v1.02` `2610310c` / `f9be75e8` numbering) via stable TeX labels.

## Equations

| Research Manuscript | Paper `v1.04` | TeX Label Range |
|---|---|---|
| (1.1) | (1.1) | `eq:brocard` |
| (1.2) | (1.3) | `eq:simple-prod` |
| (1.3)–(1.12) | (1.5)–(1.14) | `eq:TX-def` to `eq:17-triples` |
| (2.1)–(2.8) | (2.1)–(2.8) | `eq:DNH` to `eq:spectral-master` |
| (3.1)–(3.3) | (3.1)–(3.3) | `eq:g0` to `eq:tame-defect` |
| (3.4)–(3.6) | (A.1)–(A.3) | `eq:pole-coord` to `eq:defect-val` |
| (3.7) | (3.4) | `eq:stability` |
| (4.1)–(4.8) | (3.5)–(3.12) | `eq:interval-star` to `eq:stirling-low` |
| (5.1)–(5.5) | (4.1)–(4.5) | `eq:interval-3` to `eq:ell-bound` |
| (6.1) | (4.6) | `eq:prop-gap` |
| (6.2)–(6.8) | (A.4)–(A.10) | `eq:reduce-AX` to `eq:QW-gen` |
| (6.9) | (4.7) | `eq:cor-an` |
| (7.1)–(7.2) | (5.1)–(5.2) | `eq:fermat-test` to `eq:qr-set` |

Note: Equations (1.2) (`eq:intro-identity`) and (1.4) (`eq:erdos-qr`) in `v1.02` are additions
relative to the research manuscript. The three specialized spectral inequalities proved in
`target11_derive_spectral_cover_bounds` correspond to research Eqs. (4.4), (5.3), and
(6.6)+(6.8), which are Paper `v1.02` Eqs. (3.8), (4.3), and (A.8)+(A.10) (`eq:master-bound`,
`eq:Q3-bound`, `eq:W-gen`, `eq:QW-gen`).

## Theorems, Lemmas, Propositions, and Sections

| Research Manuscript | Paper `v1.02` | TeX Label |
|---|---|---|
| Theorems 1.1–1.4, Lemma 2.1, Prop. 2.2, Lemmas 3.1–3.2 | Same numbers | — |
| Lemma 4.1 | Lemma 3.3 | `lem:Q-exact` |
| Proposition 4.2 | Proposition 3.4 | `prop:master` |
| Lemma 4.3 | Lemma 3.5 (Target 5 proves full `v1.04` threshold `T(n) < 0.7416 n` for `n ≥ 61,000,000`) | `lem:telescoping` |
| Proposition 5.1 | Proposition 4.1 | `prop:3full` |
| Proposition 6.1 | Proposition 4.2 (proof in Appendix A) | `prop:universal-gap` |
| Corollary 6.2 | Corollary 4.3 | `cor:an-pm-1` |
| Section 7 | Section 5 and Appendix B | `sec:finite`, `app:finite` |
