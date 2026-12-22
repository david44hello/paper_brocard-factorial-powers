# Paper Reference Anchor Table (`BrocardFactorial`)

This lookup table maps the public `v4` preprint (`paper/brocard_problem_solved_v4.pdf` / `brocard_problem_solved_v4.tex`, preserving the `v1.11` / `v3` numbering) to earlier draft numbers (`v1.04` / `v1.02` and the initial research manuscript) via stable TeX labels.

## Equations

| Public Paper `v4` (`v1.11`–`v4`) | Research Manuscript | Paper `v1.04` | TeX Label Range |
|---|---|---|---|
| (1.1) | (1.1) | (1.1) | `eq:brocard` |
| (1.2) | (1.2) | (1.3) | `eq:simple-prod` |
| (1.6)–(1.15) | (1.3)–(1.12) | (1.5)–(1.14) | `eq:TX-def` to `eq:17-triples` |
| (2.1)–(2.12) | (2.1)–(2.8), (4.4) | (2.1)–(2.8), (3.8) | `eq:DNH` to `eq:master-bound` |
| (2.13)–(2.15) | (4.6)–(4.8) | (3.10)–(3.12) | `eq:tele-exact` to `eq:stirling-low` |
| (3.1)–(3.2) | (5.4)–(5.5) | (4.4)–(4.5) | `eq:2adic-fac` to `eq:ell-bound` |
| (3.3) | (6.1) | (4.6) | `eq:prop-gap` |
| (3.4) | (6.9) | (4.7) | `eq:cor-an` |
| (4.1)–(4.2) | (7.1)–(7.2) | (5.1)–(5.2) | `eq:fermat-test` to `eq:qr-set` |
| (A.1)–(A.10) | (3.1)–(3.7), (4.1)–(4.5), (5.1)–(5.3) | (3.1)–(3.9), (4.1)–(4.3), (A.1)–(A.3) | `eq:g0` to `eq:Q3-bound` |
| (B.1)–(B.7) | (6.2)–(6.8) | (A.4)–(A.10) | `eq:reduce-AX` to `eq:QW-gen` |

Note: The three specialized spectral inequalities proved in `target11_derive_spectral_cover_bounds` are Public Paper `v4` Proposition 2.4 Eq. (2.12) (`eq:master-bound`), Proposition 3.1 Eq. (A.10) (`eq:Q3-bound`), and combined Proposition 3.2 Eqs. (B.5)+(B.7) (`eq:W-gen` + `eq:QW-gen`), corresponding to research Eqs. (4.4), (5.3), and (6.6)+(6.8).

## Theorems, Lemmas, Propositions, and Sections

| Public Paper `v4` (`v1.11`–`v4`) | Research Manuscript | Paper `v1.02` / `v1.04` | TeX Label |
|---|---|---|---|
| Theorems 1.1–1.4, Lemma 2.1, Prop. 2.2 | Same numbers | Same numbers | — |
| Lemma 2.3 | Lemma 3.1 | Lemma 3.1 | `lem:local-data` |
| Proposition 2.4 | Proposition 4.2 | Proposition 3.4 | `prop:master` |
| Lemma 2.5 | Lemma 4.3 | Lemma 3.5 | `lem:telescoping` |
| Appendix A (Lems. A.1–A.2) | Sec. 3.2, Lem. 3.2, Lem. 4.1 | Sec. 3.2, Lem. 3.2, Lem. 3.3 | `lem:stability`, `lem:Q-exact` |
| Proposition 3.1 | Proposition 5.1 | Proposition 4.1 | `prop:3full` |
| Proposition 3.2 (proof in Appendix B) | Proposition 6.1 | Proposition 4.2 (proof in Appendix A) | `prop:universal-gap` |
| Corollary 3.3 | Corollary 6.2 | Corollary 4.3 | `cor:an-pm-1` |
| Section 4, Proposition 4.1, Appendix C | Section 7 | Section 5 and Appendix B | `sec:finite`, `prop:finite`, `app:finite` |
