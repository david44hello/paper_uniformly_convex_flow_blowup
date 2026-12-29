<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The two main construction theorems (Theorems 1.1 and 1.2) and Section 5.2 energy continuation are proved unconditionally with zero custom axioms; Corollary 1.3 is also compared in `RegistryChallenge.lean` with Section 5.2 discharged unconditionally and only one cited literature theorem (`NecasSverakRegularity`, Nečas–Šverák 1991) as an explicit hypothesis.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | proof is valid under Lean's kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 3 compared statements match their stated Lean declarations in RegistryChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_uniformly_convex_flow_blowup/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Uniformly Convex Gradient Flows Can Lose Differentiability Only from 3D On and Become Unbounded Only from 5D On

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_uniformly_convex_flow_blowup).

Theorem numbers as in version 1 of the paper.

## What Is Proved and What Is Assumed

All proofs in the library compile in Lean `v4.37.1` with Mathlib `v4.37.1`, with zero `sorry` and zero custom kernel axioms. Corollary 1.3 takes only the cited literature theorem `NecasSverakRegularity` as an explicit hypothesis, and `RegistryChallenge.lean` holds statements only, with `sorry` in place of the proofs.

| Paper result | Lean declaration | Status | Assumptions |
| --- | --- | --- | --- |
| Theorem 1.1 (loss of differentiability, `n >= 3`, `m = 22`) | `GradientFlowBlowup5D.theorem_1_1_main3` | Proved (compared) | None |
| Theorem 1.2 (finite-time blowup, `n >= 5`, `m = 73`) | `GradientFlowBlowup5D.theorem_1_2_main5` | Proved (compared) | None |
| Corollary 1.3 (sharp dimension thresholds, `n >= 1`) | `GradientFlowBlowup5D.corollary_1_3_sharp` | Proved (compared) | Section 5.2 forward energy continuation is proved unconditionally in Lean and discharged internally; takes only `NecasSverakRegularity` (Nečas–Šverák 1991, Cor. to Thm. 1, p. 9, (i) and (iii)) as an explicit cited hypothesis; the existence implications follow unconditionally from Theorems 1.1 and 1.2 |
| Lemma 2.2 (`n = 3` and `n = 5` instances) | `GradientFlowBlowup5D.lemma_2_2_aux_flux_3d`, `GradientFlowBlowup5D.lemma_2_2_aux_flux_5d` | Proved in library (not compared) | None (`n = 3` on `T^3 x [-1, 0]`; `n = 5` for smooth periodic zero-mean data defined for all real times on `T^5 x R`) |
| Lemma 3.1 (3D quadratic support certificate) | `GradientFlowBlowup5D.lemma_3_1_gap` | Proved in library (not compared) | None |
| Lemma 4.1 (5D Bernstein cone certificate) | `GradientFlowBlowup5D.lemma_4_1_cone_certificate` | Proved in library (not compared) | None |
| Section 5.1 (energy uniqueness, general `(m, n)`) | `GradientFlowBlowup5D.section_5_1_energy_uniqueness` | Proved in library (not compared) | None |
| Section 5.2 (forward energy continuation past `t = 0`, `m, n >= 1`) | `GradientFlowBlowup5D.section_5_2_energy_continuation` | Proved in library (discharged in Corollary 1.3) | None |

**Omissions and scope notes:**
- **Nečas–Šverák (1991, Corollary to Theorem 1, p. 9, parts (i) and (iii)):** Cited literature theorem appearing as the sole explicit typed hypothesis `NecasSverakRegularity` in `GradientFlowBlowup5D.corollary_1_3_sharp` and not used by Theorems 1.1 or 1.2. This regularity theorem is not proved in this repository.
- **Proposition 2.1 and general-`n` Lemma 2.2:** Variants of the localization construction are proved for the two specific profiles (`n = 3`, `m = 22` and `n = 5`, `m = 73`) with particular cutoffs inside the proofs of Theorems 1.1 and 1.2 (and the 3D classical PDE on `(-1, 0)`), not for a general local profile; Lemma 2.2 is proved for `n = 3` and `n = 5` only.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the module map, statement guide, and checker descriptions, and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full line-by-line claim table.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which installs the pinned Lean toolchain in `lean-toolchain`), then from the `lean/` directory run:

```bash
./scripts/check.sh
```

Expected final output:

```text
PASS Build, source scan and mapped declaration audit.
```

To replay the statement comparison with Comparator (requires `comparator` and `nanoda_bin` installed or configured in `comparator.json`):

```bash
./scripts/kernel_replay.sh
```

Expected final output:

```text
Your solution is okay!
PASS Comparator and kernel replay.
```

## Rights

Copyright (C) Dave Goel 2026–now. See [LICENSE](../LICENSE).
