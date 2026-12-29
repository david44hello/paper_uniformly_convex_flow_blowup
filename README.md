# Uniformly Convex Gradient Flows Can Lose Differentiability Only from 3D On and Become Unbounded Only from 5D On

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/TTBHC.CHSHD  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25737079  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25737078

## Abstract

Consider the $L^2$ gradient flow of an integral $\int F(Du)$, where $F$ is a smooth uniformly convex function of the gradient alone, with bounded Hessian, and $u$ is vector-valued. We determine the space dimensions in which such a flow can develop a singularity from smooth periodic data, when the number of components is not restricted. Dimension three is the first in which the solution can lose differentiability, and dimension five is the first in which it can become unbounded. On the three-torus we construct a solution that keeps a uniform spatial Lipschitz bound up to its first singular time, when its spatial trace fails to be differentiable at one point. On the five-torus we construct a solution that becomes unbounded in finite time, and its trace at the blowup time has size comparable to $|x|^{-1/100}$ near one point. Both are the unique energy solutions for their data. In lower dimensions a theorem of Nečas and Šverák excludes these singularities. Each example starts from an explicit backward self-similar profile whose flux we realize by a uniformly convex function. We then remove the boundary by adjoining finitely many smooth solutions of the heat equation. The proof is computer-assisted: the convexity of the two densities rests on finitely many inequalities between rational numbers, checked in exact arithmetic and specified in full in the paper.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_uniformly_convex_flow_blowup/tree/main/lean

The Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) formalization in `lean/` proves the two main construction theorems of version 1 (`Theorem 1.1` for `n >= 3` and `Theorem 1.2` for `n >= 5`) and the Section 5.2 forward energy continuation unconditionally, and proves `Corollary 1.3` (`n >= 1`) conditional on one cited external result assumed as an explicit hypothesis: the interior regularity theorem of Nečas and Šverák (1991, Corollary to Theorem 1, p. 9, parts (i) and (iii)), which is not proved in this repository. All `3` compared declarations (`Theorem 1.1`, `Theorem 1.2`, and `Corollary 1.3`) are checked with Lean 4, `lake comparator` against `RegistryChallenge.lean`, and `nanoda` (`0.4.32`), with no custom axioms (both rational Bernstein certificates are checked inside Lean's kernel). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, omissions, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_uniformly_convex_flow_blowup/

## Contents

- `paper/uniformly_convex_flow_blowup_v1.pdf`: the paper (v1, 13 pages).
- `paper/uniformly_convex_flow_blowup_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 03:35:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982103** (`2026-12-29 04:13:27 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (34 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 09:06:37 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 09:06 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (40 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 19:50:01 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 19:50 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
