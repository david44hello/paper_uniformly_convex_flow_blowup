# Uniformly Convex Gradient Flows Can Lose Differentiability Only from 3D On and Become Unbounded Only from 5D On

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/TTBHC.CHSHD  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25837756  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25737078  
**Hexagon Math:** https://hexagonmath.org/2612.11690

## Abstract

We determine the exact space dimensions in which the L² gradient flow u_t = div DF(Du) of a smooth, uniformly convex integrand F with bounded Hessian can lose differentiability or boundedness in finite time from smooth periodic data, when the target dimension m is unrestricted. Differentiability can fail from dimension three on, and boundedness from dimension five on. On the three-torus we build a solution on [-1, 0] that is uniformly Lipschitz in space and whose trace at t = 0 is not differentiable at the origin. On the five-torus we build a solution on [-1, 0] whose supremum grows like (-t)^(-1/200) as t ↑ 0, with terminal trace of order |x|^(-1/100). Both are unique energy solutions. In lower dimensions, forward energy continuation and a theorem of Nečas and Šverák rule out these singularities. In each computer-assisted construction we start from a backward self-similar profile, place it on the torus using smooth heat solutions, and verify the strict supporting inequalities in exact rational arithmetic.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_uniformly_convex_flow_blowup/tree/main/lean

The Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) formalization in `lean/` proves the two main construction theorems (`Theorem 1.1` for `n >= 3` and `Theorem 1.2` for `n >= 5`) and the Section 5.2 forward energy continuation unconditionally, and proves `Corollary 1.3` (`n >= 1`) conditional on one cited external result assumed as an explicit hypothesis: the interior regularity theorem of Nečas and Šverák (1991, Corollary to Theorem 1, p. 9, parts (i) and (iii)), which is not proved in this repository. All `3` compared declarations (`Theorem 1.1`, `Theorem 1.2`, and `Corollary 1.3`) are checked with Lean 4, `lake comparator` against `RegistryChallenge.lean`, and `nanoda` (`0.4.32`), with no custom axioms (both rational Bernstein certificates are checked inside Lean's kernel). Not formalized: the Discussion (Section 6, including its two open conjectures) and the cited theorem of Nečas and Šverák (1991). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, omissions, and verification instructions.

Theorem numbers as in version 2 of the paper. They are the same as in version 1.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_uniformly_convex_flow_blowup/

## Contents

- `paper/uniformly_convex_flow_blowup_v2.pdf`: the paper (v2, 18 pages).
- `paper/uniformly_convex_flow_blowup_v2.tex`: its LaTeX source.
- `paper/fig1_dimension_thresholds.pdf, paper/fig2_localization_and_profile.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 03:35:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982103** (`2026-12-29 04:13:27 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 15:15:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982480** (`2026-12-31 15:56:53 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (34 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 09:06:37 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 09:06 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_uniformly_convex_flow_blowup/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (40 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 19:50:01 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 19:50 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
