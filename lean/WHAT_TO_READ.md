# What to Read: Lean 4 Formalization Guide

This guide explains the Lean 4 formalization of version 1 of the paper
*Uniformly Convex Gradient Flows Can Lose Differentiability Only from 3D On and Become Unbounded Only from 5D On*
(Dave Goel, 2026).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Main Statements Compared with Comparator

Three main statements are mirrored in `RegistryChallenge.lean`, proved in `GradientFlowBlowup5D/Paper/Statements.lean` (exported via `RegistrySolution.lean`), and checked with `lake comparator`:

1. **`GradientFlowBlowup5D.theorem_1_1_main3`** (**Theorem 1.1**, `\label{main3}`):
   There exists a single spatial Lipschitz constant `L >= 0` such that for `n = 3` and every `n > 3`, with `m = 22`, there exist a smooth uniformly convex density `F : Mat 22 n -> ℝ` (`0 < lam I <= D^2 F <= Lam I` globally), smooth `(2pi Z)^n`-periodic initial data `u_0` at `t = -1`, and an energy solution `u` on `[-1, 0]` that is unique in `L^2(T^n)` at every time `t in [-1, 0]`, smooth up to both ends away from `({0} x T^{n-3}) x {0}`, globally continuous on `R^n x [-1, 0]`, uniformly spatially Lipschitz with constant `L`, and whose terminal trace `u(., 0)` is not differentiable at any point of `{0} x T^{n-3}`.
   - **Hypotheses:** None. **Axioms:** Lean's three standard axioms only.

2. **`GradientFlowBlowup5D.theorem_1_2_main5`** (**Theorem 1.2**, `\label{main5}`):
   For `n = 5` and every `n > 5`, with `m = 73`, there exist a smooth uniformly convex density `F : Mat 73 n -> ℝ` (`0 < lam I <= D^2 F <= Lam I` globally), smooth `(2pi Z)^n`-periodic initial data `u_0` at `t = -1`, and an energy solution `u` on `[-1, 0]` that is unique in `L^2(T^n)` at every time `t in [-1, 0]`, smooth up to both ends away from `({0} x T^{n-5}) x {0}`, satisfies two-sided blowup bounds `c_1 (-t)^{-1/200} <= norm(u(., t))_infty <= C_1 (-t)^{-1/200}` for `t` in `(t_0, 0)` (stated both via pointwise lower/upper witnesses and `iSup`), and satisfies two-sided terminal trace bounds `c_2 d^{-1/100} <= norm(u(x, 0)) <= C_2 d^{-1/100}` for `0 < d = dist(x, {0} x T^{n-5}) < r_0` with positive constants uniform along `{0} x T^{n-5}` (which may depend on `n`).
   - **Hypotheses:** None. **Axioms:** Lean's three standard axioms only.

3. **`GradientFlowBlowup5D.corollary_1_3_sharp`** (**Corollary 1.3**, `\label{sharp}`):
   Sharp dimension thresholds for all `n >= 1`: among smooth-data energy solutions on `[-1, 0]` that are smooth for `t < 0`, examples whose `t = 0` trace has no differentiable periodic `a.e.` representative exist if and only if `n >= 3`, and examples unbounded on `T^n x [-1, 0)` exist if and only if `n >= 5`.
   - **Hypotheses:** Section 5.2 forward energy continuation (`EnergyContinuationHypothesis`) is proved unconditionally in Lean and discharged internally. The existence implications (`n >= 3` and `n >= 5`) are unconditional (from Theorems 1.1 and 1.2, including `no_diff_rep_of_continuous_not_diff_at_zero`). The nonexistence implications (`n <= 2` and `n <= 4`, including the explicit `n = 1` to `n = 2` reduction by adjoining an inactive variable with quadratic energy) take **only** the single explicit typed literature hypothesis `NecasSverakRegularity` (J. Nečas and V. Šverák, *On regularity of solutions of nonlinear parabolic systems*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 18 (1991), 1–11, Corollary to Theorem 1, p. 9, parts (i) and (iii)), stated in Lean as existence of a `2pi`-periodic continuous representative on `R^n x (-1, 1)` for `m >= 1` and `2 <= n <= 4`, and existence of a `2pi`-periodic smooth (`C^infty`) representative on `R^2 x (-1, 1)` for `m >= 1` and `n = 2`.
   - **Axioms:** Lean's three standard axioms only.

Theorems 1.1 and 1.2 are completely unconditional: they use zero external hypotheses, zero custom axioms, and zero external computer-check hypotheses. Both finite rational Bernstein certificates (Lemmas 3.1 and 4.1) are proved inside Lean's kernel by exact rational arithmetic.

## 2. Additional Results Proved in the Library (Not Compared in `RegistryChallenge.lean`)

The library module `GradientFlowBlowup5D/Paper/Statements.lean` also proves unconditionally:

- **`GradientFlowBlowup5D.lemma_2_2_aux_flux_3d`** (**Lemma 2.2** in `n = 3`): smooth periodic divergence-free `12 x 3` auxiliary flux on `T^3 x [-1, 0]`.
- **`GradientFlowBlowup5D.lemma_2_2_aux_flux_5d`** (**Lemma 2.2** in `n = 5`): smooth periodic divergence-free `30 x 5` auxiliary flux on `T^5 x R`, proved for smooth periodic zero-spatial-mean data `g_mu` defined for all real times `t in R` (stronger input time domain than the closed cylinder `[-1, 0]`; in Theorem 1.2 the localization data extend smoothly to all `t in R`).
- **`GradientFlowBlowup5D.lemma_3_1_gap`** (**Lemma 3.1**, `\label{gap}`): 3D strict quadratic support inequality on the enlarged parameter ball `|v|, |w| <= 1 + delta`.
- **`GradientFlowBlowup5D.lemma_4_1_cone_certificate`** (**Lemma 4.1**, `\label{cone:certificate}`): 5D polynomiality and positivity of `H(s, b)` and `A(s, b, z)`.
- **`GradientFlowBlowup5D.section_5_1_energy_uniqueness`** (**Section 5.1**): `L^2` uniqueness of energy solutions on `[-1, 0]` for general dimensions `(m, n)`.
- **`GradientFlowBlowup5D.section_5_2_energy_continuation`** (**Section 5.2**): unconditional proof of `EnergyContinuationHypothesis` for all `m, n >= 1` and smooth uniformly convex densities `F` (extending any energy solution on `T^n x [-1, 0]` to an energy solution on `T^n x [-1, 1]` with the same initial trace at `t = -1`, via unconditional forward existence `ForwardEnergyFlow.forward_energy_solution` on `T^n x [0, 1]` from arbitrary `L^2(T^n)` initial data and smooth-ramp gluing across `t = 0`).

**Scope note on Proposition 2.1 and Lemma 2.2:** Variants of the localization construction of Proposition 2.1 (`\label{loc}`) are proved for the two specific profiles of the paper (`n = 3`, `m = 22` in `TorusGradFlow/Proofs/GlobalExtension.lean`, with a squared-radius cutoff and the classical equation on `(-1, 0)`; and `n = 5`, `m = 73` in `GradientFlowBlowup5D/Proofs/PeriodicLocalization.lean`, with a particular cutoff) to prove Theorems 1.1 and 1.2, not for a general local profile; Lemma 2.2 (`\label{aux}`) is proved for `n = 3` and `n = 5` only.

## 3. File Map

The support inequalities let each local profile prescribe the flux of a uniformly convex density along its gradient image. Cutting the profile off to make it periodic changes its equation. The auxiliary heat modes provide extra coordinates for the flux correction. Monotonicity then gives uniqueness in the energy class. Adding passive dimensions preserves the spatial Lipschitz bound in the first construction and the two blowup rates in the second.

Continuation makes time zero an interior time, so the cited regularity theorem applies there. Uniqueness identifies the extended solution with the original one in `L²` on the initial interval. Continuity in `L²` identifies the regular representative at time zero with the terminal trace.

The three-dimensional construction in `TorusGradFlow` and the five-dimensional construction form one paper. In version 1 of the paper, the three-dimensional profile is in Section 3.2, the support inequality in Lemma 3.1, and the density in Section 3.4 (labeled Section 2, Lemma 2, and Section 2.2 in the earlier module headings); the Poisson and flux construction is in Section 2.1 (Lemma 2.2) and localization in Section 2 (labeled Section 3.1, Lemma 3, and Sections 3 and 3.2 in the earlier module headings). The claim map uses the published numbering.

- `GradientFlowBlowup5D/Defs.lean`: Public library definitions (`RegistryChallenge.lean` duplicates the subset needed for Theorems 1.1 and 1.2 and Corollary 1.3): matrices, Frobenius/Euclidean norms, `IsPeriodic2Pi`, `torusCell`, `IsOnSingSet3`, `distToSingSet`, `partialX`, `spatialGradAt`, `spatialDivAt`, `fluxOf`, `IsUniformlyConvexDensity`, `IsEnergySolution`, `IsEnergySolutionOn`, `EnergyContinuationHypothesis`, `NecasSverakRegularity`, 5D coefficient inputs `gammaQ`/`muQ`/`gramC`/`coeffB`, and 30 heat modes; the 3D library lemmas also import `TorusGradFlow/Defs.lean`.
- `GradientFlowBlowup5D/Inputs/Witness.lean`: Concrete non-vacuous witnesses verifying that `distToSingSet` matches Euclidean distance on `[-pi, pi]^5`, every auxiliary heat mode is `2pi`-periodic, and the quadratic Dirichlet energy `F(P) = (1/2) |P|^2` satisfies `fluxOf F P = P` and `IsUniformlyConvexDensity m n F 1 1`.
- `GradientFlowBlowup5D/Paper/Statements.lean`: Public statements and proof hookups for all mapped theorems and lemmas.
- `GradientFlowBlowup5D/Proofs/BernsteinCertificate.lean`: Exact rational Bernstein coefficients and positivity proof of Lemma 4.1.
- `GradientFlowBlowup5D/Proofs/LocalProfile.lean`: 5D self-similar profile `U`, `P`, `G` (Section 4.1–4.2).
- `GradientFlowBlowup5D/Proofs/ConvexEnvelope.lean`: Supporting-paraboloid envelope `H` and implicit-function smoothness near the gradient cone (Section 4.4).
- `GradientFlowBlowup5D/Proofs/GlobalSmoothing.lean`: Symmetric translation averaging on `Mat 43 5 x R` at variable scale `d * sqrt(|X|^2 + 1)`, directional cutoff blending, and linear-term subtraction on the `(X, 1)` slice producing `F_0` with `DF_0(0) = 0` and global Hessian bounds (Section 4.4).
- `GradientFlowBlowup5D/Proofs/AuxFlux.lean`: Divergence-free `30 x 5` auxiliary flux via skew matrices supported on the first 18 of 30 heat modes (Lemma 2.2 in 5D).
- `GradientFlowBlowup5D/Proofs/PeriodicLocalization.lean`: 5D cutoff repair, tubular extension, truncation, and global density `F` on `Mat 73 5` for the periodic solution on `T^5` (Proposition 2.1 variant in 5D).
- `GradientFlowBlowup5D/Proofs/EnergyUniqueness.lean`: General `(m, n)` energy uniqueness via smooth time cutoffs, Fourier modes, Parseval's identity, and monotonicity (Section 5.1).
- `GradientFlowBlowup5D/Proofs/WeakCompactness.lean`: Elementary weak sequential compactness and weak lower semicontinuity of the squared norm in real Hilbert spaces with a countable orthonormal basis.
- `GradientFlowBlowup5D/Proofs/FourierBasis.lean`: Explicit real orthonormal Fourier `HilbertBasis` on `T^n` and `T^n x (0, 1)`, periodic `wrapToCell` retraction, periodic integration by parts, and time-integrated Parseval helpers.
- `GradientFlowBlowup5D/Proofs/GalerkinODE.lean`: Global existence for dissipative Lipschitz ODEs on `[0, 1]` and finite-dimensional Fourier–Galerkin approximations with exact energy identity, uniform `L^2` bounds, and modewise IBP.
- `GradientFlowBlowup5D/Proofs/ForwardEnergyFlow.lean`: Forward energy solution existence on `T^n x [0, 1]` from arbitrary `L^2(T^n)` initial data via Galerkin weak limit, Hilbert-triple continuity/energy identity, Minty's monotonicity trick, and constant-flux unshifting.
- `GradientFlowBlowup5D/Proofs/EnergyGluing.lean`: Gluing energy solutions on `[-1, 0]` and `[0, 1]` across `t = 0` via smooth time-cutoff ramps.
- `GradientFlowBlowup5D/Proofs/EnergyContinuation.lean`: Unconditional proof `energy_continuation_proved : EnergyContinuationHypothesis` (Section 5.2).
- `GradientFlowBlowup5D/Proofs/BlowupAndHigherDim.lean`: Assembly of Theorem 1.2 for `n = 5` and passive-dimension extension to all `n > 5`, including temporal and spatial blowup rates.
- `TorusGradFlow/{Defs.lean,Proofs/{LocalProfile,LocalDensity,PeriodicPoisson,AuxiliaryFlux,GlobalExtension}.lean}`: Complete 3D local profile, Bernstein support certificate (Lemma 3.1), convex extension, periodic Poisson solver, `12 x 3` auxiliary flux (Lemma 2.2 in 3D), and classical global periodic 3D solution (`m = 22`).
- `GradientFlowBlowup5D/Proofs/Bridge3D.lean`: Bridges the 3D classical solution into `GradientFlowBlowup5D.IsEnergySolution`, proves the uniform-`L` passive-dimension extension for all `n >= 3`, and closes Theorem 1.1.
- `GradientFlowBlowup5D/Proofs/Corollary13.lean`: Proves Corollary 1.3 from Theorems 1.1 and 1.2, `EnergyContinuationHypothesis` (discharged unconditionally via `energy_continuation_proved`), and `NecasSverakRegularity`, including the `n = 1` to `n = 2` reduction.
- `RegistryChallenge.lean` / `RegistrySolution.lean` / `comparator.json`: Comparator challenge, solution, and configuration for Theorems 1.1 and 1.2 and Corollary 1.3.
- `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `scripts/audit.py`, `scripts/check.sh`, `scripts/kernel_replay.sh`: Automated build, source scan, axiom audit, and Comparator replay scripts.

## 4. Dependencies and Proof Checkers

This development depends solely on Lean 4 (`v4.37.1`) and Mathlib (`v4.37.1`), using standard Mathlib analysis, calculus, Fourier series on `AddCircle`, measure theory, Bochner integration, and polynomial arithmetic.

What each verification step checks:
- **Lean 4 kernel (`lake build`) and axiom audit (`PrintAxioms.lean`, `scripts/audit.py`):** Lean elaborates and kernel-checks the library; `PrintAxioms.lean` prints the axiom dependencies and `scripts/audit.py` verifies that all mapped declarations depend only on Lean's three standard axioms.
- **`lake comparator`:** Independently verifies that the proved declarations in `RegistrySolution` match the exact types and definitions in `RegistryChallenge` with no extra axioms or edited definitions.
- **External kernel replay (`nanoda`):** The configured external kernel replay in `comparator.json` and `scripts/kernel_replay.sh` uses `nanoda` to re-check the exported proof terms from scratch without trusting Lean's elaborator or default kernel.
