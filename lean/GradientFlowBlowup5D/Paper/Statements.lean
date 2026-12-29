-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import TorusGradFlow.Defs
public import GradientFlowBlowup5D.Proofs.BernsteinCertificate
public import GradientFlowBlowup5D.Proofs.AuxFlux
public import GradientFlowBlowup5D.Proofs.EnergyUniqueness
public import GradientFlowBlowup5D.Proofs.BlowupAndHigherDim
public import GradientFlowBlowup5D.Proofs.Bridge3D
public import GradientFlowBlowup5D.Proofs.EnergyContinuation
public import GradientFlowBlowup5D.Proofs.Corollary13
public import TorusGradFlow.Proofs.LocalProfile
public import TorusGradFlow.Proofs.AuxiliaryFlux

/-!
# Statements of Main Results (Version 1)

This module collects the formal statements matching version 1 of the paper
(*Uniformly Convex Gradient Flows Can Lose Differentiability Only from 3D On and Become
Unbounded Only from 5D On*):

1. `theorem_1_1_main3` (Theorem 1.1, `\label{main3}`, unconditional): finite-time loss of
   differentiability on $\mathbb{T}^n$ for $n = 3$ and every $n > 3$ with $m = 22$ and a
   dimension-independent spatial Lipschitz bound.
2. `theorem_1_2_main5` (Theorem 1.2, `\label{main5}`, unconditional): finite-time $L^\infty$
   blowup on $\mathbb{T}^n$ for $n = 5$ and every $n > 5$ with $m = 73$, exact blowup rate
   $(-t)^{-1/200}$, and exact terminal trace rate $\operatorname{dist}(x, \{0\} \times
   \mathbb{T}^{n-5})^{-1/100}$.
3. `corollary_1_3_sharp` (Corollary 1.3, `\label{sharp}`, proved with Section 5.2 energy
   continuation discharged unconditionally inside Lean, taking only the cited theorem
   `NecasSverakRegularity` from Nečas–Šverák 1991, Corollary to Theorem 1, p. 9, parts (i)
   and (iii)): sharp dimension thresholds $n \ge 3$ and $n \ge 5$.
4. Supporting results proved in the library: `lemma_2_2_aux_flux_3d` (Lemma 2.2 in $n = 3$),
   `lemma_2_2_aux_flux_5d` (Lemma 2.2 in $n = 5$), `lemma_3_1_gap` (Lemma 3.1),
   `lemma_4_1_cone_certificate` (Lemma 4.1), `section_5_1_energy_uniqueness` (Section 5.1),
   and `section_5_2_energy_continuation` (Section 5.2).

The comments in this library are brief guides; the Lean statements themselves are authoritative.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

namespace GradientFlowBlowup5D

/-- **Theorem 1.1** (`\label{main3}`, Loss of differentiability from dimension three on —
unconditional, zero external hypotheses):
There exists a uniform spatial Lipschitz constant $L \ge 0$ such that for $n = 3$ and every
$n > 3$, with $m = 22$, there exist a smooth uniformly convex density
$F \in C^\infty(\mathbb{R}^{22 \times n})$ with $0 < \lambda I \le D^2 F \le \Lambda I$ globally,
smooth $(2\pi\mathbb{Z})^n$-periodic initial data $u_0$ at $t = -1$, and an energy solution $u$
on $[-1, 0]$ such that:
1. $u$ is the unique energy solution on $[-1, 0]$ with initial trace $u_0$ (unique in
   $L^2(\mathbb{T}^n)$ at every $t \in [-1, 0]$);
2. $u$ is smooth up to both ends $[-1, 0]$ away from $(\{0\} \times \mathbb{T}^{n-3}) \times \{0\}$;
3. $u$ is continuous everywhere on $\mathbb{R}^n \times [-1, 0]$;
4. $u$ is uniformly Lipschitz in space on $[-1, 0]$ with the dimension-independent constant $L$;
5. the trace $u(\cdot, 0)$ fails to be differentiable at every point of
   $\{0\} \times \mathbb{T}^{n-3}$ (in particular at the origin when $n = 3$). -/
theorem theorem_1_1_main3 :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (hn : 3 ≤ n),
        ∃ (lam Lam : ℝ) (F : Mat 22 n → ℝ)
          (u₀ : (Fin n → ℝ) → (Fin 22 → ℝ))
          (u : (Fin n → ℝ) → ℝ → (Fin 22 → ℝ)),
          IsUniformlyConvexDensity 22 n F lam Lam ∧
          ContDiff ℝ ∞ u₀ ∧
          IsPeriodic2Pi n u₀ ∧
          IsEnergySolution 22 n F u₀ u ∧
          (∀ u', IsEnergySolution 22 n F u₀ u' →
            ∀ t ∈ Set.Icc (-1 : ℝ) 0,
              ∫ x in torusCell n, vecNormSq (u' x t - u x t) = 0) ∧
          ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
            {p : (Fin n → ℝ) × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(IsOnSingSet3 hn p.1 ∧ p.2 = 0)} ∧
          ContinuousOn (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0) ∧
          (∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ x y : Fin n → ℝ,
            vecNorm (u x t - u y t) ≤ L * vecNorm (x - y)) ∧
          (∀ x : Fin n → ℝ, IsOnSingSet3 hn x →
            ¬ DifferentiableAt ℝ (fun y => u y 0) x) :=
  Proofs.theorem_1_1_main3_proved

/-- **Theorem 1.2** (`\label{main5}`, Blowup from dimension five on — unconditional, zero external
hypotheses):
For $n = 5$ and every $n > 5$, with $m = 73$, there exist a smooth uniformly convex density
$F \in C^\infty(\mathbb{R}^{73 \times n})$ with $0 < \lambda I \le D^2 F \le \Lambda I$ globally,
smooth $(2\pi\mathbb{Z})^n$-periodic initial data $u_0$ at $t = -1$, and an energy solution $u$
on $[-1, 0]$ such that:
1. $u$ is the unique energy solution on $[-1, 0]$ with initial trace $u_0$ (unique in
   $L^2(\mathbb{T}^n)$ at every $t \in [-1, 0]$);
2. $u$ is smooth up to both ends $[-1, 0]$ away from $(\{0\} \times \mathbb{T}^{n-5}) \times \{0\}$;
3. $\|u(\cdot, t)\|_\infty \asymp (-t)^{-1/200}$ as $t \uparrow 0$;
4. $|u(x, 0)| \asymp \operatorname{dist}(x, \{0\} \times \mathbb{T}^{n-5})^{-1/100}$ for
   $0 < \operatorname{dist}(x, \{0\} \times \mathbb{T}^{n-5}) \ll 1$, uniformly along
   $\{0\} \times \mathbb{T}^{n-5}$. -/
theorem theorem_1_2_main5 (n : ℕ) (hn : 5 ≤ n) :
    ∃ (lam Lam : ℝ) (F : Mat 73 n → ℝ)
      (u₀ : (Fin n → ℝ) → (Fin 73 → ℝ))
      (u : (Fin n → ℝ) → ℝ → (Fin 73 → ℝ)),
      IsUniformlyConvexDensity 73 n F lam Lam ∧
      ContDiff ℝ ∞ u₀ ∧
      IsPeriodic2Pi n u₀ ∧
      IsEnergySolution 73 n F u₀ u ∧
      (∀ u', IsEnergySolution 73 n F u₀ u' →
        ∀ t ∈ Set.Icc (-1 : ℝ) 0,
          ∫ x in torusCell n, vecNormSq (u' x t - u x t) = 0) ∧
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
        {p : (Fin n → ℝ) × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(distToSingSet hn p.1 = 0 ∧ p.2 = 0)} ∧
      (∃ (c₁ C₁ t₀ : ℝ), 0 < c₁ ∧ c₁ ≤ C₁ ∧ -1 ≤ t₀ ∧ t₀ < 0 ∧
        ∀ t ∈ Set.Ioo t₀ 0,
          (∃ x : Fin n → ℝ, c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ vecNorm (u x t)) ∧
          (∀ x : Fin n → ℝ, vecNorm (u x t) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200)) ∧
          c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ (⨆ x : Fin n → ℝ, vecNorm (u x t)) ∧
          (⨆ x : Fin n → ℝ, vecNorm (u x t)) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200)) ∧
      (∃ (c₂ C₂ r₀ : ℝ), 0 < c₂ ∧ c₂ ≤ C₂ ∧ 0 < r₀ ∧
        ∀ x : Fin n → ℝ, 0 < distToSingSet hn x → distToSingSet hn x < r₀ →
          c₂ * (distToSingSet hn x) ^ (-(1 : ℝ) / 100) ≤ vecNorm (u x 0) ∧
          vecNorm (u x 0) ≤ C₂ * (distToSingSet hn x) ^ (-(1 : ℝ) / 100)) :=
  theorem_1_proved n hn

/-- **Corollary 1.3** (`\label{sharp}`). The proof supplies Section 5.2 forward
energy continuation internally. It uses only the cited interior regularity
premise `NecasSverakRegularity` from Nečas–Šverák 1991, Corollary to Theorem 1, p. 9, parts (i)
and (iii) for nonexistence. Both existence implications are unconditional.
For every $n \ge 1$:
- **(i)** There exist $m \ge 1$, a smooth uniformly convex density $F$, and smooth periodic data
  at $t = -1$ whose energy solution on $[-1, 0]$ is smooth for $t < 0$ and has a trace at $t = 0$
  without a differentiable periodic representative, if and only if $n \ge 3$.
- **(ii)** There exist $m \ge 1$, a smooth uniformly convex density $F$, and smooth periodic data
  at $t = -1$ whose energy solution on $[-1, 0]$ is smooth for $t < 0$ and unbounded on
  $\mathbb{T}^n \times [-1, 0)$, if and only if $n \ge 5$. -/
theorem corollary_1_3_sharp
    (hNS : NecasSverakRegularity)
    (n : ℕ) (hn : 1 ≤ n) :
    ((∃ (m : ℕ) (lam Lam : ℝ) (F : Mat m n → ℝ)
        (u₀ : (Fin n → ℝ) → (Fin m → ℝ))
        (u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)),
        1 ≤ m ∧
        IsUniformlyConvexDensity m n F lam Lam ∧
        ContDiff ℝ ∞ u₀ ∧
        IsPeriodic2Pi n u₀ ∧
        IsEnergySolution m n F u₀ u ∧
        ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
          (Set.univ ×ˢ Set.Ico (-1 : ℝ) 0) ∧
        ¬ ∃ v : (Fin n → ℝ) → (Fin m → ℝ),
          IsPeriodic2Pi n v ∧ Differentiable ℝ v ∧
          (v =ᵐ[volume.restrict (torusCell n)] fun x => u x 0)) ↔ 3 ≤ n) ∧
    ((∃ (m : ℕ) (lam Lam : ℝ) (F : Mat m n → ℝ)
        (u₀ : (Fin n → ℝ) → (Fin m → ℝ))
        (u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)),
        1 ≤ m ∧
        IsUniformlyConvexDensity m n F lam Lam ∧
        ContDiff ℝ ∞ u₀ ∧
        IsPeriodic2Pi n u₀ ∧
        IsEnergySolution m n F u₀ u ∧
        ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
          (Set.univ ×ˢ Set.Ico (-1 : ℝ) 0) ∧
        ¬ ∃ M : ℝ, ∀ x : Fin n → ℝ, ∀ t ∈ Set.Ico (-1 : ℝ) 0, vecNorm (u x t) ≤ M) ↔ 5 ≤ n) := by
  refine Proofs.corollary_1_3_sharp_of_main3 ?_ energy_continuation_proved hNS n hn
  intro k hk
  obtain ⟨_, _, hall⟩ := theorem_1_1_main3
  obtain ⟨lam, Lam, F, u₀, u, hF, hu₀, hper, hsol, _, hsm, hcont, _, hnd⟩ := hall k hk
  refine ⟨22, lam, Lam, F, u₀, u, by omega, hF, hu₀, hper, hsol, ?_, ?_, ?_⟩
  · exact hsm.mono fun p hp => ⟨⟨hp.2.1, hp.2.2.le⟩, fun h => hp.2.2.ne h.2⟩
  · exact continuousOn_univ.1 <|
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨Set.mem_univ _, by norm_num, le_refl 0⟩)
  · exact hnd 0 (fun _ => ⟨0, by simp⟩)

/-- **Lemma 2.2** (`\label{aux}`, $n = 3$ instance, Section 2.1):
For smooth $(2\pi\mathbb{Z})^3$-periodic functions $g_\mu$ ($\mu \in \{0,1,2,3\}$) on
$\mathbb{T}^3 \times [-1, 0]$ with zero spatial mean at every time, there exists a smooth
$(2\pi\mathbb{Z})^3$-periodic $12 \times 3$ matrix field $H$ on $\mathbb{T}^3 \times [-1, 0]$
such that $\operatorname{div} H = 0$ and $H : \partial_\mu Z = g_\mu$ for each $\mu$. -/
theorem lemma_2_2_aux_flux_3d
    (g : Fin 4 → TorusGradFlow.Vec 3 → ℝ → ℝ)
    (hsmooth : ∀ μ : Fin 4,
      ContDiffOn ℝ ∞ (Function.uncurry (g μ)) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0))
    (hper : ∀ μ : Fin 4, ∀ t ∈ Set.Icc (-1 : ℝ) 0, TorusGradFlow.IsPeriodic (fun x => g μ x t))
    (hmean : ∀ μ : Fin 4, ∀ t ∈ Set.Icc (-1 : ℝ) 0,
      ∫ x in TorusGradFlow.torusCube 3, g μ x t = 0) :
    ∃ H : TorusGradFlow.Vec 3 → ℝ → TorusGradFlow.Mat 12 3,
      ContDiffOn ℝ ∞ (Function.uncurry H) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 0, TorusGradFlow.IsPeriodic (fun x => H x t)) ∧
      (∀ x : TorusGradFlow.Vec 3, ∀ t ∈ Set.Icc (-1 : ℝ) 0,
        TorusGradFlow.rowDiv (fun y => H y t) x = 0) ∧
      (∀ μ : Fin 4, ∀ x : TorusGradFlow.Vec 3, ∀ t ∈ Set.Icc (-1 : ℝ) 0,
        TorusGradFlow.frobInner (H x t) (TorusGradFlow.spacetimeDerivZ μ x t) = g μ x t) :=
  TorusGradFlow.Proofs.lemma_3_auxiliary_flux_proof g hsmooth hper hmean

/-- **Lemma 2.2** (`\label{aux}`, $n = 5$ instance, Section 2.1):
Given smooth $(2\pi\mathbb{Z})^5$-periodic scalar fields $g_\mu$ ($\mu \in \{0,\dots,4\}$ spatial,
$\mu = 5$ time) with zero spatial mean at every time, there exists a smooth $(2\pi\mathbb{Z})^5$-periodic
$30 \times 5$ matrix field $H$ on $\mathbb{T}^5 \times \mathbb{R}$ (in particular on the closed
spacetime cylinder $\mathbb{T}^5 \times [-1, 0]$) such that $\operatorname{div} H = 0$ and
$H : \partial_\mu Z = g_\mu$ for every space-time index $\mu$. -/
theorem lemma_2_2_aux_flux_5d
    (g : Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (hg_smooth : ∀ μ : Fin 6, ContDiff ℝ ∞ (g μ))
    (hg_per : ∀ (μ : Fin 6) (t : ℝ), IsPeriodic2Pi 5 (fun x => g μ (x, t)))
    (hg_mean : ∀ (μ : Fin 6) (t : ℝ), ∫ x in torusCell 5, g μ (x, t) = 0) :
    ∃ H : (Fin 5 → ℝ) × ℝ → Mat 30 5,
      ContDiff ℝ ∞ H ∧
      (∀ t : ℝ, IsPeriodic2Pi 5 (fun x => H (x, t))) ∧
      (∀ (x : Fin 5 → ℝ) (t : ℝ), spatialDivAt (fun y => H (y, t)) x = 0) ∧
      (∀ (x : Fin 5 → ℝ) (t : ℝ),
        (∀ j : Fin 5,
          frobInner (H (x, t)) (fun α i => partialX (fun y => heatGradZ y t α i) j x) =
            g ⟨j.1, by omega⟩ (x, t)) ∧
        frobInner (H (x, t)) (fun α i => deriv (fun s => heatGradZ x s α i) t) =
          g ⟨5, by omega⟩ (x, t)) :=
  lemma_3_aux_flux_proved g hg_smooth hg_per hg_mean

/-- **Lemma 3.1** (`\label{gap}`, Section 3.3):
Strict quadratic support inequality on an enlarged parameter ball $|v|, |w| \le 1 + \delta$
for the three-dimensional local profile. -/
theorem lemma_3_1_gap :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ v w : TorusGradFlow.Vec 3,
        TorusGradFlow.vecNorm v ≤ 1 + δ → TorusGradFlow.vecNorm w ≤ 1 + δ →
        TorusGradFlow.fParam w - TorusGradFlow.fParam v -
          TorusGradFlow.frobInner (TorusGradFlow.GField v)
            (TorusGradFlow.PField w - TorusGradFlow.PField v) ≥
          c * TorusGradFlow.vecNormSq (w - v) :=
  TorusGradFlow.Proofs.lemma_2_strict_quadratic_support_proof

/-- **Lemma 4.1** (`\label{cone:certificate}`, Section 4.3):
The divided-difference quotients $J, L$ and angular quotient $\mathcal A$ are polynomials.
On $[0, 1]^2$ the $2 \times 2$ matrix $\mathcal H(s, b) = \begin{pmatrix} \Gamma(s) & J(s,b) \\ J(s,b) & L(s,b) \end{pmatrix}$
is positive definite, and $\mathcal A(s, b, z) > 0$ for all $(s, b) \in [0, 1]^2$ and $z \in [-1, 1]$. -/
theorem lemma_4_1_cone_certificate :
    ∃ (Jp Lp : MvPolynomial (Fin 2) ℝ) (Ap : MvPolynomial (Fin 3) ℝ),
      (∀ s b : ℝ, (b - s) * MvPolynomial.eval ![s, b] Jp = D_val s - M_val s b) ∧
      (∀ s b : ℝ, (b - s) ^ 2 * MvPolynomial.eval ![s, b] Lp =
        D_val s + D_val b - 2 * M_val s b) ∧
      (∀ s b z : ℝ, s * b * MvPolynomial.eval ![s, b, z] Ap =
        M2_val s b + (1 + z) * (N1_val s b + z * N2_val s b)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        0 < D_val s ∧
        0 < D_val s * MvPolynomial.eval ![s, b] Lp - (MvPolynomial.eval ![s, b] Jp) ^ 2 ∧
        ∀ v : Fin 2 → ℝ, v ≠ 0 →
          0 < D_val s * (v 0) ^ 2 + 2 * MvPolynomial.eval ![s, b] Jp * v 0 * v 1 +
              MvPolynomial.eval ![s, b] Lp * (v 1) ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        0 < MvPolynomial.eval ![s, b, z] Ap) :=
  lemma_2_cone_certificate_proved

/-- **Section 5.1 (Uniqueness of energy solutions)**:
For any dimensions $m, n \ge 0$, smooth uniformly convex density $F$, and initial trace $u_0$,
any two energy solutions $u_1, u_2$ on $[-1, 0]$ with initial trace $u_0$ agree in $L^2(\mathbb{T}^n)$
at every $t \in [-1, 0]$. -/
theorem section_5_1_energy_uniqueness {m n : ℕ} {lam Lam : ℝ} {F : Mat m n → ℝ}
    {u₀ : (Fin n → ℝ) → (Fin m → ℝ)}
    {u₁ u₂ : (Fin n → ℝ) → ℝ → (Fin m → ℝ)}
    (hF : IsUniformlyConvexDensity m n F lam Lam)
    (h₁ : IsEnergySolution m n F u₀ u₁)
    (h₂ : IsEnergySolution m n F u₀ u₂) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 0,
      ∫ x in torusCell n, vecNormSq (u₁ x t - u₂ x t) = 0 :=
  energy_solution_unique hF h₁ h₂

/-- **Section 5.2 (Forward energy continuation past $t = 0$)**:
For any dimensions $m, n \ge 1$ and any smooth uniformly convex density $F$, every energy
solution on $\mathbb{T}^n \times [-1, 0]$ extends to an energy solution on
$\mathbb{T}^n \times [-1, 1]$ with the same initial trace at $t = -1$ (via unconditional
forward existence on $[0, 1]$ from arbitrary $L^2(\mathbb{T}^n)$ data and smooth-ramp gluing
across $t = 0$). -/
theorem section_5_2_energy_continuation : EnergyContinuationHypothesis :=
  energy_continuation_proved

end GradientFlowBlowup5D
