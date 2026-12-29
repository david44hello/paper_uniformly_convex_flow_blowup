-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Registry Challenge Statements (Version 1)

Self-contained definitions (identical to `GradientFlowBlowup5D.Defs`) and compared main theorem
statements (Theorems 1.1 and 1.2) for version 1 of the paper (*Uniformly Convex Gradient Flows
Can Lose Differentiability Only from 3D On and Become Unbounded Only from 5D On*).

Both compared theorems are unconditional (zero external hypotheses and zero custom axioms).
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

namespace GradientFlowBlowup5D

/-! ## 1. Matrix and vector Euclidean structure -/

/-- Real $m \times n$ matrices (one row per component, matching spatial gradients $Du$). -/
abbrev Mat (m n : ℕ) := Fin m → Fin n → ℝ

/-- Frobenius inner product $A : B = \sum_{a,j} A_{a,j} B_{a,j}$. -/
def frobInner {m n : ℕ} (A B : Mat m n) : ℝ :=
  ∑ a : Fin m, ∑ j : Fin n, A a j * B a j

/-- Squared Frobenius norm $|A|^2 = A : A$. -/
def frobNormSq {m n : ℕ} (A : Mat m n) : ℝ :=
  frobInner A A

/-- Euclidean inner product on $\mathbb{R}^m$. -/
def vecInner {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ a : Fin m, u a * v a

/-- Squared Euclidean norm $|u|^2$ on $\mathbb{R}^m$. -/
def vecNormSq {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  vecInner u u

/-- Euclidean norm $|u| = \sqrt{\sum_a u_a^2}$ on $\mathbb{R}^m$. -/
noncomputable def vecNorm {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  Real.sqrt (vecNormSq u)

/-! ## 2. Periodic torus $\mathbb{T}^n = (\mathbb{R}/2\pi\mathbb{Z})^n$ and singular sets -/

/-- Periodicity with respect to $(2\pi\mathbb{Z})^n$, identifying functions on
$\mathbb{T}^n = (\mathbb{R}/2\pi\mathbb{Z})^n$ with $(2\pi\mathbb{Z})^n$-periodic functions
on $\mathbb{R}^n$. -/
def IsPeriodic2Pi (n : ℕ) {E : Type*} (f : (Fin n → ℝ) → E) : Prop :=
  ∀ (x : Fin n → ℝ) (k : Fin n → ℤ),
    f (fun i => x i + 2 * Real.pi * (k i : ℝ)) = f x

/-- Fundamental cell $(-\pi, \pi]^n$ of $\mathbb{T}^n = (\mathbb{R}/2\pi\mathbb{Z})^n$
(total Lebesgue volume $(2\pi)^n$). -/
noncomputable def torusCell (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ : Fin n => Set.Ioc (-Real.pi) Real.pi

/-- A point $x \in \mathbb{R}^n$ ($n \ge 3$) projects to $\{0\} \times \mathbb{T}^{n-3}$ in
$\mathbb{T}^n = (\mathbb{R}/2\pi\mathbb{Z})^n$, i.e., its first three coordinates lie in
$2\pi\mathbb{Z}$. -/
def IsOnSingSet3 {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin 3, ∃ k : ℤ, x ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ = 2 * Real.pi * (k : ℝ)

/-- Distance on $\mathbb{T}^n$ ($n \ge 5$) from $x$ to the singular torus
$\{0\} \times \mathbb{T}^{n-5}$ (which is $\{0\}$ when $n = 5$).
On $[-\pi, \pi]^n$ this coincides with $\sqrt{\sum_{i=0}^4 x_i^2}$. -/
noncomputable def distToSingSet {n : ℕ} (hn : 5 ≤ n) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 5,
    ‖(x ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : AddCircle (2 * Real.pi))‖ ^ 2)

/-! ## 3. Spatial derivatives, flux, uniform convexity, and energy solutions -/

/-- Directional partial derivative $\partial_j f(x)$ in coordinate $j \in \operatorname{Fin} n$. -/
noncomputable def partialX {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single j (1 : ℝ))

/-- Spatial gradient matrix $(Du(x))_{a,j} = \partial_j u_a(x)$. -/
noncomputable def spatialGradAt {m n : ℕ} (u : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Mat m n :=
  fun a j => partialX (fun y => u y a) j x

/-- Row-wise spatial divergence $(\operatorname{div} A(x))_a = \sum_j \partial_j A_{a,j}(x)$. -/
noncomputable def spatialDivAt {m n : ℕ} (A : (Fin n → ℝ) → Mat m n) (x : Fin n → ℝ) :
    Fin m → ℝ :=
  fun a => ∑ j : Fin n, partialX (fun y => A y a j) j x

/-- Gradient matrix $DF(P) \in \mathbb{R}^{m \times n}$ with respect to the Frobenius inner product:
$(DF(P))_{a,j} = \partial_{P_{a,j}} F(P)$. -/
noncomputable def fluxOf {m n : ℕ} (F : Mat m n → ℝ) (P : Mat m n) : Mat m n :=
  fun a j => fderiv ℝ F P (Pi.single a (Pi.single j (1 : ℝ)))

/-- Smooth uniformly convex density with globally bounded Hessian:
$F \in C^\infty(\mathbb{R}^{m\times n})$ and $0 < \lambda I \le D^2 F \le \Lambda I$ everywhere. -/
def IsUniformlyConvexDensity (m n : ℕ) (F : Mat m n → ℝ) (lam Lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧ ContDiff ℝ ∞ F ∧
    ∀ (P V : Mat m n),
      lam * frobNormSq V ≤ iteratedFDeriv ℝ 2 F P ![V, V] ∧
      iteratedFDeriv ℝ 2 F P ![V, V] ≤ Lam * frobNormSq V

/-- Energy solution of $u_t = \operatorname{div} DF(Du)$ on $\mathbb{T}^n \times [-1, 0]$
in $C([-1, 0]; L^2(\mathbb{T}^n)) \cap L^2([-1, 0]; H^1(\mathbb{T}^n))$ with initial trace $u_0$,
satisfying the equation in distributions on $\mathbb{T}^n \times (-1, 0)$. -/
def IsEnergySolution (m n : ℕ) (F : Mat m n → ℝ)
    (u₀ : (Fin n → ℝ) → (Fin m → ℝ))
    (u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)) : Prop :=
  ∃ Du : (Fin n → ℝ) → ℝ → Mat m n,
    (∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic2Pi n (fun x => u x t)) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic2Pi n (fun x => Du x t)) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 0,
      AEStronglyMeasurable (fun x => u x t) (volume.restrict (torusCell n)) ∧
      IntegrableOn (fun x => vecNormSq (u x t)) (torusCell n) volume) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 0, |s - t| < δ →
        ∫ x in torusCell n, vecNormSq (u x s - u x t) < ε) ∧
    AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
      (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) ∧
    IntegrableOn (fun p : (Fin n → ℝ) × ℝ => vecNormSq (u p.1 p.2))
      (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume ∧
    AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => Du p.1 p.2)
      (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) ∧
    IntegrableOn (fun p : (Fin n → ℝ) × ℝ => frobNormSq (Du p.1 p.2))
      (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 0)),
      ∀ (ψ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ ψ → IsPeriodic2Pi n ψ →
        ∀ (a : Fin m) (j : Fin n),
          ∫ x in torusCell n, Du x t a j * ψ x =
            -(∫ x in torusCell n, u x t a * partialX ψ j x)) ∧
    ((fun x => u x (-1)) =ᵐ[volume.restrict (torusCell n)] u₀) ∧
    (∀ (φ : (Fin n → ℝ) × ℝ → (Fin m → ℝ)),
      ContDiff ℝ ∞ φ →
      (∀ t : ℝ, IsPeriodic2Pi n (fun x => φ (x, t))) →
      (∃ a b : ℝ, -1 < a ∧ a ≤ b ∧ b < 0 ∧ ∀ x t, t ∉ Set.Icc a b → φ (x, t) = 0) →
      ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
      ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
        frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))

/-! ## 4. Compared Main Statements (Theorems 1.1 and 1.2) -/

/-- **Theorem 1.1** (`\label{main3}`, Loss of differentiability from dimension three on —
unconditional, zero external hypotheses). -/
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
            ¬ DifferentiableAt ℝ (fun y => u y 0) x) := by
  sorry

/-- **Theorem 1.2** (`\label{main5}`, Blowup from dimension five on — unconditional, zero external
hypotheses). -/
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
          vecNorm (u x 0) ≤ C₂ * (distToSingSet hn x) ^ (-(1 : ℝ) / 100)) := by
  sorry

end GradientFlowBlowup5D
