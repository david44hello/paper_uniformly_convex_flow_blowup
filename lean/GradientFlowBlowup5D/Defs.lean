-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Definitions for Finite-Time Singularities of Uniformly Convex Gradient Flows on $\mathbb{T}^n$

All public definitions referenced by the formal statements of Theorems 1.1 and 1.2,
Corollary 1.3, Lemma 2.2 ($n = 5$), Lemma 4.1, and Section 5.1 live in this module.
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

/-! ## 2. Periodic torus $\mathbb{T}^n = (\mathbb{R}/2\pi\mathbb{Z})^n$ and singular set distance -/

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

/-- Coordinate derivative $\partial_j f(x)$ when $f$ is Fréchet differentiable at $x$, and zero otherwise. -/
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
    -- Periodicity in space on [-1, 0]
    (∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic2Pi n (fun x => u x t)) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic2Pi n (fun x => Du x t)) ∧
    -- u ∈ C([-1, 0]; L^2(T^n))
    (∀ t ∈ Set.Icc (-1 : ℝ) 0,
      AEStronglyMeasurable (fun x => u x t) (volume.restrict (torusCell n)) ∧
      IntegrableOn (fun x => vecNormSq (u x t)) (torusCell n) volume) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 0, |s - t| < δ →
        ∫ x in torusCell n, vecNormSq (u x s - u x t) < ε) ∧
    -- u ∈ L^2([-1, 0]; H^1(T^n))
    AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
      (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) ∧
    IntegrableOn (fun p : (Fin n → ℝ) × ℝ => vecNormSq (u p.1 p.2))
      (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume ∧
    AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => Du p.1 p.2)
      (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) ∧
    IntegrableOn (fun p : (Fin n → ℝ) × ℝ => frobNormSq (Du p.1 p.2))
      (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume ∧
    -- Du is the distributional spatial gradient of u for a.e. t ∈ (-1, 0)
    (∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 0)),
      ∀ (ψ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ ψ → IsPeriodic2Pi n ψ →
        ∀ (a : Fin m) (j : Fin n),
          ∫ x in torusCell n, Du x t a j * ψ x =
            -(∫ x in torusCell n, u x t a * partialX ψ j x)) ∧
    -- Initial trace u(·, -1) = u₀ a.e. on T^n (equivalently in L^2(T^n))
    ((fun x => u x (-1)) =ᵐ[volume.restrict (torusCell n)] u₀) ∧
    -- Distributional PDE on T^n × (-1, 0)
    (∀ (φ : (Fin n → ℝ) × ℝ → (Fin m → ℝ)),
      ContDiff ℝ ∞ φ →
      (∀ t : ℝ, IsPeriodic2Pi n (fun x => φ (x, t))) →
      (∃ a b : ℝ, -1 < a ∧ a ≤ b ∧ b < 0 ∧ ∀ x t, t ∉ Set.Icc a b → φ (x, t) = 0) →
      ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
      ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
        frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))

/-- Energy solution of $u_t = \operatorname{div} DF(Du)$ on $\mathbb{T}^n \times [t_0, t_1]$
in $C([t_0, t_1]; L^2(\mathbb{T}^n)) \cap L^2([t_0, t_1]; H^1(\mathbb{T}^n))$ with initial trace
$u_0$ at $t = t_0$, satisfying the equation in distributions on $\mathbb{T}^n \times (t_0, t_1)$. -/
def IsEnergySolutionOn (m n : ℕ) (F : Mat m n → ℝ) (t₀ t₁ : ℝ)
    (u₀ : (Fin n → ℝ) → (Fin m → ℝ))
    (u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)) : Prop :=
  ∃ Du : (Fin n → ℝ) → ℝ → Mat m n,
    (∀ t ∈ Set.Icc t₀ t₁, IsPeriodic2Pi n (fun x => u x t)) ∧
    (∀ t ∈ Set.Icc t₀ t₁, IsPeriodic2Pi n (fun x => Du x t)) ∧
    (∀ t ∈ Set.Icc t₀ t₁,
      AEStronglyMeasurable (fun x => u x t) (volume.restrict (torusCell n)) ∧
      IntegrableOn (fun x => vecNormSq (u x t)) (torusCell n) volume) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc t₀ t₁, |s - t| < δ →
        ∫ x in torusCell n, vecNormSq (u x s - u x t) < ε) ∧
    AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
      (volume.restrict (torusCell n ×ˢ Set.Ioo t₀ t₁)) ∧
    IntegrableOn (fun p : (Fin n → ℝ) × ℝ => vecNormSq (u p.1 p.2))
      (torusCell n ×ˢ Set.Ioo t₀ t₁) volume ∧
    AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => Du p.1 p.2)
      (volume.restrict (torusCell n ×ˢ Set.Ioo t₀ t₁)) ∧
    IntegrableOn (fun p : (Fin n → ℝ) × ℝ => frobNormSq (Du p.1 p.2))
      (torusCell n ×ˢ Set.Ioo t₀ t₁) volume ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ t₁)),
      ∀ (ψ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ ψ → IsPeriodic2Pi n ψ →
        ∀ (a : Fin m) (j : Fin n),
          ∫ x in torusCell n, Du x t a j * ψ x =
            -(∫ x in torusCell n, u x t a * partialX ψ j x)) ∧
    ((fun x => u x t₀) =ᵐ[volume.restrict (torusCell n)] u₀) ∧
    (∀ (φ : (Fin n → ℝ) × ℝ → (Fin m → ℝ)),
      ContDiff ℝ ∞ φ →
      (∀ t : ℝ, IsPeriodic2Pi n (fun x => φ (x, t))) →
      (∃ a b : ℝ, t₀ < a ∧ a ≤ b ∧ b < t₁ ∧ ∀ x t, t ∉ Set.Icc a b → φ (x, t) = 0) →
      ∫ p in torusCell n ×ˢ Set.Ioo t₀ t₁,
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
      ∫ p in torusCell n ×ˢ Set.Ioo t₀ t₁,
        frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))

/-- Forward energy continuation past $t = 0$ (Section 5.2 of the paper): every energy solution
on $\mathbb{T}^n \times [-1, 0]$ of a uniformly convex gradient flow extends to an energy
solution on $\mathbb{T}^n \times [-1, 1]$ with the same initial trace at $t = -1$. -/
def EnergyContinuationHypothesis : Prop :=
  ∀ (m n : ℕ) (lam Lam : ℝ) (F : Mat m n → ℝ)
    (u₀ : (Fin n → ℝ) → (Fin m → ℝ)) (u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)),
    1 ≤ m → 1 ≤ n →
    IsUniformlyConvexDensity m n F lam Lam →
    IsEnergySolution m n F u₀ u →
    ∃ uExt : (Fin n → ℝ) → ℝ → (Fin m → ℝ),
      IsEnergySolutionOn m n F (-1) 1 u₀ uExt

/-- Interior regularity of weak/energy solutions of uniformly convex parabolic systems
(Nečas–Šverák 1991, Corollary to Theorem 1, p. 9, parts (i) and (iii)):
- Part (i) ($2 \le n \le 4$): every energy solution on $\mathbb{T}^n \times [-1, 1]$ has a
  $(2\pi\mathbb{Z})^n$-periodic continuous representative on $\mathbb{R}^n \times (-1, 1)$
  (only continuity is requested here).
- Part (iii) ($n = 2$): every energy solution on $\mathbb{T}^2 \times [-1, 1]$ has a
  $(2\pi\mathbb{Z})^2$-periodic smooth ($C^\infty$) representative on $\mathbb{R}^2 \times (-1, 1)$. -/
def NecasSverakRegularity : Prop :=
  (∀ (m n : ℕ) (lam Lam : ℝ) (F : Mat m n → ℝ)
      (u₀ : (Fin n → ℝ) → (Fin m → ℝ)) (u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)),
      1 ≤ m → 2 ≤ n → n ≤ 4 →
      IsUniformlyConvexDensity m n F lam Lam →
      IsEnergySolutionOn m n F (-1) 1 u₀ u →
      ∃ v : (Fin n → ℝ) → ℝ → (Fin m → ℝ),
        ContinuousOn (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2)
          (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) ∧
        (∀ t ∈ Set.Ioo (-1 : ℝ) 1, IsPeriodic2Pi n (fun x => v x t)) ∧
        ((fun p : (Fin n → ℝ) × ℝ => v p.1 p.2)
          =ᵐ[volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1)]
          (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2))) ∧
  (∀ (m : ℕ) (lam Lam : ℝ) (F : Mat m 2 → ℝ)
      (u₀ : (Fin 2 → ℝ) → (Fin m → ℝ)) (u : (Fin 2 → ℝ) → ℝ → (Fin m → ℝ)),
      1 ≤ m →
      IsUniformlyConvexDensity m 2 F lam Lam →
      IsEnergySolutionOn m 2 F (-1) 1 u₀ u →
      ∃ v : (Fin 2 → ℝ) → ℝ → (Fin m → ℝ),
        ContDiffOn ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ => v p.1 p.2)
          (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) ∧
        (∀ t ∈ Set.Ioo (-1 : ℝ) 1, IsPeriodic2Pi 2 (fun x => v x t)) ∧
        ((fun p : (Fin 2 → ℝ) × ℝ => v p.1 p.2)
          =ᵐ[volume.restrict (torusCell 2 ×ˢ Set.Ioo (-1 : ℝ) 1)]
          (fun p : (Fin 2 → ℝ) × ℝ => u p.1 p.2)))

/-! ## 4. Exact rational constants and polynomials for Lemma 4.1 (Sections 4.2–4.3) -/

/-- Self-similar exponent $\gamma = 101/100$. -/
def gammaQ : ℚ := 101 / 100

/-- Exact rational weight $\mu$ in the Gram matrix $C$. -/
def muQ : ℚ := 196761054453131 / 2039396416864000

/-- Vector $u = (1, 0, -2, 0, 1)^{\mathsf T}$ in the Gram matrix $C$. -/
def gramU : Fin 5 → ℚ := ![1, 0, -2, 0, 1]

/-- Vector $w = (1, 0, -3/10, 0, 0)^{\mathsf T}$ in the Gram matrix $C$. -/
def gramW : Fin 5 → ℚ := ![1, 0, -3 / 10, 0, 0]

/-- Exact $5 \times 5$ Gram matrix $C = I_5/16000 + u u^{\mathsf T} + \mu w w^{\mathsf T}$. -/
def gramC (i j : Fin 5) : ℚ :=
  (if i = j then (1 : ℚ) / 16000 else 0) + gramU i * gramU j + muQ * gramW i * gramW j

/-- Exact rational entries $b_{20}, b_{40}, b_{60}, b_{62}$ of $B$. -/
def b20Q : ℚ := -77598708636630463 / 285515498360960000
def b40Q : ℚ := -29631830702353559 / 56913388377600000
def b60Q : ℚ := 9145529029 / 28905696000
def b62Q : ℚ := -40710901 / 38464000

/-- Exact $7 \times 5$ flux inner-product matrix $B$ (0-indexed rows and columns). -/
def coeffB : Fin 7 → Fin 5 → ℚ :=
  ![ ![7 / 20, 0, -43 / 100, 0, 21 / 100],
     ![0, 1 / 25, 0, -3 / 100, 0],
     ![b20Q, 0, 1 / 5, 0, -3 / 20],
     ![0, 9 / 50, 0, 13 / 25, 0],
     ![b40Q, 0, -2 / 25, 0, -113 / 100],
     ![0, 11 / 50, 0, 17 / 10, 0],
     ![b60Q, 0, b62Q, 0, 0] ]

/-- Extended Gram entry $C_{ij}$ (zero for $i > 4$). -/
def gramCExt (i : Fin 7) (j : Fin 5) : ℚ :=
  if h : i.1 < 5 then gramC ⟨i.1, h⟩ j else 0

/-- Index sets $I_1 = \{0, 2, 4\}$, $I_2 = \{1, 3\}$, $J_1 = \{0, 2, 4, 6\}$, $J_2 = \{1, 3, 5\}$. -/
def idxI1 : List (Fin 5) := [0, 2, 4]
def idxI2 : List (Fin 5) := [1, 3]
def idxJ1 : List (Fin 7) := [0, 2, 4, 6]
def idxJ2 : List (Fin 7) := [1, 3, 5]

/-- Mode-$l$ polynomial $M_l(s, b)$ in the support test of §4.3. -/
def M_mode (Il : List (Fin 5)) (Jl : List (Fin 7)) (s b : ℝ) : ℝ :=
  (Jl.map fun i =>
    (Il.map fun j =>
      let Bij : ℝ := (coeffB i j : ℝ)
      let Cij : ℝ := (gramCExt i j : ℝ)
      let g : ℝ := (gammaQ : ℝ)
      s ^ i.1 * b ^ j.1 *
        ((5 + (i.1 : ℝ) + (j.1 : ℝ)) * Bij
         - (g + (i.1 : ℝ)) * (Bij + Cij) * s ^ 2
         - (g + (j.1 : ℝ)) * Bij * b ^ 2)).sum).sum

/-- Mode-$l$ polynomial $N_l(s, b)$ in the support test of §4.3. -/
noncomputable def N_mode (l : ℕ) (Il : List (Fin 5)) (Jl : List (Fin 7)) (s b : ℝ) : ℝ :=
  (1 / 4 : ℝ) *
  (Jl.map fun i =>
    (Il.map fun j =>
      let Bij : ℝ := (coeffB i j : ℝ)
      let Cij : ℝ := (gramCExt i j : ℝ)
      let g : ℝ := (gammaQ : ℝ)
      s ^ i.1 * b ^ j.1 *
        (((l : ℝ) - 1 - (i.1 : ℝ)) * Bij + (g + (i.1 : ℝ)) * (Bij + Cij) * s ^ 2) *
        (((j.1 : ℝ) + 1 - (l : ℝ)) - (g + (j.1 : ℝ)) * b ^ 2)).sum).sum

noncomputable def M1_val (s b : ℝ) : ℝ := M_mode idxI1 idxJ1 s b
noncomputable def M2_val (s b : ℝ) : ℝ := M_mode idxI2 idxJ2 s b
noncomputable def N1_val (s b : ℝ) : ℝ := N_mode 1 idxI1 idxJ1 s b
noncomputable def N2_val (s b : ℝ) : ℝ := N_mode 2 idxI2 idxJ2 s b
noncomputable def M_val (s b : ℝ) : ℝ := M1_val s b + M2_val s b
noncomputable def D_val (s : ℝ) : ℝ := M_val s s

/-! ## 5. The 30 auxiliary heat modes for Lemma 2.2 in five dimensions (Section 2.1) -/

/-- The 15 integer frequency vectors $\{e_i : 1 \le i \le 5\} \cup \{e_i + e_j : 1 \le i < j \le 5\}$. -/
def heatFreq : Fin 15 → (Fin 5 → ℤ) :=
  ![ ![1, 0, 0, 0, 0],
     ![0, 1, 0, 0, 0],
     ![0, 0, 1, 0, 0],
     ![0, 0, 0, 1, 0],
     ![0, 0, 0, 0, 1],
     ![1, 1, 0, 0, 0],
     ![1, 0, 1, 0, 0],
     ![1, 0, 0, 1, 0],
     ![1, 0, 0, 0, 1],
     ![0, 1, 1, 0, 0],
     ![0, 1, 0, 1, 0],
     ![0, 1, 0, 0, 1],
     ![0, 0, 1, 1, 0],
     ![0, 0, 1, 0, 1],
     ![0, 0, 0, 1, 1] ]

/-- The 30 real heat modes: real and imaginary parts of $\exp(-|k|^2 t + i k \cdot x)$
for the 15 frequencies `heatFreq`. -/
noncomputable def heatMode (α : Fin 30) (x : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  let r : Fin 15 := ⟨α.1 / 2, by omega⟩
  let k := heatFreq r
  let kSq : ℝ := ∑ i : Fin 5, ((k i : ℝ) ^ 2)
  let kx : ℝ := ∑ i : Fin 5, (k i : ℝ) * x i
  if α.1 % 2 = 0 then Real.exp (-kSq * t) * Real.cos kx
  else Real.exp (-kSq * t) * Real.sin kx

/-- Spatial gradient matrix $Z(x, t) = Dz(x, t) \in \mathbb{R}^{30 \times 5}$ of the 30 heat modes. -/
noncomputable def heatGradZ (x : Fin 5 → ℝ) (t : ℝ) : Mat 30 5 :=
  spatialGradAt (fun y α => heatMode α y t) x

end GradientFlowBlowup5D
