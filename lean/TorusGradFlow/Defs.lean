module

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for Uniformly Convex Gradient Flows on the Torus

All public definitions referenced by the three-dimensional construction (Sections 2 and 3)
of the paper (*Uniformly Convex Gradient Flows Can Lose Differentiability Only from 3D On and
Become Unbounded Only from 5D On*, version 1).

- `Vec n`, `Mat m n`: Euclidean spaces `ℝ^n` and `ℝ^{m×n}` with standard dot/Frobenius
  inner products.
- `IsUniformlyConvexDensity`: smooth density `F : ℝ^{m×n} → ℝ` with uniform Hessian bounds
  `0 < λ I ≤ D²F ≤ Λ I`.
- `IsPeriodic`, `torusCube`, `IsEnergySolution`: periodic `C(J; L²) ∩ L²(J; H¹)` distributional
  energy solutions of `u_t = div DF(Du)` on `𝕋ⁿ × [-1, 0]`.
- `q1, q2, a1, a2, p1, p2, d1, d2, fPoly, fParam, PField, GField`: the radial polynomials,
  potential, and local gradient/flux polynomial fields in `ℝ^{10×3} ≃ (Sym₀(3) ⊕ Sym₀(3)) ⊗ ℝ³`.
- `heatWaves, heatZ, heatGradZ, spacetimeDerivZ`: the twelve real heat modes on `𝕋³ × ℝ`
  and their spatial/spacetime gradient fields.
-/

@[expose] public section
noncomputable section

open scoped ContDiff BigOperators
open MeasureTheory Set Filter Topology

namespace TorusGradFlow

/-- `n`-dimensional Euclidean vector space `ℝ^n`. -/
abbrev Vec (n : ℕ) : Type := Fin n → ℝ

/-- Space of `m × n` real matrices `ℝ^{m×n}`. -/
abbrev Mat (m n : ℕ) : Type := Fin m → Fin n → ℝ

/-- Euclidean inner product on `ℝ^n`. -/
def vecDot {n : ℕ} (x y : Vec n) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm on `ℝ^n`. -/
def vecNormSq {n : ℕ} (x : Vec n) : ℝ :=
  vecDot x x

/-- Euclidean norm on `ℝ^n`. -/
noncomputable def vecNorm {n : ℕ} (x : Vec n) : ℝ :=
  Real.sqrt (vecNormSq x)

/-- Frobenius inner product `A : B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ` on `ℝ^{m×n}`. -/
def frobInner {m n : ℕ} (A B : Mat m n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

/-- Squared Frobenius norm `|A|² = A : A` on `ℝ^{m×n}`. -/
def frobNormSq {m n : ℕ} (A : Mat m n) : ℝ :=
  frobInner A A

/-- Matrix gradient `DF(X)` of a scalar function `F : ℝ^{m×n} → ℝ`, with entries
`(DF(X))ᵢⱼ = ∂F/∂Xᵢⱼ(X)`. -/
noncomputable def gradF {m n : ℕ} (F : Mat m n → ℝ) (X : Mat m n) : Mat m n :=
  fun i j => fderiv ℝ F X (Pi.single i (Pi.single j (1 : ℝ)))

/-- Quadratic form of the Hessian `D²F(X)[H, H]` of `F : ℝ^{m×n} → ℝ` at `X` in direction `H`. -/
noncomputable def hessF {m n : ℕ} (F : Mat m n → ℝ) (X H : Mat m n) : ℝ :=
  fderiv ℝ (fun Y => fderiv ℝ F Y H) X H

/-- A smooth density `F ∈ C^∞(ℝ^{m×n})` with uniform Hessian bounds `0 < λ I ≤ D²F ≤ Λ I`
over all matrices `X ∈ ℝ^{m×n}`. -/
def IsUniformlyConvexDensity {m n : ℕ} (F : Mat m n → ℝ) (lam Lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧ ContDiff ℝ ∞ F ∧
  ∀ X H : Mat m n, lam * frobNormSq H ≤ hessF F X H ∧ hessF F X H ≤ Lam * frobNormSq H

/-- `2πℤⁿ`-periodicity on `ℝⁿ`, representing a function on `𝕋ⁿ = (ℝ / 2πℤ)ⁿ`. -/
def IsPeriodic {n : ℕ} {α : Type*} (f : Vec n → α) : Prop :=
  ∀ (x : Vec n) (k : Fin n → ℤ),
    f (fun i => x i + 2 * Real.pi * (k i : ℝ)) = f x

/-- Fundamental period cube `(-π, π)ⁿ` for `𝕋ⁿ = (ℝ / 2πℤ)ⁿ`. -/
def torusCube (n : ℕ) : Set (Vec n) :=
  Set.pi Set.univ (fun _ => Set.Ioo (-Real.pi) Real.pi)

/-- Coordinate derivative `∂ⱼ f(x)` when `f` is Fréchet differentiable at `x`, and zero otherwise. -/
noncomputable def pderiv {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin n) (f : Vec n → E) (x : Vec n) : E :=
  fderiv ℝ f x (Pi.single j (1 : ℝ))

/-- Spatial gradient matrix `(Du(x))ᵢⱼ = ∂ⱼ uᵢ(x)` with one row per component. -/
noncomputable def spatialGrad {m n : ℕ} (u : Vec n → Vec m) (x : Vec n) : Mat m n :=
  fun i j => pderiv j (fun y => u y i) x

/-- Row-wise spatial divergence `(div A(x))ᵢ = ∑ⱼ ∂ⱼ Aᵢⱼ(x)`. -/
noncomputable def rowDiv {m n : ℕ} (A : Vec n → Mat m n) (x : Vec n) : Vec m :=
  fun i => ∑ j : Fin n, pderiv j (fun y => A y i j) x

/-- Smooth `2π`-periodic test function on `𝕋ⁿ × [-1, 0]` compactly supported in time inside `(-1, 0)`. -/
def IsSmoothTestFun {m n : ℕ} (φ : Vec n → ℝ → Vec m) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry φ) ∧
  (∀ t : ℝ, IsPeriodic (fun x => φ x t)) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ (x : Vec n) (t : ℝ), t ∉ Set.Icc (-1 + δ) (-δ) → φ x t = 0

/-- Energy solution on the periodic cylinder with zero integral of the squared initial difference.
For square-integrable initial data this gives equality to `u₀` in L² at time −1. -/
def IsEnergySolution {m n : ℕ} (F : Mat m n → ℝ) (u₀ : Vec n → Vec m)
    (u : Vec n → ℝ → Vec m) : Prop :=
  (∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic (fun x => u x t)) ∧
  (∀ t ∈ Set.Icc (-1 : ℝ) 0, MemLp (fun x => u x t) 2 (volume.restrict (torusCube n))) ∧
  (∀ t ∈ Set.Icc (-1 : ℝ) 0,
    Tendsto (fun s => ∫ x in torusCube n, vecNormSq (u x s - u x t))
      (nhdsWithin t (Set.Icc (-1 : ℝ) 0)) (nhds 0)) ∧
  (∃ Du : Vec n → ℝ → Mat m n,
    (∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic (fun x => Du x t)) ∧
    MemLp (Function.uncurry u) 2
      (volume.restrict (torusCube n ×ˢ Set.Icc (-1 : ℝ) 0)) ∧
    MemLp (Function.uncurry Du) 2
      (volume.restrict (torusCube n ×ˢ Set.Icc (-1 : ℝ) 0)) ∧
    (∀ φ : Vec n → ℝ → Vec m, IsSmoothTestFun φ → ∀ j : Fin n,
      ∫ p in (torusCube n ×ˢ Set.Icc (-1 : ℝ) 0),
        vecDot (u p.1 p.2) (pderiv j (fun y => φ y p.2) p.1) =
      - ∫ p in (torusCube n ×ˢ Set.Icc (-1 : ℝ) 0),
        ∑ i : Fin m, Du p.1 p.2 i j * φ p.1 p.2 i) ∧
    (∀ φ : Vec n → ℝ → Vec m, IsSmoothTestFun φ →
      ∫ p in (torusCube n ×ˢ Set.Icc (-1 : ℝ) 0),
        (- vecDot (u p.1 p.2) (deriv (fun s => φ p.1 s) p.2) +
         frobInner (gradF F (Du p.1 p.2)) (spatialGrad (fun y => φ y p.2) p.1)) = 0)) ∧
  (∫ x in torusCube n, vecNormSq (u x (-1) - u₀ x) = 0)

/-- A point `x ∈ ℝⁿ` (`n ≥ 3`) projects to `{0} × 𝕋ⁿ⁻³` in `𝕋ⁿ`, i.e., its first three
coordinates lie in `2πℤ`. -/
def IsZeroMod2Pi3 {n : ℕ} (hn : 3 ≤ n) (x : Vec n) : Prop :=
  ∀ i : Fin 3, ∃ k : ℤ, x ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ = 2 * Real.pi * (k : ℝ)

/-! ### Local profile polynomials and fields (Section 2 & Lemma 2) -/

/-- First radial amplitude `q₁(s) = s - (29/100) s³`. -/
def q1 (s : ℝ) : ℝ := s - (29 : ℝ) / 100 * s ^ 3

/-- Second radial amplitude `q₂(s) = (1/100) s³`. -/
def q2 (s : ℝ) : ℝ := (1 : ℝ) / 100 * s ^ 3

/-- First flux radial amplitude `a₁(s) = s / 5`. -/
def a1 (s : ℝ) : ℝ := (1 : ℝ) / 5 * s

/-- Second flux radial amplitude `a₂(s) = 19 s / 5`. -/
def a2 (s : ℝ) : ℝ := (19 : ℝ) / 5 * s

/-- First radial gradient amplitude `p₁(s) = q₁(s) + s(1 - s²) q₁'(s)`. -/
def p1 (s : ℝ) : ℝ := 2 * s - (54 : ℝ) / 25 * s ^ 3 + (87 : ℝ) / 100 * s ^ 5

/-- Second radial gradient amplitude `p₂(s) = q₂(s) + s(1 - s²) q₂'(s)`. -/
def p2 (s : ℝ) : ℝ := (1 : ℝ) / 25 * s ^ 3 - (3 : ℝ) / 100 * s ^ 5

/-- First tangential flux amplitude `d₁(s) = s(1 - s²) a₁'(s) + 2 a₁(s) - s³ q₁'(s)`. -/
def d1 (s : ℝ) : ℝ := (3 : ℝ) / 5 * s - (6 : ℝ) / 5 * s ^ 3 + (87 : ℝ) / 100 * s ^ 5

/-- Second tangential flux amplitude `d₂(s) = s(1 - s²) a₂'(s) + 2 a₂(s) - s³ q₂'(s)`. -/
def d2 (s : ℝ) : ℝ := (57 : ℝ) / 5 * s - (19 : ℝ) / 5 * s ^ 3 - (3 : ℝ) / 100 * s ^ 5

/-- Radial potential polynomial `f(s)` satisfying `f(0) = 0` and `f' = a · p' + d · q'`. -/
def fPoly (s : ℝ) : ℝ :=
  s ^ 2 / 2 - (111 : ℝ) / 200 * s ^ 4 + (7 : ℝ) / 20 * s ^ 6 - (3789 : ℝ) / 40000 * s ^ 8

/-- Parameter potential `f(v) = f(|v|)` expressed directly as a polynomial in `|v|²`. -/
def fParam (v : Vec 3) : ℝ :=
  let y := vecNormSq v
  y / 2 - (111 : ℝ) / 200 * y ^ 2 + (7 : ℝ) / 20 * y ^ 3 - (3789 : ℝ) / 40000 * y ^ 4

/-- The five harmonic quadratic coordinates of `r² Y(e) = √(3/2)(x ⊗ x - |x|²I/3)`
in the standard orthonormal basis of `Sym₀(3)` (`dim = 5`). -/
noncomputable def Q0Vec (x : Vec 3) : Vec 5
  | ⟨0, _⟩ => (Real.sqrt 3 / 2) * (x 0 ^ 2 - x 1 ^ 2)
  | ⟨1, _⟩ => (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2)
  | ⟨2, _⟩ => Real.sqrt 3 * (x 0 * x 1)
  | ⟨3, _⟩ => Real.sqrt 3 * (x 0 * x 2)
  | ⟨4, _⟩ => Real.sqrt 3 * (x 1 * x 2)

/-- Linear matrix field `W(v) = D Q₀(v) ∈ ℝ^{5×3}`, equal to `(2R + T)(v)` on unit vectors. -/
noncomputable def WMat (v : Vec 3) : Mat 5 3
  | ⟨0, _⟩, ⟨0, _⟩ => Real.sqrt 3 * v 0
  | ⟨0, _⟩, ⟨1, _⟩ => -Real.sqrt 3 * v 1
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => v 0
  | ⟨1, _⟩, ⟨1, _⟩ => v 1
  | ⟨1, _⟩, ⟨2, _⟩ => -2 * v 2
  | ⟨2, _⟩, ⟨0, _⟩ => Real.sqrt 3 * v 1
  | ⟨2, _⟩, ⟨1, _⟩ => Real.sqrt 3 * v 0
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨3, _⟩, ⟨0, _⟩ => Real.sqrt 3 * v 2
  | ⟨3, _⟩, ⟨1, _⟩ => 0
  | ⟨3, _⟩, ⟨2, _⟩ => Real.sqrt 3 * v 0
  | ⟨4, _⟩, ⟨0, _⟩ => 0
  | ⟨4, _⟩, ⟨1, _⟩ => Real.sqrt 3 * v 2
  | ⟨4, _⟩, ⟨2, _⟩ => Real.sqrt 3 * v 1

/-- Cubic matrix field `R₃(v) = Q₀(v) ⊗ v ∈ ℝ^{5×3}`, equal to `|v|³ R(v/|v|)` for `v ≠ 0`. -/
noncomputable def RMat (v : Vec 3) : Mat 5 3 :=
  fun α j => Q0Vec v α * v j

/-- Local gradient polynomial field `P(v) = p(s)R(e) + q(s)T(e) ∈ ℝ^{10×3} ≃ (Sym₀(3) ⊕ Sym₀(3)) ⊗ ℝ³`,
written globally as a smooth polynomial in `v = s e`. -/
noncomputable def PField (v : Vec 3) : Mat 10 3 :=
  let y := vecNormSq v
  fun α j =>
    if h : α.1 < 5 then
      let k : Fin 5 := ⟨α.1, h⟩
      (1 - (29 : ℝ) / 100 * y) * WMat v k j +
        (-(79 : ℝ) / 50 + (87 : ℝ) / 100 * y) * RMat v k j
    else
      let k : Fin 5 := ⟨α.1 - 5, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) α.2⟩
      ((1 : ℝ) / 100 * y) * WMat v k j +
        ((1 : ℝ) / 50 - (3 : ℝ) / 100 * y) * RMat v k j

/-- Local flux polynomial field `G(v) = a(s)R(e) + (d(s)/6)T(e) ∈ ℝ^{10×3} ≃ (Sym₀(3) ⊕ Sym₀(3)) ⊗ ℝ³`,
written globally as a smooth polynomial in `v = s e`. -/
noncomputable def GField (v : Vec 3) : Mat 10 3 :=
  let y := vecNormSq v
  fun α j =>
    if h : α.1 < 5 then
      let k : Fin 5 := ⟨α.1, h⟩
      ((1 : ℝ) / 10 - (1 : ℝ) / 5 * y + (29 : ℝ) / 200 * y ^ 2) * WMat v k j +
        ((2 : ℝ) / 5 - (29 : ℝ) / 100 * y) * RMat v k j
    else
      let k : Fin 5 := ⟨α.1 - 5, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) α.2⟩
      ((19 : ℝ) / 10 - (19 : ℝ) / 30 * y - (1 : ℝ) / 200 * y ^ 2) * WMat v k j +
        ((19 : ℝ) / 15 + (1 : ℝ) / 100 * y) * RMat v k j

/-! ### Twelve real heat modes on `𝕋³ × ℝ` (Section 3.1 & Lemma 3) -/

/-- The six integer wavevectors `{e₁, e₂, e₃, e₁+e₂, e₁+e₃, e₂+e₃}` in `ℝ³`. -/
def heatWaves : Fin 6 → Vec 3
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0]
  | ⟨2, _⟩ => ![0, 0, 1]
  | ⟨3, _⟩ => ![1, 1, 0]
  | ⟨4, _⟩ => ![1, 0, 1]
  | ⟨5, _⟩ => ![0, 1, 1]

/-- The twelve real solutions `z` of the heat equation on `𝕋³ × ℝ`, given by real and imaginary
parts of `exp(-|k|² t + i k · x)` for `k ∈ heatWaves`. -/
noncomputable def heatZ (x : Vec 3) (t : ℝ) : Vec 12 :=
  fun α =>
    let k := heatWaves ⟨α.1 / 2, Nat.div_lt_of_lt_mul α.2⟩
    let amp := Real.exp (-vecNormSq k * t)
    let phase := vecDot k x
    if α.1 % 2 = 0 then amp * Real.cos phase else amp * Real.sin phase

/-- Spatial gradient `Z(x, t) = Dz(x, t) ∈ ℝ^{12×3}` of the twelve heat modes. -/
noncomputable def heatGradZ (x : Vec 3) (t : ℝ) : Mat 12 3 :=
  fun α j =>
    let k := heatWaves ⟨α.1 / 2, Nat.div_lt_of_lt_mul α.2⟩
    let amp := Real.exp (-vecNormSq k * t)
    let phase := vecDot k x
    if α.1 % 2 = 0 then -amp * k j * Real.sin phase else amp * k j * Real.cos phase

/-- Space-time partial derivative `∂_μ Z(x, t) ∈ ℝ^{12×3}` (`μ = 0, 1, 2` spatial, `μ = 3` time). -/
noncomputable def spacetimeDerivZ (μ : Fin 4) (x : Vec 3) (t : ℝ) : Mat 12 3 :=
  if h : μ.1 < 3 then
    pderiv ⟨μ.1, h⟩ (fun y => heatGradZ y t) x
  else
    deriv (fun s => heatGradZ x s) t

end TorusGradFlow
