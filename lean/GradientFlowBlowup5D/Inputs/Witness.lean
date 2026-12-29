-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Vacuous Concrete Witnesses for Core Definitions

Verifies that our core definitions (`IsUniformlyConvexDensity`, `fluxOf`, `distToSingSet`,
`IsPeriodic2Pi`) match their standard mathematical meanings on concrete non-trivial examples
(the Dirichlet energy $F(P) = \frac{1}{2}|P|_F^2$ and the 30 periodic heat modes on $\mathbb{T}^5$).
-/

@[expose] public section

open scoped ContDiff

namespace GradientFlowBlowup5D

/-- Standard quadratic Dirichlet energy $F(P) = \frac{1}{2} |P|_F^2$. -/
noncomputable def quadDensity (m n : ℕ) (P : Mat m n) : ℝ :=
  (1 / 2 : ℝ) * frobNormSq P

/-- Concrete non-vacuous witness: `distToSingSet` agrees with Euclidean distance on $[-\pi, \pi]^5$. -/
theorem distToSingSet_eq_euclid_on_box (x : Fin 5 → ℝ) (hx : ∀ i : Fin 5, |x i| ≤ Real.pi) :
    distToSingSet (le_refl 5) x = Real.sqrt (∑ i : Fin 5, (x i) ^ 2) := by
  unfold distToSingSet
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hle : |x i| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos (mul_pos two_pos Real.pi_pos)]
    linarith [hx i]
  have hnorm : ‖(x i : AddCircle (2 * Real.pi))‖ = |x i| :=
    (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) hpi).mpr hle
  rw [hnorm, sq_abs]

/-- Concrete witness: every auxiliary heat mode is $(2\pi\mathbb{Z})^5$-periodic. -/
theorem heatMode_periodic (α : Fin 30) (t : ℝ) :
    IsPeriodic2Pi 5 (fun x => heatMode α x t) := by
  intro x k
  unfold heatMode
  dsimp only
  have hsum :
      (∑ i : Fin 5, ((heatFreq ⟨α.1 / 2, by omega⟩ i : ℝ) * (x i + 2 * Real.pi * (k i : ℝ)))) =
      (∑ i : Fin 5, (heatFreq ⟨α.1 / 2, by omega⟩ i : ℝ) * x i) +
        ((∑ i : Fin 5, heatFreq ⟨α.1 / 2, by omega⟩ i * k i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  split_ifs
  · rw [Real.cos_add_int_mul_two_pi]
  · rw [Real.sin_add_int_mul_two_pi]

/-- Coordinate projection `Mat m n →L[ℝ] ℝ`. -/
noncomputable def matProj {m n : ℕ} (a : Fin m) (j : Fin n) : Mat m n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) a)

/-- Continuous bilinear form for the Frobenius inner product on `Mat m n`. -/
noncomputable def frobBilin (m n : ℕ) : Mat m n →L[ℝ] Mat m n →L[ℝ] ℝ :=
  ∑ a : Fin m, ∑ j : Fin n,
    (matProj a j).smulRight (matProj a j)

lemma frobBilin_apply {m n : ℕ} (A B : Mat m n) : frobBilin m n A B = frobInner A B := by
  unfold frobBilin frobInner matProj
  simp

lemma hasFDerivAt_quadDensity (m n : ℕ) (P : Mat m n) :
    HasFDerivAt (quadDensity m n) (frobBilin m n P) P := by
  have hfun : quadDensity m n = fun Q => ∑ a : Fin m, ∑ j : Fin n, (1 / 2 : ℝ) * (matProj a j Q * matProj a j Q) := by
    ext Q
    simp only [quadDensity, frobNormSq, frobInner, matProj, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Finset.mul_sum]
  rw [hfun]
  have hsum : HasFDerivAt
      (fun Q : Mat m n => ∑ a : Fin m, ∑ j : Fin n, (1 / 2 : ℝ) * (matProj a j Q * matProj a j Q))
      (∑ a : Fin m, ∑ j : Fin n, (1 / 2 : ℝ) • ((matProj a j P • matProj a j) + (matProj a j P • matProj a j))) P := by
    apply HasFDerivAt.fun_sum; intro a _
    apply HasFDerivAt.fun_sum; intro j _
    exact ((matProj a j).hasFDerivAt.mul (matProj a j).hasFDerivAt).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  ext V
  simp [frobBilin_apply, frobInner, matProj]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Concrete non-vacuous witness: `fluxOf (quadDensity m n) P = P`. -/
theorem fluxOf_quadDensity (m n : ℕ) (P : Mat m n) :
    fluxOf (quadDensity m n) P = P := by
  ext a j
  unfold fluxOf
  rw [(hasFDerivAt_quadDensity m n P).fderiv, frobBilin_apply]
  unfold frobInner
  have h1 : ∀ a' : Fin m,
      (∑ j' : Fin n, P a' j' * ((Pi.single a (Pi.single j (1 : ℝ)) : Mat m n) a' j')) =
      if a' = a then P a j else 0 := by
    intro a'
    by_cases ha : a' = a
    · subst ha
      simp only [Pi.single_eq_same, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · simp [ha]
  simp [h1]

/-- Concrete non-vacuous witness: `quadDensity m n` satisfies `IsUniformlyConvexDensity m n`
with `λ = Λ = 1`. -/
theorem isUniformlyConvexDensity_quadDensity (m n : ℕ) :
    IsUniformlyConvexDensity m n (quadDensity m n) 1 1 := by
  refine ⟨by norm_num, le_refl 1, ?_, ?_⟩
  · have hfun : quadDensity m n = fun Q => ∑ a : Fin m, ∑ j : Fin n, (1 / 2 : ℝ) * (matProj a j Q * matProj a j Q) := by
      ext Q
      simp only [quadDensity, frobNormSq, frobInner, matProj, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Finset.mul_sum]
    rw [hfun]
    apply ContDiff.sum; intro a _
    apply ContDiff.sum; intro j _
    exact contDiff_const.mul ((matProj a j).contDiff.mul (matProj a j).contDiff)
  · intro P V
    have hfd : fderiv ℝ (quadDensity m n) = fun Q => frobBilin m n Q := by
      ext Q W
      rw [(hasFDerivAt_quadDensity m n Q).fderiv]
    have h2 : iteratedFDeriv ℝ 2 (quadDensity m n) P ![V, V] = frobNormSq V := by
      rw [iteratedFDeriv_two_apply, hfd, (frobBilin m n).fderiv]
      exact frobBilin_apply V V
    rw [h2, one_mul]
    exact ⟨le_refl _, le_refl _⟩

end GradientFlowBlowup5D
