module

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import TorusGradFlow.Defs
public import TorusGradFlow.Proofs.LocalProfile
public import TorusGradFlow.Proofs.LocalDensity
public import TorusGradFlow.Proofs.AuxiliaryFlux
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Section 3 & 3.2: Localization, Retraction Extension, and Enlarged Density on `ℝ^{22×3}`

The perturbation of the density is constructed in rescaled coordinates. A single
compactly supported function of `(s, X)` is used, with `s = K⁻¹`. Its prescribed
matrix derivative at `(s, s A, Z)` is `(b, s H)`. This makes the entire Hessian
perturbation of the enlarged density of order `K⁻¹`.
-/

@[expose] public section

open scoped ContDiff BigOperators
open MeasureTheory Set Filter Topology

namespace TorusGradFlow.Proofs

noncomputable section

private abbrev ST := Vec 3 × ℝ
private abbrev BigMat := Mat 22 3
private abbrev SmallMat := Mat 10 3
private abbrev HeatMat := Mat 12 3

private def goodSet : Set ST :=
  {p | p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧
    ¬ (p.2 = 0 ∧ IsZeroMod2Pi3 (le_refl 3) p.1)}

private def wideInterval : Set ℝ :=
  Set.Icc (-5 / 4 : ℝ) (1 / 16)

private def wideSlab : Set ST :=
  Set.univ ×ˢ wideInterval

private def firstIndex (i : Fin 10) : Fin 22 :=
  Fin.castAdd 12 i

private def lastIndex (i : Fin 12) : Fin 22 :=
  Fin.natAdd 10 i

private lemma all_rows {p : Fin 22 → Prop}
    (h₁ : ∀ i : Fin 10, p (firstIndex i))
    (h₂ : ∀ i : Fin 12, p (lastIndex i)) :
    ∀ i, p i := by
  exact Fin.addCases (m := 10) (n := 12) h₁ h₂

private def joinRows {E : Type*} (a : Fin 10 → E) (b : Fin 12 → E) :
    Fin 22 → E :=
  Fin.append a b

@[simp] private lemma joinRows_first {E : Type*}
    (a : Fin 10 → E) (b : Fin 12 → E) (i : Fin 10) :
    joinRows a b (firstIndex i) = a i := by
  simp [joinRows, firstIndex]

@[simp] private lemma joinRows_last {E : Type*}
    (a : Fin 10 → E) (b : Fin 12 → E) (i : Fin 12) :
    joinRows a b (lastIndex i) = b i := by
  simp [joinRows, lastIndex]

private def upper : BigMat →L[ℝ] SmallMat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X i => X (firstIndex i)
      map_add' := by
        intro X Y
        rfl
      map_smul' := by
        intro c X
        rfl }

private def lower : BigMat →L[ℝ] HeatMat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X i => X (lastIndex i)
      map_add' := by
        intro X Y
        rfl
      map_smul' := by
        intro c X
        rfl }

@[simp] private lemma upper_apply (X : BigMat) (i : Fin 10) :
    upper X i = X (firstIndex i) := rfl

@[simp] private lemma lower_apply (X : BigMat) (i : Fin 12) :
    lower X i = X (lastIndex i) := rfl

@[simp] private lemma upper_join (A : SmallMat) (W : HeatMat) :
    upper (joinRows A W) = A := by
  funext i
  simp

@[simp] private lemma lower_join (A : SmallMat) (W : HeatMat) :
    lower (joinRows A W) = W := by
  funext i
  simp

private lemma split_frob (X : BigMat) :
    frobNormSq X = frobNormSq (upper X) + frobNormSq (lower X) := by
  unfold frobNormSq frobInner
  change (∑ i : Fin (10 + 12), ∑ j : Fin 3, X i j * X i j) = _
  rw [Fin.sum_univ_add]
  rfl

private lemma frob_nonneg {m n : ℕ} (X : Mat m n) :
    0 ≤ frobNormSq X := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (X i j)

private lemma vec_sq_nonneg {n : ℕ} (x : Vec n) :
    0 ≤ vecNormSq x := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma vec_nonneg {n : ℕ} (x : Vec n) :
    0 ≤ vecNorm x :=
  Real.sqrt_nonneg _

private lemma vec_coord_le {n : ℕ} (x : Vec n) (i : Fin n) :
    |x i| ≤ vecNorm x := by
  have h : x i * x i ≤ vecNormSq x := by
    unfold vecNormSq vecDot
    exact Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  unfold vecNorm
  exact Real.le_sqrt_of_sq_le (by simpa [sq, abs_mul_abs_self] using h)

private lemma norm_sq_le_frob {m n : ℕ} (X : Mat m n) :
    ‖X‖ ^ 2 ≤ frobNormSq X := by
  have hx : ‖X‖ ≤ Real.sqrt (frobNormSq X) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, sq]
    unfold frobNormSq frobInner
    exact le_trans
      (Finset.single_le_sum (f := fun k => X i k * X i k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum
        (f := fun r => ∑ k, X r k * X r k)
        (fun r _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _)
        (Finset.mem_univ i))
  calc
    ‖X‖ ^ 2 ≤ (Real.sqrt (frobNormSq X)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ = frobNormSq X := Real.sq_sqrt (frob_nonneg X)

private def unitMat {m n : ℕ} (i : Fin m) (j : Fin n) : Mat m n :=
  Pi.single i (Pi.single j (1 : ℝ))

private lemma frob_unit {m n : ℕ} (X : Mat m n) (i : Fin m) (j : Fin n) :
    frobInner X (unitMat i j) = X i j := by
  classical
  unfold frobInner unitMat
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply]
  · intro k _ hk
    simp [Pi.single_apply, hk, Ne.symm hk]
  · simp

private lemma firstIndex_injective :
    Function.Injective firstIndex := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  exact he

private lemma lastIndex_injective :
    Function.Injective lastIndex := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  simp [lastIndex] at he
  omega

private lemma first_ne_last (i : Fin 10) (j : Fin 12) :
    firstIndex i ≠ lastIndex j := by
  intro h
  have he := congrArg Fin.val h
  simp [firstIndex, lastIndex] at he
  omega

@[simp] private lemma upper_unit_first (i : Fin 10) (j : Fin 3) :
    upper (unitMat (firstIndex i) j) = unitMat i j := by
  funext k
  rw [upper_apply]
  by_cases h : k = i
  · subst k
    simp [unitMat]
  · have hn : firstIndex k ≠ firstIndex i :=
      fun he => h (firstIndex_injective he)
    simp [unitMat, Pi.single_apply, h, hn, Ne.symm h, Ne.symm hn]

@[simp] private lemma lower_unit_first (i : Fin 10) (j : Fin 3) :
    lower (unitMat (firstIndex i) j) = 0 := by
  funext k
  have hn := first_ne_last i k
  simp [unitMat, Pi.single_apply, hn, Ne.symm hn]

@[simp] private lemma upper_unit_last (i : Fin 12) (j : Fin 3) :
    upper (unitMat (lastIndex i) j) = 0 := by
  funext k
  have hn := first_ne_last k i
  simp [unitMat, Pi.single_apply, hn, Ne.symm hn]

@[simp] private lemma lower_unit_last (i : Fin 12) (j : Fin 3) :
    lower (unitMat (lastIndex i) j) = unitMat i j := by
  funext k
  rw [lower_apply]
  by_cases h : k = i
  · subst k
    simp [unitMat]
  · have hn : lastIndex k ≠ lastIndex i :=
      fun he => h (lastIndex_injective he)
    simp [unitMat, Pi.single_apply, h, hn, Ne.symm h, Ne.symm hn]

private lemma frob_zero_right {m n : ℕ} (X : Mat m n) :
    frobInner X 0 = 0 := by
  simp [frobInner]

private lemma frob_comm {m n : ℕ} (X Y : Mat m n) :
    frobInner X Y = frobInner Y X := by
  unfold frobInner
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

private def pairCL {m n : ℕ} (X : Mat m n) :
    Mat m n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => frobInner X Y
      map_add' := by
        intro Y Z
        simp [frobInner, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c Y
        simp [frobInner, Finset.mul_sum, mul_left_comm, mul_assoc] }

private def pairBilin (m n : ℕ) :
    Mat m n →L[ℝ] Mat m n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => pairCL X
      map_add' := by
        intro X Y
        ext Z
        change frobInner (X + Y) Z = frobInner X Z + frobInner Y Z
        simp [frobInner, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c X
        ext Z
        change frobInner (c • X) Z = c * frobInner X Z
        simp [frobInner, Finset.mul_sum, mul_assoc] }

private lemma pairBilin_apply {m n : ℕ} (X Y : Mat m n) :
    pairBilin m n X Y = frobInner X Y := rfl

section Calculus

variable {E G V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def dir (f : E → G) (v x : E) : G :=
  fderiv ℝ f x v

private lemma dir_linear (L : E →L[ℝ] G) (v x : E) :
    dir L v x = L v := by
  unfold dir
  rw [L.hasFDerivAt.fderiv]

private lemma dir_comp (f : E → G) (g : G → V) (v x : E)
    (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) :
    dir (fun y => g (f y)) v x = dir g (dir f v x) (f x) := by
  unfold dir
  have h := hg.hasFDerivAt.comp x hf.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] V => L v) h.fderiv

private lemma dir_add (f g : E → G) (v x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir (fun y => f y + g y) v x = dir f v x + dir g v x := by
  exact congrArg (fun L : E →L[ℝ] G => L v) (fderiv_add hf hg)

private lemma dir_sub (f g : E → G) (v x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir (fun y => f y - g y) v x = dir f v x - dir g v x := by
  exact congrArg (fun L : E →L[ℝ] G => L v) (fderiv_sub hf hg)

private lemma dir_smul (c : ℝ) (f : E → G) (v x : E)
    (hf : DifferentiableAt ℝ f x) :
    dir (fun y => c • f y) v x = c • dir f v x := by
  let L : G →L[ℝ] G := c • ContinuousLinearMap.id ℝ G
  change dir (fun y => L (f y)) v x = L (dir f v x)
  rw [dir_comp f L v x hf L.differentiableAt, dir_linear]

private lemma dir_mul_const_left (c : ℝ) (f : E → ℝ) (v x : E)
    (hf : DifferentiableAt ℝ f x) :
    dir (fun y => c * f y) v x = c * dir f v x :=
  dir_smul c f v x hf

private lemma dir_smooth (f : E → G) (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (dir f v) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) :=
    hf.fderiv_right (by simp)
  exact hd.clm_apply contDiff_const

private lemma dir_pair {m n : ℕ} (f g : E → Mat m n) (v x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir (fun y => frobInner (f y) (g y)) v x =
      frobInner (dir f v x) (g x) + frobInner (f x) (dir g v x) := by
  let B := pairBilin m n
  have h := (B.hasFDerivAt.comp x hf.hasFDerivAt).clm_apply hg.hasFDerivAt
  unfold dir
  refine (congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  first
  | rfl
  | exact add_comm (frobInner (f x) (dir g v x))
      (frobInner (dir f v x) (g x))

private lemma second_dir_eq (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (v x : E) :
    dir (dir f v) v x = fderiv ℝ (fderiv ℝ f) x v v := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) :=
    hf.fderiv_right (by simp)
  have hc : HasFDerivAt (fun _ : E => v) (0 : E →L[ℝ] E) x :=
    hasFDerivAt_const ..
  have h := ((hd.differentiable (by simp)) x).hasFDerivAt.clm_apply hc
  unfold dir
  refine (congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  simp

private lemma compact_second_bound (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : E,
      |dir (dir f v) v x| ≤ C * ‖v‖ ^ 2 := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) :=
    hf.fderiv_right (by simp)
  have hdd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
    hd.fderiv_right (by simp)
  have hcompact : IsCompact (tsupport f) := hc
  obtain ⟨C, hC⟩ :=
    (hcompact.image hdd.continuous).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x v
  have hb : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport f
    · have hbound : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C :=
        hC _ ⟨x, hx, rfl⟩
      exact hbound.trans (le_max_left _ _)
    · have he : ∀ᶠ y in 𝓝 x, y ∉ tsupport f :=
        (isClosed_tsupport f).isOpen_compl.mem_nhds hx
      have hz : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [he] with y hy
        by_contra hne
        exact hy (subset_closure (show y ∈ Function.support f from hne))
      have hz' : fderiv ℝ f =ᶠ[𝓝 x] (fun _ => (0 : E →L[ℝ] ℝ)) := by
        filter_upwards [eventually_eventually_nhds.mpr hz] with y hy
        rw [Filter.EventuallyEq.fderiv_eq hy]
        simp
      rw [hz'.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.opNorm_zero]
      exact le_max_right C 0
  rw [second_dir_eq f hf, ← Real.norm_eq_abs]
  calc
    ‖fderiv ℝ (fderiv ℝ f) x v v‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) x v‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (max C 0 * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _)
    _ = max C 0 * ‖v‖ ^ 2 := by ring

end Calculus

private def dotCL (k : Vec 3) : Vec 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => vecDot k x
      map_add' := by
        intro x y
        simp [vecDot, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [vecDot, Finset.mul_sum, mul_left_comm, mul_assoc] }

private lemma dotCL_single (k : Vec 3) (j : Fin 3) :
    dotCL k (Pi.single j (1 : ℝ)) = k j := by
  change vecDot k (Pi.single j (1 : ℝ)) = k j
  simp [vecDot, Pi.single_apply]

private lemma pd_cos (k : Vec 3) (c : ℝ) (x : Vec 3) (j : Fin 3) :
    pderiv j (fun y => c * Real.cos (vecDot k y)) x =
      c * (-Real.sin (vecDot k x)) * k j := by
  have h := ((Real.hasDerivAt_cos (dotCL k x)).const_mul c).comp_hasFDerivAt
    x (dotCL k).hasFDerivAt
  unfold pderiv
  refine (congrArg (fun L : Vec 3 →L[ℝ] ℝ => L (Pi.single j 1))
    h.fderiv).trans ?_
  rw [← dotCL_single k j] <;>
    first
    | rfl
    | exact mul_comm (dotCL k (Pi.single j 1)) (c * -Real.sin (dotCL k x))

private lemma pd_sin (k : Vec 3) (c : ℝ) (x : Vec 3) (j : Fin 3) :
    pderiv j (fun y => c * Real.sin (vecDot k y)) x =
      c * Real.cos (vecDot k x) * k j := by
  have h := ((Real.hasDerivAt_sin (dotCL k x)).const_mul c).comp_hasFDerivAt
    x (dotCL k).hasFDerivAt
  unfold pderiv
  refine (congrArg (fun L : Vec 3 →L[ℝ] ℝ => L (Pi.single j 1))
    h.fderiv).trans ?_
  rw [← dotCL_single k j] <;>
    first
    | rfl
    | exact mul_comm (dotCL k (Pi.single j 1)) (c * Real.cos (dotCL k x))

private def wave (i : Fin 12) : Vec 3 :=
  heatWaves ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩

private lemma heat_smooth :
    ContDiff ℝ ∞ (Function.uncurry heatZ) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ∞ (fun p : ST =>
    if i.1 % 2 = 0 then
      Real.exp (-vecNormSq (wave i) * p.2) * Real.cos (dotCL (wave i) p.1)
    else
      Real.exp (-vecNormSq (wave i) * p.2) * Real.sin (dotCL (wave i) p.1))
  by_cases hi : i.1 % 2 = 0
  · simp only [if_pos hi]
    fun_prop
  · simp only [if_neg hi]
    fun_prop

private lemma heatGrad_smooth :
    ContDiff ℝ ∞ (Function.uncurry heatGradZ) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ∞ (fun p : ST =>
    if i.1 % 2 = 0 then
      -Real.exp (-vecNormSq (wave i) * p.2) * wave i j *
        Real.sin (dotCL (wave i) p.1)
    else
      Real.exp (-vecNormSq (wave i) * p.2) * wave i j *
        Real.cos (dotCL (wave i) p.1))
  by_cases hi : i.1 % 2 = 0
  · simp only [if_pos hi]
    fun_prop
  · simp only [if_neg hi]
    fun_prop

private lemma heat_spatial_grad (x : Vec 3) (t : ℝ) :
    spatialGrad (fun y => heatZ y t) x = heatGradZ x t := by
  funext i j
  by_cases hi : i.1 % 2 = 0
  · simp only [spatialGrad, heatZ, heatGradZ, if_pos hi]
    rw [pd_cos]
    ring
  · simp only [spatialGrad, heatZ, heatGradZ, if_neg hi]
    rw [pd_sin]
    ring

private lemma heat_second_partial (x : Vec 3) (t : ℝ)
    (i : Fin 12) (j : Fin 3) :
    pderiv j (fun y => heatGradZ y t i j) x =
      -(wave i j * wave i j) * heatZ x t i := by
  by_cases hi : i.1 % 2 = 0
  · simp only [wave, heatGradZ, heatZ, if_pos hi]
    rw [pd_sin]
    ring
  · simp only [wave, heatGradZ, heatZ, if_neg hi]
    rw [pd_cos]
    ring

private lemma heat_row_div (x : Vec 3) (t : ℝ) (i : Fin 12) :
    rowDiv (fun y => heatGradZ y t) x i =
      -vecNormSq (wave i) * heatZ x t i := by
  unfold rowDiv
  simp_rw [heat_second_partial]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  rfl

private lemma heat_time_coord (x : Vec 3) (t : ℝ) (i : Fin 12) :
    HasDerivAt (fun s => heatZ x s i)
      (-vecNormSq (wave i) * heatZ x t i) t := by
  have h := ((hasDerivAt_id' t).const_mul (-vecNormSq (wave i))).exp
  by_cases hi : i.1 % 2 = 0
  · simp only [heatZ, if_pos hi]
    convert h.mul_const (Real.cos (vecDot (wave i) x)) using 1
    · rfl
    · unfold wave
      ring
  · simp only [heatZ, if_neg hi]
    convert h.mul_const (Real.sin (vecDot (wave i) x)) using 1
    · rfl
    · unfold wave
      ring

private lemma heat_equation (x : Vec 3) (t : ℝ) :
    deriv (fun s => heatZ x s) t =
      rowDiv (fun y => heatGradZ y t) x := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  rw [heat_row_div]
  exact heat_time_coord x t i

private lemma wave_integral (i : Fin 6) (j : Fin 3) :
    ∃ n : ℤ, heatWaves i j = (n : ℝ) := by
  have h : heatWaves i j = 0 ∨ heatWaves i j = 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [heatWaves]
  rcases h with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

private lemma wave_small (i : Fin 6) (j : Fin 3) :
    |heatWaves i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [heatWaves]

private lemma wave_norm_sq (i : Fin 6) :
    vecNormSq (heatWaves i) ≤ 2 := by
  fin_cases i <;> norm_num [vecNormSq, vecDot, Fin.sum_univ_succ, heatWaves]

private lemma wave_period_shift (i : Fin 12) (x : Vec 3) (k : Fin 3 → ℤ) :
    ∃ n : ℤ,
      vecDot (wave i) (fun j => x j + 2 * Real.pi * (k j : ℝ)) =
        vecDot (wave i) x + (n : ℝ) * (2 * Real.pi) := by
  have hw : ∀ j : Fin 3, ∃ n : ℤ, wave i j = (n : ℝ) := by
    intro j
    exact wave_integral _ j
  choose a ha using hw
  refine ⟨∑ j, a j * k j, ?_⟩
  unfold vecDot
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [ha]
  ring

private lemma heat_periodic (t : ℝ) :
    IsPeriodic (fun x => heatZ x t) := by
  intro x k
  funext i
  obtain ⟨n, hn⟩ := wave_period_shift i x k
  change (if i.1 % 2 = 0 then
      Real.exp (-vecNormSq (wave i) * t) *
        Real.cos (vecDot (wave i) (fun j => x j + 2 * Real.pi * (k j : ℝ)))
    else
      Real.exp (-vecNormSq (wave i) * t) *
        Real.sin (vecDot (wave i) (fun j => x j + 2 * Real.pi * (k j : ℝ)))) =
    (if i.1 % 2 = 0 then
      Real.exp (-vecNormSq (wave i) * t) * Real.cos (vecDot (wave i) x)
    else
      Real.exp (-vecNormSq (wave i) * t) * Real.sin (vecDot (wave i) x))
  rw [hn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma heatGrad_periodic (t : ℝ) :
    IsPeriodic (fun x => heatGradZ x t) := by
  intro x k
  funext i j
  obtain ⟨n, hn⟩ := wave_period_shift i x k
  unfold wave at hn
  simp only [heatGradZ, hn, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

private lemma wave_dot_distance (i : Fin 12) (x y : Vec 3) :
    |vecDot (wave i) x - vecDot (wave i) y| ≤ 3 * vecNorm (x - y) := by
  unfold vecDot
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ j, (wave i j * x j - wave i j * y j)| ≤
        ∑ j, |wave i j * x j - wave i j * y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, vecNorm (x - y) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul]
      have hw : |wave i j| ≤ 1 := wave_small _ _
      calc
        |wave i j| * |x j - y j| ≤ 1 * |x j - y j| :=
          mul_le_mul_of_nonneg_right hw (abs_nonneg _)
        _ ≤ vecNorm (x - y) := by
          rw [one_mul]
          exact vec_coord_le (x - y) j
    _ = 3 * vecNorm (x - y) := by simp

private lemma heat_amplitude_bound (i : Fin 12) (t : ℝ)
    (ht : t ∈ Set.Icc (-1 : ℝ) 0) :
    Real.exp (-vecNormSq (wave i) * t) ≤ Real.exp 2 := by
  apply Real.exp_le_exp.mpr
  have hn := vec_sq_nonneg (wave i)
  have hu : vecNormSq (wave i) ≤ 2 := wave_norm_sq _
  nlinarith [ht.1, ht.2]

private lemma heat_coord_lipschitz (t : ℝ)
    (ht : t ∈ Set.Icc (-1 : ℝ) 0) (x y : Vec 3) (i : Fin 12) :
    |heatZ x t i - heatZ y t i| ≤
      (3 * Real.exp 2) * vecNorm (x - y) := by
  have ha := heat_amplitude_bound i t ht
  have hd := wave_dot_distance i x y
  have htrig :
      ∀ f : ℝ → ℝ,
        |f (vecDot (wave i) x) - f (vecDot (wave i) y)| ≤
          |vecDot (wave i) x - vecDot (wave i) y| →
        |Real.exp (-vecNormSq (wave i) * t) * f (vecDot (wave i) x) -
          Real.exp (-vecNormSq (wave i) * t) * f (vecDot (wave i) y)| ≤
          (3 * Real.exp 2) * vecNorm (x - y) := by
    intro f hf
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp 2 * (3 * vecNorm (x - y)) :=
        mul_le_mul ha (hf.trans hd) (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  by_cases hi : i.1 % 2 = 0
  · simp only [heatZ, if_pos hi]
    apply htrig Real.cos
    exact Real.abs_cos_sub_cos_le _ _
  · simp only [heatZ, if_neg hi]
    apply htrig Real.sin
    exact Real.abs_sin_sub_sin_le _ _

private def fieldA (v : Vec 3 → ℝ → Vec 10) (p : ST) : SmallMat :=
  spatialGrad (fun y => v y p.2) p.1

private def modeField (p : ST) : HeatMat :=
  heatGradZ p.1 p.2

private def axis (μ : Fin 4) : ST :=
  if h : μ.1 < 3 then
    (Pi.single (⟨μ.1, h⟩ : Fin 3) (1 : ℝ), 0)
  else
    (0, 1)

private def workField (v : Vec 3 → ℝ → Vec 10) (b : ST → SmallMat)
    (μ : Fin 4) (p : ST) : ℝ :=
  frobInner (b p) (dir (fieldA v) (axis μ) p)

private structure Localized (F₀ : SmallMat → ℝ)
    (v : Vec 3 → ℝ → Vec 10) (b : ST → SmallMat) : Prop where
  initial : ContDiff ℝ ∞ (fun x => v x (-1))
  periodic : ∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic (fun x => v x t)
  smooth : ∀ p ∈ goodSet, ContDiffAt ℝ ∞ (Function.uncurry v) p
  continuous : ContinuousOn (Function.uncurry v)
    (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0)
  lipschitz : ∃ L : ℝ, 0 ≤ L ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ x y : Vec 3,
      vecNorm (v x t - v y t) ≤ L * vecNorm (x - y)
  singular : ¬ DifferentiableAt ℝ (fun x => v x 0) 0
  equation : ∀ x : Vec 3, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
    deriv (fun s => v x s) t =
      rowDiv (fun y => gradF F₀ (fieldA v (y, t)) + b (y, t)) x
  bounded : ∃ M : ℝ, ∀ x : Vec 3, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
    ‖fieldA v (x, t)‖ ≤ M
  aSmooth : ∀ x : Vec 3, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
    ContDiffAt ℝ ∞ (fieldA v) (x, t)
  aPeriodic : ∀ t ∈ wideInterval, IsPeriodic (fun x => fieldA v (x, t))
  bSmooth : ∀ p ∈ wideSlab, ContDiffAt ℝ ∞ b p
  bPeriodic : ∀ t ∈ wideInterval, IsPeriodic (fun x => b (x, t))
  regularSupport : ∀ p ∈ wideSlab,
    ContDiffAt ℝ ∞ (fieldA v) p ∨ b =ᶠ[𝓝 p] (fun _ => 0)
  workSmooth : ∀ μ : Fin 4, ContDiffOn ℝ ∞ (workField v b μ) wideSlab
  workPeriodic : ∀ μ : Fin 4, ∀ t ∈ wideInterval,
    IsPeriodic (fun x => workField v b μ (x, t))
  spatialMean : ∀ μ : Fin 4, μ.1 < 3 → ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
    ∫ x in torusCube 3, workField v b μ (x, t) = 0

private def periodVec (k : Fin 3 → ℤ) : Vec 3 :=
  fun i => 2 * Real.pi * (k i : ℝ)

private lemma periodVec_add (k l : Fin 3 → ℤ) :
    periodVec (k + l) = periodVec k + periodVec l := by
  funext i
  simp [periodVec, mul_add]

private lemma periodVec_sub (k l : Fin 3 → ℤ) :
    periodVec (k - l) = periodVec k - periodVec l := by
  funext i
  simp [periodVec, mul_sub]

private lemma periodVec_zero : periodVec 0 = 0 := by
  funext i
  simp [periodVec]

private lemma exists_period_shift (x : Vec 3) :
    ∃ k : Fin 3 → ℤ, ‖x + periodVec k‖ < 4 := by
  let k : Fin 3 → ℤ := fun i => -⌊(x i + Real.pi) / (2 * Real.pi)⌋
  have hp : 0 < 2 * Real.pi := by positivity
  have hb : ‖x + periodVec k‖ ≤ Real.pi := by
    apply (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have h₁ := (le_div_iff₀ hp).mp
      (Int.floor_le ((x i + Real.pi) / (2 * Real.pi)))
    have h₂ := (div_lt_iff₀ hp).mp
      (Int.lt_floor_add_one ((x i + Real.pi) / (2 * Real.pi)))
    simp only [Pi.add_apply, periodVec, k, Int.cast_neg]
    constructor <;> linarith
  exact ⟨k, hb.trans_lt Real.pi_lt_four⟩

private lemma period_shift_unique (x : Vec 3) (k l : Fin 3 → ℤ)
    (hk : ‖x + periodVec k‖ < 1)
    (hl : ‖x + periodVec l‖ < 4) :
    k = l := by
  funext i
  have h₁ := (norm_le_pi_norm (x + periodVec k) i).trans_lt hk
  have h₂ := (norm_le_pi_norm (x + periodVec l) i).trans_lt hl
  simp only [Real.norm_eq_abs, Pi.add_apply, periodVec, abs_lt] at h₁ h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hi : k i + 1 ≤ l i := by omega
    have hr : (k i : ℝ) + 1 ≤ (l i : ℝ) := by exact_mod_cast hi
    have hp := mul_le_mul_of_nonneg_left hr Real.pi_pos.le
    linarith [Real.pi_gt_three, h₁.1, h₂.2]
  · have hi : l i + 1 ≤ k i := by omega
    have hr : (l i : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast hi
    have hp := mul_le_mul_of_nonneg_left hr Real.pi_pos.le
    linarith [Real.pi_gt_three, h₁.2, h₂.1]

private def chosenShift (x : Vec 3) : Fin 3 → ℤ :=
  Classical.choose (exists_period_shift x)

private lemma chosenShift_spec (x : Vec 3) :
    ‖x + periodVec (chosenShift x)‖ < 4 :=
  Classical.choose_spec (exists_period_shift x)

private def periodicLift {E : Type*} (f : ST → E) (p : ST) : E :=
  f (p.1 + periodVec (chosenShift p.1), p.2)

private def vanishesOutside {E : Type*} [Zero E] (f : ST → E) : Prop :=
  ∀ x : Vec 3, 1 ≤ ‖x‖ → ∀ t : ℝ, f (x, t) = 0

private lemma periodicLift_eq {E : Type*} [Zero E] (f : ST → E)
    (hf : vanishesOutside f) (x : Vec 3) (k : Fin 3 → ℤ)
    (hk : ‖x + periodVec k‖ < 4) (t : ℝ) :
    periodicLift f (x, t) = f (x + periodVec k, t) := by
  change f (x + periodVec (chosenShift x), t) = _
  by_cases he : chosenShift x = k
  · rw [he]
  · have h₁ : 1 ≤ ‖x + periodVec (chosenShift x)‖ := by
      by_contra! h
      exact he (period_shift_unique x _ _ h hk)
    have h₂ : 1 ≤ ‖x + periodVec k‖ := by
      by_contra! h
      exact he (period_shift_unique x _ _ h (chosenShift_spec x)).symm
    rw [hf _ h₁, hf _ h₂]

private lemma periodicLift_periodic {E : Type*} [Zero E] (f : ST → E)
    (hf : vanishesOutside f) (t : ℝ) :
    IsPeriodic (fun x => periodicLift f (x, t)) := by
  intro x l
  let k := chosenShift x
  have he : x + periodVec l + periodVec (k - l) = x + periodVec k := by
    rw [periodVec_sub]
    abel
  have hk : ‖x + periodVec l + periodVec (k - l)‖ < 4 := by
    rw [he]
    exact chosenShift_spec x
  change periodicLift f (x + periodVec l, t) = periodicLift f (x, t)
  rw [periodicLift_eq f hf _ _ hk, he]
  rfl

private lemma shift_near (x : Vec 3) (k : Fin 3 → ℤ)
    (hk : ‖x + periodVec k‖ < 4) :
    ∀ᶠ y in 𝓝 x, ‖y + periodVec k‖ < 4 := by
  have hc : Continuous (fun y : Vec 3 => ‖y + periodVec k‖) := by
    fun_prop
  exact hc.continuousAt.eventually (Iio_mem_nhds hk)

private lemma shift_near_st (p : ST) (k : Fin 3 → ℤ)
    (hk : ‖p.1 + periodVec k‖ < 4) :
    ∀ᶠ q in 𝓝 p, ‖q.1 + periodVec k‖ < 4 := by
  have hc : ContinuousAt (fun q : ST => q.1) p := continuousAt_fst
  exact hc.eventually (shift_near p.1 k hk)

private lemma periodicLift_germ {E : Type*} [Zero E] (f : ST → E)
    (hf : vanishesOutside f) (p : ST) (k : Fin 3 → ℤ)
    (hk : ‖p.1 + periodVec k‖ < 4) :
    periodicLift f =ᶠ[𝓝 p] (fun q => f (q.1 + periodVec k, q.2)) := by
  filter_upwards [shift_near_st p k hk] with q hq
  exact periodicLift_eq f hf q.1 k hq q.2

private lemma translated_fderiv
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) (x d : E) :
    fderiv ℝ (fun y => f (y + d)) x = fderiv ℝ f (x + d) := by
  by_cases h : DifferentiableAt ℝ f (x + d)
  · have ha : HasFDerivAt (fun y : E => y + d)
        (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).add_const d
    have hc := h.hasFDerivAt.comp x ha
    exact hc.fderiv.trans (by ext v; rfl)
  · have hn : ¬ DifferentiableAt ℝ (fun y => f (y + d)) x := by
      intro hh
      have ha : DifferentiableAt ℝ (fun y : E => y - d) (x + d) :=
        differentiableAt_id.sub_const d
      have hb : DifferentiableAt ℝ (fun y => f (y + d)) (x + d - d) := by
        rw [add_sub_cancel_right]
        exact hh
      apply h
      simpa only [Function.comp_def, sub_add_cancel] using hb.comp (x + d) ha
    rw [fderiv_zero_of_not_differentiableAt hn,
      fderiv_zero_of_not_differentiableAt h]

private lemma norm_le_vecNorm (x : Vec 3) :
    ‖x‖ ≤ vecNorm x := by
  apply (pi_norm_le_iff_of_nonneg (vec_nonneg x)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact vec_coord_le x i

private lemma norm_sq_le_vecNormSq (x : Vec 3) :
    ‖x‖ ^ 2 ≤ vecNormSq x := by
  have h := pow_le_pow_left₀ (norm_nonneg x) (norm_le_vecNorm x) 2
  unfold vecNorm at h
  rw [Real.sq_sqrt (vec_sq_nonneg x)] at h
  exact h

private lemma vecNormSq_smooth :
    ContDiff ℝ ∞ (vecNormSq (n := 3)) := by
  unfold vecNormSq vecDot
  simp only [Fin.sum_univ_succ]
  fun_prop

private def spaceCut : ContDiffBump (0 : ℝ) :=
  { rIn := 1 / 2
    rOut := 3 / 4
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

private def innerCut : ContDiffBump (0 : ℝ) :=
  { rIn := 1 / 4
    rOut := 1 / 2
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

private lemma spaceCut_one (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1 / 2) :
    spaceCut r = 1 := by
  apply spaceCut.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg hr]
  exact hu

private lemma spaceCut_zero (r : ℝ) (hr : 3 / 4 ≤ r) :
    spaceCut r = 0 := by
  apply spaceCut.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r)]
  exact hr

private lemma innerCut_one (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1 / 4) :
    innerCut r = 1 := by
  apply innerCut.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg hr]
  exact hu

private lemma innerCut_zero (r : ℝ) (hr : 1 / 2 ≤ r) :
    innerCut r = 0 := by
  apply innerCut.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r)]
  exact hr

private lemma spaceCut_deriv_zero (r : ℝ) (hr : 3 / 4 < r) :
    deriv spaceCut r = 0 := by
  have he : (fun s => spaceCut s) =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact spaceCut_zero s (le_of_lt hs)
  unfold deriv
  rw [he.fderiv_eq]
  simp

private lemma spaceCut_deriv_one (r : ℝ) (hr : 0 ≤ r) (hu : r < 1 / 2) :
    deriv spaceCut r = 0 := by
  have he : (fun s => spaceCut s) =ᶠ[𝓝 r] (fun _ => (1 : ℝ)) := by
    have hl : -(1 / 2 : ℝ) < r := by linarith
    filter_upwards [Ioo_mem_nhds hl hu] with s hs
    apply spaceCut.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    exact ⟨hs.1.le, hs.2.le⟩
  unfold deriv
  rw [he.fderiv_eq]
  simp

private def seedU (x : Vec 3) (t : ℝ) : Vec 10 :=
  spaceCut (vecNormSq x) • localU x t

private lemma seedU_outside :
    vanishesOutside (Function.uncurry seedU) := by
  intro x hx t
  have hr : 3 / 4 ≤ vecNormSq x := by
    nlinarith [norm_sq_le_vecNormSq x]
  change spaceCut (vecNormSq x) • localU x t = 0
  rw [spaceCut_zero _ hr, zero_smul]

private lemma seedU_core (x : Vec 3) (hx : vecNormSq x < 1 / 2) (t : ℝ) :
    seedU x t = localU x t := by
  unfold seedU
  rw [spaceCut_one _ (vec_sq_nonneg x) hx.le, one_smul]

private lemma seedU_smooth (p : ST) (hp : 0 < vecNormSq p.1 - p.2) :
    ContDiffAt ℝ ∞ (Function.uncurry seedU) p := by
  have hc : ContDiff ℝ ∞ (fun q : ST => spaceCut (vecNormSq q.1)) :=
    spaceCut.contDiff.comp (vecNormSq_smooth.comp contDiff_fst)
  exact hc.contDiffAt.smul (localU_contDiffAt p.1 p.2 hp)

private lemma seedU_continuous :
    ContinuousOn (Function.uncurry seedU) (Set.univ ×ˢ Set.Iic (0 : ℝ)) := by
  have hc : Continuous (fun q : ST => spaceCut (vecNormSq q.1)) :=
    spaceCut.continuous.comp
      (vecNormSq_smooth.continuous.comp continuous_fst)
  exact hc.continuousOn.smul localU_continuousOn

private lemma seedA_core (x : Vec 3) (t : ℝ)
    (hx : vecNormSq x < 1 / 2) (hd : 0 < vecNormSq x - t) :
    fieldA seedU (x, t) = PField (paramV x t) := by
  rw [← localU_spatialGrad_eq_PField x t hd]
  funext i j
  have he : (fun y => seedU y t i) =ᶠ[𝓝 x] (fun y => localU y t i) := by
    filter_upwards [vecNormSq_smooth.continuous.continuousAt.eventually
      (Iio_mem_nhds hx)] with y hy
    rw [seedU_core y hy]
  change fderiv ℝ (fun y => seedU y t i) x (Pi.single j 1) =
    fderiv ℝ (fun y => localU y t i) x (Pi.single j 1)
  rw [he.fderiv_eq]

private lemma seedA_outside (x : Vec 3) (hx : 1 ≤ ‖x‖) (t : ℝ) :
    fieldA seedU (x, t) = 0 := by
  have hr : 3 / 4 < vecNormSq x := by
    nlinarith [norm_sq_le_vecNormSq x]
  funext i j
  have he : (fun y => seedU y t i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [vecNormSq_smooth.continuous.continuousAt.eventually
      (Ioi_mem_nhds hr)] with y hy
    simp [seedU, spaceCut_zero _ (le_of_lt hy)]
  change fderiv ℝ (fun y => seedU y t i) x (Pi.single j 1) = 0
  rw [he.fderiv_eq]
  simp

private lemma spatial_partial_st (f : ST → ℝ) (p : ST) (j : Fin 3)
    (hf : DifferentiableAt ℝ f p) :
    pderiv j (fun y => f (y, p.2)) p.1 =
      dir f (Pi.single j 1, 0) p := by
  let L : Vec 3 →L[ℝ] ST := ContinuousLinearMap.inl ℝ (Vec 3) ℝ
  have hc : HasFDerivAt (fun _ : Vec 3 => ((0 : Vec 3), p.2))
      (0 : Vec 3 →L[ℝ] ST) p.1 := hasFDerivAt_const ..
  have hl : HasFDerivAt (fun y : Vec 3 => (y, p.2)) L p.1 := by
    have he : (fun y : Vec 3 => (y, p.2)) =
        (fun y : Vec 3 => L y + ((0 : Vec 3), p.2)) := by
      funext y
      change (y, p.2) = (y + 0, 0 + p.2)
      simp
    rw [he]
    have hh := L.hasFDerivAt.add hc
    rw [add_zero] at hh
    exact hh
  have hh := hf.hasFDerivAt.comp p.1 hl
  exact congrArg (fun A : Vec 3 →L[ℝ] ℝ => A (Pi.single j 1)) hh.fderiv

private lemma fieldA_smooth_of_near (v : Vec 3 → ℝ → Vec 10) (p : ST)
    (hv : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (Function.uncurry v) q) :
    ContDiffAt ℝ ∞ (fieldA v) p := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  let f : ST → ℝ := fun q => v q.1 q.2 i
  have hf : ContDiffAt ℝ ∞ f p := contDiffAt_pi.mp hv.self_of_nhds i
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) p :=
    hf.fderiv_right (by simp)
  have hs : ContDiffAt ℝ ∞ (dir f (Pi.single j 1, 0)) p :=
    hd.clm_apply contDiffAt_const
  apply hs.congr_of_eventuallyEq
  filter_upwards [hv] with q hq
  have hq' : DifferentiableAt ℝ f q :=
    (contDiffAt_pi.mp hq i).differentiableAt (by simp)
  exact spatial_partial_st f q j hq'

private lemma seedA_smooth (p : ST) (hp : 0 < vecNormSq p.1 - p.2) :
    ContDiffAt ℝ ∞ (fieldA seedU) p := by
  have hc : Continuous (fun q : ST => vecNormSq q.1 - q.2) :=
    (vecNormSq_smooth.continuous.comp continuous_fst).sub continuous_snd
  apply fieldA_smooth_of_near
  filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hp)] with q hq
  exact seedU_smooth q hq

private def seedFlux (p : ST) : SmallMat :=
  let x := p.1
  let r := vecNormSq x
  let a := deriv spaceCut r / (6 * Real.sqrt (r - p.2))
  (spaceCut r / 2) • GField (paramV x p.2) +
    fun i j =>
      if h : i.1 < 5 then
        let k : Fin 5 := ⟨i.1, h⟩
        a * (1 / 5 : ℝ) * (r * WMat x k j - 2 * RMat x k j)
      else
        let k : Fin 5 := ⟨i.1 - 5,
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.2⟩
        a * (19 / 5 : ℝ) * (r * WMat x k j - 2 * RMat x k j)

private def seedB (F₀ : SmallMat → ℝ) (p : ST) : SmallMat :=
  (1 - innerCut (vecNormSq p.1)) •
    (seedFlux p - gradF F₀ (fieldA seedU p))

private lemma seedFlux_core (x : Vec 3) (t : ℝ)
    (hx : vecNormSq x < 1 / 2) :
    seedFlux (x, t) = (1 / 2 : ℝ) • GField (paramV x t) := by
  have hc := spaceCut_one _ (vec_sq_nonneg x) hx.le
  have hd := spaceCut_deriv_one _ (vec_sq_nonneg x) hx
  funext i j
  by_cases hi : i.1 < 5 <;>
    simp [seedFlux, hc, hd, hi]

private lemma seedFlux_outside (x : Vec 3) (hx : 1 ≤ ‖x‖) (t : ℝ) :
    seedFlux (x, t) = 0 := by
  have hr : 3 / 4 < vecNormSq x := by
    nlinarith [norm_sq_le_vecNormSq x]
  have hc := spaceCut_zero _ hr.le
  have hd := spaceCut_deriv_zero _ hr
  funext i j
  by_cases hi : i.1 < 5 <;>
    simp [seedFlux, hc, hd, hi]

private lemma seedB_outside (F₀ : SmallMat → ℝ) (hzero : gradF F₀ 0 = 0) :
    vanishesOutside (seedB F₀) := by
  intro x hx t
  unfold seedB
  rw [seedFlux_outside x hx t, seedA_outside x hx t, hzero,
    sub_zero, smul_zero]

private lemma seedB_core (F₀ : SmallMat → ℝ) (p : ST)
    (hp : vecNormSq p.1 < 1 / 4) :
    seedB F₀ =ᶠ[𝓝 p] (fun _ => 0) := by
  have hc : Continuous (fun q : ST => vecNormSq q.1) :=
    vecNormSq_smooth.continuous.comp continuous_fst
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds hp)] with q hq
  unfold seedB
  rw [innerCut_one _ (vec_sq_nonneg _) (le_of_lt hq), sub_self, zero_smul]

private lemma gradF_smooth (F₀ : SmallMat → ℝ) (hF : ContDiff ℝ ∞ F₀) :
    ContDiff ℝ ∞ (gradF F₀) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact dir_smooth F₀ hF (unitMat i j)

private lemma paramV_smooth (p : ST) (hp : 0 < vecNormSq p.1 - p.2) :
    ContDiffAt ℝ ∞ (Function.uncurry paramV) p := by
  have hd : ContDiff ℝ ∞ (fun q : ST => vecNormSq q.1 - q.2) :=
    (vecNormSq_smooth.comp contDiff_fst).sub contDiff_snd
  have hs : ContDiffAt ℝ ∞
      (fun q : ST => Real.sqrt (vecNormSq q.1 - q.2)) p :=
    hd.contDiffAt.sqrt hp.ne'
  apply contDiffAt_pi.mpr
  intro i
  have hi : ContDiff ℝ ∞ (fun q : ST => q.1 i) := by fun_prop
  exact hi.contDiffAt.div hs (Real.sqrt_pos.2 hp).ne'

private lemma WMat_smooth : ContDiff ℝ ∞ WMat := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [WMat] <;> fun_prop

private lemma RMat_smooth : ContDiff ℝ ∞ RMat := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> simp [RMat, Q0Vec] <;> fun_prop

private lemma seedFlux_smooth (p : ST) (hp : 0 < vecNormSq p.1 - p.2) :
    ContDiffAt ℝ ∞ seedFlux p := by
  have hr : ContDiff ℝ ∞ (fun q : ST => vecNormSq q.1) :=
    vecNormSq_smooth.comp contDiff_fst
  have hd : ContDiff ℝ ∞ (fun q : ST => vecNormSq q.1 - q.2) :=
    hr.sub contDiff_snd
  have hs : ContDiffAt ℝ ∞
      (fun q : ST => Real.sqrt (vecNormSq q.1 - q.2)) p :=
    hd.contDiffAt.sqrt hp.ne'
  have hdc : ContDiff ℝ ∞ (deriv spaceCut) := by
    exact dir_smooth spaceCut spaceCut.contDiff 1
  have ha : ContDiffAt ℝ ∞
      (fun q : ST => deriv spaceCut (vecNormSq q.1) /
        (6 * Real.sqrt (vecNormSq q.1 - q.2))) p :=
    (hdc.comp hr).contDiffAt.div (contDiffAt_const.mul hs)
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hp).ne')
  have hg : ContDiffAt ℝ ∞
      (fun q : ST => GField (paramV q.1 q.2)) p :=
    GField_contDiff.contDiffAt.comp p (paramV_smooth p hp)
  have hc : ContDiff ℝ ∞ (fun q : ST => spaceCut (vecNormSq q.1) / 2) :=
    (spaceCut.contDiff.comp hr).div_const 2
  have hw (k : Fin 5) (j : Fin 3) :
      ContDiffAt ℝ ∞
        (fun q : ST => vecNormSq q.1 * WMat q.1 k j - 2 * RMat q.1 k j) p := by
    have h₁ := (contDiff_pi.mp (contDiff_pi.mp WMat_smooth k) j).comp
      (contDiff_fst (E := Vec 3) (F := ℝ))
    have h₂ := (contDiff_pi.mp (contDiff_pi.mp RMat_smooth k) j).comp
      (contDiff_fst (E := Vec 3) (F := ℝ))
    exact ((hr.mul h₁).sub (contDiff_const.mul h₂)).contDiffAt
  unfold seedFlux
  apply ContDiffAt.add (hc.contDiffAt.smul hg)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  by_cases hi : i.1 < 5
  · simp only [dif_pos hi]
    exact (ha.mul contDiffAt_const).mul (hw ⟨i.1, hi⟩ j)
  · simp only [dif_neg hi]
    exact (ha.mul contDiffAt_const).mul
      (hw ⟨i.1 - 5, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩ j)

private lemma seed_regular (F₀ : SmallMat → ℝ) (p : ST) (hp : p ∈ wideSlab) :
    0 < vecNormSq p.1 - p.2 ∨ seedB F₀ =ᶠ[𝓝 p] (fun _ => 0) := by
  by_cases hr : vecNormSq p.1 < 1 / 4
  · exact Or.inr (seedB_core F₀ p hr)
  · left
    have ht : p.2 ≤ 1 / 16 := hp.2.2
    linarith

private lemma seedB_smooth (F₀ : SmallMat → ℝ) (hF : ContDiff ℝ ∞ F₀)
    (p : ST) (hp : p ∈ wideSlab) :
    ContDiffAt ℝ ∞ (seedB F₀) p := by
  rcases seed_regular F₀ p hp with hd | hz
  · have hc : ContDiff ℝ ∞ (fun q : ST => 1 - innerCut (vecNormSq q.1)) :=
      contDiff_const.sub
        (innerCut.contDiff.comp (vecNormSq_smooth.comp contDiff_fst))
    exact hc.contDiffAt.smul ((seedFlux_smooth p hd).sub
      ((gradF_smooth F₀ hF).contDiffAt.comp p (seedA_smooth p hd)))
  · exact contDiffAt_const.congr_of_eventuallyEq hz

private lemma seed_flux_match (F₀ : SmallMat → ℝ)
    (hmatch : ∀ v : Vec 3, vecNorm v ≤ 1 →
      gradF F₀ (PField v) = (1 / 2 : ℝ) • GField v)
    (x : Vec 3) (t : ℝ) (ht : t < 0) :
    gradF F₀ (fieldA seedU (x, t)) + seedB F₀ (x, t) = seedFlux (x, t) := by
  by_cases hr : vecNormSq x < 1 / 2
  · have hd : 0 < vecNormSq x - t := by linarith [vec_sq_nonneg x]
    have he : gradF F₀ (fieldA seedU (x, t)) = seedFlux (x, t) := by
      rw [seedA_core x t hr hd, seedFlux_core x t hr]
      exact hmatch _ (localU_param_norm_le_one x t ht.le hd)
    unfold seedB
    rw [he, sub_self, smul_zero, add_zero]
  · unfold seedB
    simp only [innerCut_zero _ (le_of_not_gt hr), sub_zero, one_smul]
    abel

private lemma pderiv_vecNormSq (x : Vec 3) (j : Fin 3) :
    pderiv j (vecNormSq (n := 3)) x = 2 * x j := by
  have hd : HasFDerivAt (fun y : Vec 3 => ∑ i : Fin 3, y i * y i)
      (∑ i : Fin 3, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt (x := x)
    have hmul : HasFDerivAt (fun y : Vec 3 => y i * y i)
        (x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i +
          x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
      hp.fun_mul hp
    convert hmul using 1
    ext v; simp; ring
  have hdef : (vecNormSq (n := 3)) = fun y : Vec 3 => ∑ i : Fin 3, y i * y i := rfl
  unfold pderiv
  rw [hdef, hd.fderiv]
  change (∑ i : Fin 3, (2 * x i) * (Pi.single j (1 : ℝ) : Vec 3) i) = 2 * x j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma pderiv_Q0Vec (x : Vec 3) (k : Fin 5) (j : Fin 3) :
    pderiv j (fun y => Q0Vec y k) x = WMat x k j := by
  unfold pderiv
  have hp (i : Fin 3) : HasFDerivAt (fun y : Vec 3 => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt (x := x)
  have hsq (i : Fin 3) : HasFDerivAt (fun y : Vec 3 => y i ^ 2)
      ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
    have hmul := (hp i).fun_mul (hp i)
    have heq : (fun y : Vec 3 => y i * y i) = fun y => y i ^ 2 := funext fun y => (pow_two _).symm
    rw [heq] at hmul
    convert hmul using 1
    ext v; simp; ring
  fin_cases k
  · change (fderiv ℝ (fun y => Q0Vec y 0) x) (Pi.single j 1) = WMat x 0 j
    have hd : HasFDerivAt (fun y : Vec 3 => Q0Vec y 0)
        ((Real.sqrt 3 / 2 : ℝ) • (((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) -
          ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1))) x :=
      ((hsq 0).fun_sub (hsq 1)).const_mul (Real.sqrt 3 / 2)
    rw [hd.fderiv]; fin_cases j <;> simp [WMat] <;> ring
  · change (fderiv ℝ (fun y => Q0Vec y 1) x) (Pi.single j 1) = WMat x 1 j
    have hd : HasFDerivAt (fun y : Vec 3 => Q0Vec y 1)
        ((1 / 2 : ℝ) • ((((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
          ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) -
          ((4 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2))) x := by
      have h2 : HasFDerivAt (fun y : Vec 3 => 2 * y 2 ^ 2)
          ((4 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) x := by
        convert (hsq 2).const_mul (2 : ℝ) using 1
        ext v; simp; ring
      exact (((hsq 0).fun_add (hsq 1)).fun_sub h2).const_mul (1 / 2)
    rw [hd.fderiv]; fin_cases j <;> simp [WMat] <;> ring
  · change (fderiv ℝ (fun y => Q0Vec y 2) x) (Pi.single j 1) = WMat x 2 j
    have hd : HasFDerivAt (fun y : Vec 3 => Q0Vec y 2)
        ((Real.sqrt 3 : ℝ) • ((x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
          (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1))) x := by
      have hs : HasFDerivAt (fun y : Vec 3 => Real.sqrt 3 * (y 0 * y 1))
          ((Real.sqrt 3 : ℝ) • (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
            x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)) x :=
        ((hp 0).fun_mul (hp 1)).const_mul (Real.sqrt 3)
      have heq : (fun y : Vec 3 => Q0Vec y 2) = fun y => Real.sqrt 3 * (y 0 * y 1) := rfl
      rw [heq]
      convert hs using 1
      ext v; change Real.sqrt 3 * (x 1 * v 0 + x 0 * v 1) = Real.sqrt 3 * (x 0 * v 1 + x 1 * v 0); ring
    rw [hd.fderiv]; fin_cases j <;> simp [WMat]
  · change (fderiv ℝ (fun y => Q0Vec y 3) x) (Pi.single j 1) = WMat x 3 j
    have hd : HasFDerivAt (fun y : Vec 3 => Q0Vec y 3)
        ((Real.sqrt 3 : ℝ) • ((x 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
          (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2))) x := by
      have hs : HasFDerivAt (fun y : Vec 3 => Real.sqrt 3 * (y 0 * y 2))
          ((Real.sqrt 3 : ℝ) • (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 +
            x 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)) x :=
        ((hp 0).fun_mul (hp 2)).const_mul (Real.sqrt 3)
      have heq : (fun y : Vec 3 => Q0Vec y 3) = fun y => Real.sqrt 3 * (y 0 * y 2) := rfl
      rw [heq]
      convert hs using 1
      ext v; change Real.sqrt 3 * (x 2 * v 0 + x 0 * v 2) = Real.sqrt 3 * (x 0 * v 2 + x 2 * v 0); ring
    rw [hd.fderiv]; fin_cases j <;> simp [WMat]
  · change (fderiv ℝ (fun y => Q0Vec y 4) x) (Pi.single j 1) = WMat x 4 j
    have hd : HasFDerivAt (fun y : Vec 3 => Q0Vec y 4)
        ((Real.sqrt 3 : ℝ) • ((x 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) +
          (x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2))) x := by
      have hs : HasFDerivAt (fun y : Vec 3 => Real.sqrt 3 * (y 1 * y 2))
          ((Real.sqrt 3 : ℝ) • (x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 +
            x 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) x :=
        ((hp 1).fun_mul (hp 2)).const_mul (Real.sqrt 3)
      have heq : (fun y : Vec 3 => Q0Vec y 4) = fun y => Real.sqrt 3 * (y 1 * y 2) := rfl
      rw [heq]
      convert hs using 1
      ext v; change Real.sqrt 3 * (x 2 * v 1 + x 1 * v 2) = Real.sqrt 3 * (x 1 * v 2 + x 2 * v 1); ring
    rw [hd.fderiv]; fin_cases j <;> simp [WMat]

private lemma WMat_dot_x (x : Vec 3) (k : Fin 5) :
    ∑ j : Fin 3, WMat x k j * x j = 2 * Q0Vec x k := by
  fin_cases k <;> simp [Fin.sum_univ_three, WMat, Q0Vec] <;> ring

private lemma RMat_dot_x (x : Vec 3) (k : Fin 5) :
    ∑ j : Fin 3, RMat x k j * x j = vecNormSq x * Q0Vec x k := by
  simp only [RMat, vecNormSq, vecDot, Fin.sum_univ_three]
  ring

private lemma TMat_dot_x (x : Vec 3) (k : Fin 5) :
    ∑ j : Fin 3, (vecNormSq x * WMat x k j - 2 * RMat x k j) * x j = 0 := by
  have h1 := WMat_dot_x x k
  have h2 := RMat_dot_x x k
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  ring

private lemma WMat_div_zero (x : Vec 3) (k : Fin 5) :
    ∑ j : Fin 3, pderiv j (fun y => WMat y k j) x = 0 := by
  have hlin (c : ℝ) (i j : Fin 3) :
      pderiv j (fun y : Vec 3 => c * y i) x = if j = i then c else 0 := by
    have hd : HasFDerivAt (fun y : Vec 3 => c * y i)
        (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
      simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt (x := x)).const_mul c
    unfold pderiv; rw [hd.fderiv]
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne (Ne.symm h), h]
  have hconst (j : Fin 3) : pderiv j (fun _ : Vec 3 => (0 : ℝ)) x = 0 := by
    unfold pderiv; simp
  fin_cases k
  · simp only [Fin.sum_univ_three, WMat]
    rw [hlin (Real.sqrt 3) 0 0, hlin (-Real.sqrt 3) 1 1, hconst 2]
    simp
  · simp only [Fin.sum_univ_three, WMat]
    have h0 : (fun y : Vec 3 => y 0) = fun y => (1 : ℝ) * y 0 := by funext y; ring
    have h1 : (fun y : Vec 3 => y 1) = fun y => (1 : ℝ) * y 1 := by funext y; ring
    rw [h0, h1, hlin 1 0 0, hlin 1 1 1, hlin (-2) 2 2]
    norm_num
  · simp only [Fin.sum_univ_three, WMat]
    rw [hlin (Real.sqrt 3) 1 0, hlin (Real.sqrt 3) 0 1, hconst 2]
    simp
  · simp only [Fin.sum_univ_three, WMat]
    rw [hlin (Real.sqrt 3) 2 0, hconst 1, hlin (Real.sqrt 3) 0 2]
    simp
  · simp only [Fin.sum_univ_three, WMat]
    rw [hconst 0, hlin (Real.sqrt 3) 2 1, hlin (Real.sqrt 3) 1 2]
    simp

private lemma RMat_div (x : Vec 3) (k : Fin 5) :
    ∑ j : Fin 3, pderiv j (fun y => RMat y k j) x = 5 * Q0Vec x k := by
  have hQ : DifferentiableAt ℝ (fun y => Q0Vec y k) x := by
    fin_cases k <;> simp [Q0Vec] <;> fun_prop
  have hterm (j : Fin 3) :
      pderiv j (fun y => RMat y k j) x = WMat x k j * x j + Q0Vec x k := by
    have hpj : HasFDerivAt (fun y : Vec 3 => y j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt (x := x)
    have hd := hQ.hasFDerivAt.fun_mul hpj
    unfold RMat pderiv
    rw [hd.fderiv]
    have hq := pderiv_Q0Vec x k j
    unfold pderiv at hq
    change Q0Vec x k * (Pi.single j (1 : ℝ) : Vec 3) j +
      x j * (fderiv ℝ (fun y => Q0Vec y k) x) (Pi.single j 1) = WMat x k j * x j + Q0Vec x k
    rw [hq, Pi.single_eq_same]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, WMat_dot_x, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma TMat_div (x : Vec 3) (k : Fin 5) :
    ∑ j : Fin 3, pderiv j (fun y => vecNormSq y * WMat y k j - 2 * RMat y k j) x =
      -6 * Q0Vec x k := by
  have hterm (j : Fin 3) :
      pderiv j (fun y => vecNormSq y * WMat y k j - 2 * RMat y k j) x =
        2 * (WMat x k j * x j) + vecNormSq x * pderiv j (fun y => WMat y k j) x -
          2 * pderiv j (fun y => RMat y k j) x := by
    have h1 : DifferentiableAt ℝ (vecNormSq (n := 3)) x :=
      vecNormSq_smooth.differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun y => WMat y k j) x :=
      ((contDiff_pi.mp (contDiff_pi.mp WMat_smooth k) j).differentiable (by simp) x)
    have h3 : DifferentiableAt ℝ (fun y => RMat y k j) x :=
      ((contDiff_pi.mp (contDiff_pi.mp RMat_smooth k) j).differentiable (by simp) x)
    have hd := (h1.hasFDerivAt.fun_mul h2.hasFDerivAt).fun_sub (h3.hasFDerivAt.const_mul 2)
    unfold pderiv
    rw [hd.fderiv]
    have hn := pderiv_vecNormSq x j
    unfold pderiv at hn
    change (vecNormSq x * (fderiv ℝ (fun y => WMat y k j) x) (Pi.single j 1) +
        WMat x k j * (fderiv ℝ (vecNormSq (n := 3)) x) (Pi.single j 1)) -
        2 * (fderiv ℝ (fun y => RMat y k j) x) (Pi.single j 1) = _
    rw [hn]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    WMat_dot_x, WMat_div_zero, RMat_div]
  ring

private lemma WMat_smul (s : ℝ) (x : Vec 3) (k : Fin 5) (j : Fin 3) :
    WMat (s • x) k j = s * WMat x k j := by
  fin_cases k <;> fin_cases j <;> simp [WMat, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma RMat_smul (s : ℝ) (x : Vec 3) (k : Fin 5) (j : Fin 3) :
    RMat (s • x) k j = s ^ 3 * RMat x k j := by
  fin_cases k <;> simp [RMat, Q0Vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma GField_paramV_dot_x (x : Vec 3) (t : ℝ) (i : Fin 10) :
    ∑ j : Fin 3, GField (paramV x t) i j * x j =
      (1 / Real.sqrt (vecNormSq x - t)) *
        if h : i.1 < 5 then (1 / 5 : ℝ) * Q0Vec x ⟨i.1, h⟩
        else (19 / 5 : ℝ) * Q0Vec x ⟨i.1 - 5, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.2⟩ := by
  let s0 : ℝ := 1 / Real.sqrt (vecNormSq x - t)
  have hpv : paramV x t = s0 • x := by
    funext l; simp [paramV, s0, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hnorm : vecNormSq (paramV x t) = s0 ^ 2 * vecNormSq x := by
    rw [hpv]
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  by_cases hi : i.1 < 5
  · simp only [GField, hi, ↓reduceDIte, hnorm]
    simp only [hpv, WMat_smul, RMat_smul]
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      WMat_dot_x, RMat_dot_x]
    ring
  · simp only [GField, hi, ↓reduceDIte, hnorm]
    simp only [hpv, WMat_smul, RMat_smul]
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      WMat_dot_x, RMat_dot_x]
    ring

private lemma seed_flux_divergence_annulus (x : Vec 3) (t : ℝ) (ht : t < 0)
    (hx : 1 / 2 ≤ vecNormSq x) :
    deriv (fun s => seedU x s) t =
      rowDiv (fun y => seedFlux (y, t)) x := by
  have hd : 0 < vecNormSq x - t := by linarith
  have h_dt : deriv (fun s => seedU x s) t =
      (spaceCut (vecNormSq x) / 2) • rowDiv (fun y => GField (paramV y t)) x := by
    have hlu : DifferentiableAt ℝ (fun s => localU x s) t :=
      ((localU_contDiffAt x t hd).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hsu : HasDerivAt (fun s => seedU x s) (spaceCut (vecNormSq x) • deriv (fun s => localU x s) t) t :=
      hlu.hasDerivAt.fun_const_smul (spaceCut (vecNormSq x))
    rw [hsu.deriv, localU_div_GField_eq_two_dt x t hd, smul_smul]
    congr 1; ring
  rw [h_dt]
  funext i
  have hG : ∀ j : Fin 3, DifferentiableAt ℝ (fun y => GField (paramV y t) i j) x := by
    intro j
    have hs : ContDiffAt ℝ ∞ (fun y => GField (paramV y t)) x :=
      GField_contDiff.contDiffAt.comp x
        ((paramV_smooth (x, t) hd).comp x (contDiffAt_id.prodMk contDiffAt_const))
    exact (contDiffAt_pi.mp (contDiffAt_pi.mp hs i) j).differentiableAt (by simp)
  have hcut : DifferentiableAt ℝ (fun y : Vec 3 => spaceCut (vecNormSq y) / 2) x :=
    (((spaceCut.contDiff.comp vecNormSq_smooth).div_const 2).differentiable (by simp) x)
  have hcut_pderiv (j : Fin 3) :
      pderiv j (fun y : Vec 3 => spaceCut (vecNormSq y) / 2) x =
        deriv spaceCut (vecNormSq x) * x j := by
    have h1 : HasDerivAt (fun r : ℝ => spaceCut r / 2) (deriv spaceCut (vecNormSq x) / 2) (vecNormSq x) :=
      (((spaceCut.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (vecNormSq x)).hasDerivAt).div_const 2
    have h2 : HasFDerivAt (fun y : Vec 3 => spaceCut (vecNormSq y) / 2)
        ((deriv spaceCut (vecNormSq x) / 2) • fderiv ℝ (vecNormSq (n := 3)) x) x :=
      h1.comp_hasFDerivAt x (vecNormSq_smooth.differentiable (by simp) x).hasFDerivAt
    unfold pderiv
    rw [h2.fderiv]
    have hn := pderiv_vecNormSq x j
    unfold pderiv at hn
    change (deriv spaceCut (vecNormSq x) / 2) * (fderiv ℝ (vecNormSq (n := 3)) x) (Pi.single j 1) = _
    rw [hn]; ring
  let φ : ℝ → ℝ := fun r => deriv spaceCut r / (6 * Real.sqrt (r - t))
  have hφ_diff : DifferentiableAt ℝ φ (vecNormSq x) := by
    have hdc : ContDiff ℝ ∞ (deriv spaceCut) := dir_smooth spaceCut spaceCut.contDiff 1
    have hsq : ContDiffAt ℝ ∞ (fun r : ℝ => Real.sqrt (r - t)) (vecNormSq x) :=
      (contDiffAt_id.sub contDiffAt_const).sqrt hd.ne'
    exact ((hdc.contDiffAt.div (contDiffAt_const.mul hsq)
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hd).ne')).differentiableAt (by simp))
  have ha_diff : DifferentiableAt ℝ (fun y : Vec 3 => φ (vecNormSq y)) x :=
    hφ_diff.comp x (vecNormSq_smooth.differentiable (by simp) x)
  have ha_pderiv (j : Fin 3) :
      pderiv j (fun y : Vec 3 => φ (vecNormSq y)) x =
        deriv φ (vecNormSq x) * (2 * x j) := by
    have hcomp : HasFDerivAt (fun y : Vec 3 => φ (vecNormSq y))
        (deriv φ (vecNormSq x) • fderiv ℝ (vecNormSq (n := 3)) x) x :=
      hφ_diff.hasDerivAt.comp_hasFDerivAt x
        (vecNormSq_smooth.differentiable (by simp) x).hasFDerivAt
    unfold pderiv
    rw [hcomp.fderiv]
    have hn := pderiv_vecNormSq x j
    unfold pderiv at hn
    change deriv φ (vecNormSq x) * (fderiv ℝ (vecNormSq (n := 3)) x) (Pi.single j 1) = _
    rw [hn]
  have hT_diff (k : Fin 5) (j : Fin 3) :
      DifferentiableAt ℝ (fun y : Vec 3 => vecNormSq y * WMat y k j - 2 * RMat y k j) x := by
    have h1 := vecNormSq_smooth.differentiable (by simp) x
    have h2 := (contDiff_pi.mp (contDiff_pi.mp WMat_smooth k) j).differentiable (by simp) x
    have h3 := (contDiff_pi.mp (contDiff_pi.mp RMat_smooth k) j).differentiable (by simp) x
    exact (h1.mul h2).sub (h3.const_mul 2)
  let c : ℝ := if i.1 < 5 then 1 / 5 else 19 / 5
  let k : Fin 5 := if h : i.1 < 5 then ⟨i.1, h⟩ else ⟨i.1 - 5, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.2⟩
  have hflux_i : ∀ y : Vec 3, ∀ j : Fin 3,
      seedFlux (y, t) i j =
        (spaceCut (vecNormSq y) / 2) * GField (paramV y t) i j +
          c * (φ (vecNormSq y) * (vecNormSq y * WMat y k j - 2 * RMat y k j)) := by
    intro y j
    by_cases hi : i.1 < 5
    · simp only [seedFlux, hi, ↓reduceDIte, ↓reduceIte, c, k, φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [seedFlux, hi, ↓reduceDIte, ↓reduceIte, c, k, φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hdiv_term (j : Fin 3) :
      pderiv j (fun y => seedFlux (y, t) i j) x =
        (spaceCut (vecNormSq x) / 2) * pderiv j (fun y => GField (paramV y t) i j) x +
        deriv spaceCut (vecNormSq x) * (GField (paramV x t) i j * x j) +
        c * (2 * deriv φ (vecNormSq x) * ((vecNormSq x * WMat x k j - 2 * RMat x k j) * x j) +
          φ (vecNormSq x) * pderiv j (fun y => vecNormSq y * WMat y k j - 2 * RMat y k j) x) := by
    have heq : (fun y => seedFlux (y, t) i j) =
        fun y => (spaceCut (vecNormSq y) / 2) * GField (paramV y t) i j +
          c * (φ (vecNormSq y) * (vecNormSq y * WMat y k j - 2 * RMat y k j)) :=
      funext fun y => hflux_i y j
    rw [heq]
    have hd1 := hcut.hasFDerivAt.fun_mul (hG j).hasFDerivAt
    have hd2 := (ha_diff.hasFDerivAt.fun_mul (hT_diff k j).hasFDerivAt).const_mul c
    unfold pderiv
    rw [(hd1.fun_add hd2).fderiv]
    have hc' := hcut_pderiv j
    have ha' := ha_pderiv j
    unfold pderiv at hc' ha'
    change ((spaceCut (vecNormSq x) / 2) * (fderiv ℝ (fun y => GField (paramV y t) i j) x) (Pi.single j 1) +
        GField (paramV x t) i j * (fderiv ℝ (fun y : Vec 3 => spaceCut (vecNormSq y) / 2) x) (Pi.single j 1)) +
        c * (φ (vecNormSq x) * (fderiv ℝ (fun y => vecNormSq y * WMat y k j - 2 * RMat y k j) x) (Pi.single j 1) +
          (vecNormSq x * WMat x k j - 2 * RMat x k j) * (fderiv ℝ (fun y : Vec 3 => φ (vecNormSq y)) x) (Pi.single j 1)) = _
    rw [hc', ha']
    ring
  change (spaceCut (vecNormSq x) / 2) * ∑ j : Fin 3, pderiv j (fun y => GField (paramV y t) i j) x =
    ∑ j : Fin 3, pderiv j (fun y => seedFlux (y, t) i j) x
  have hsum : (∑ j : Fin 3, pderiv j (fun y => seedFlux (y, t) i j) x) =
      (spaceCut (vecNormSq x) / 2) * (∑ j : Fin 3, pderiv j (fun y => GField (paramV y t) i j) x) +
      deriv spaceCut (vecNormSq x) * (∑ j : Fin 3, GField (paramV x t) i j * x j) +
      c * (2 * deriv φ (vecNormSq x) * (∑ j : Fin 3, (vecNormSq x * WMat x k j - 2 * RMat x k j) * x j) +
        φ (vecNormSq x) * (∑ j : Fin 3, pderiv j (fun y => vecNormSq y * WMat y k j - 2 * RMat y k j) x)) := by
    simp_rw [hdiv_term]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum, TMat_dot_x, TMat_div, GField_paramV_dot_x]
  have hck : (if h : i.1 < 5 then (1 / 5 : ℝ) * Q0Vec x ⟨i.1, h⟩
      else (19 / 5 : ℝ) * Q0Vec x ⟨i.1 - 5, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.2⟩) =
      c * Q0Vec x k := by
    dsimp only [c, k]
    split_ifs <;> rfl
  rw [hck]
  simp only [φ]
  ring

private lemma seed_flux_divergence (x : Vec 3) (t : ℝ) (ht : t < 0) :
    deriv (fun s => seedU x s) t =
      rowDiv (fun y => seedFlux (y, t)) x := by
  by_cases hr : vecNormSq x < 1 / 2
  · have hd : 0 < vecNormSq x - t := by linarith [vec_sq_nonneg x]
    have he : (fun s => seedU x s) = (fun s => localU x s) :=
      funext (seedU_core x hr)
    rw [he]
    have hg : DifferentiableAt ℝ (fun y => GField (paramV y t)) x := by
      have hs : ContDiffAt ℝ ∞ (fun y => paramV y t) x :=
        (paramV_smooth (x, t) hd).comp x
          (contDiffAt_id.prodMk contDiffAt_const)
      exact (GField_contDiff.contDiffAt.comp x hs).differentiableAt (by simp)
    have hdv : rowDiv (fun y => seedFlux (y, t)) x =
        (1 / 2 : ℝ) • rowDiv (fun y => GField (paramV y t)) x := by
      funext i
      change (∑ j, pderiv j (fun y => seedFlux (y, t) i j) x) =
        (1 / 2 : ℝ) * ∑ j, pderiv j (fun y => GField (paramV y t) i j) x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have he' : (fun y => seedFlux (y, t) i j) =ᶠ[𝓝 x]
          (fun y => (1 / 2 : ℝ) * GField (paramV y t) i j) := by
        filter_upwards [vecNormSq_smooth.continuous.continuousAt.eventually
          (Iio_mem_nhds hr)] with y hy
        rw [seedFlux_core y t hy]
        rfl
      have hj : DifferentiableAt ℝ (fun y => GField (paramV y t) i j) x :=
        differentiableAt_pi.mp (differentiableAt_pi.mp hg i) j
      unfold pderiv
      rw [he'.fderiv_eq]
      exact dir_mul_const_left (1 / 2) _ _ _ hj
    rw [hdv, localU_div_GField_eq_two_dt x t hd, smul_smul]
    norm_num
  · exact seed_flux_divergence_annulus x t ht (le_of_not_gt hr)

private def liftedU (x : Vec 3) (t : ℝ) : Vec 10 :=
  periodicLift (Function.uncurry seedU) (x, t)

private def liftedB (F₀ : SmallMat → ℝ) : ST → SmallMat :=
  periodicLift (seedB F₀)

private lemma liftedU_eq (x : Vec 3) (k : Fin 3 → ℤ)
    (hk : ‖x + periodVec k‖ < 4) (t : ℝ) :
    liftedU x t = seedU (x + periodVec k) t :=
  periodicLift_eq _ seedU_outside x k hk t

private lemma liftedA_eq (x : Vec 3) (k : Fin 3 → ℤ)
    (hk : ‖x + periodVec k‖ < 4) (t : ℝ) :
    fieldA liftedU (x, t) = fieldA seedU (x + periodVec k, t) := by
  funext i j
  have he : (fun y => liftedU y t i) =ᶠ[𝓝 x]
      (fun y => seedU (y + periodVec k) t i) := by
    filter_upwards [shift_near x k hk] with y hy
    rw [liftedU_eq y k hy]
  change fderiv ℝ (fun y => liftedU y t i) x (Pi.single j 1) =
    fderiv ℝ (fun y => seedU y t i) (x + periodVec k) (Pi.single j 1)
  rw [he.fderiv_eq, translated_fderiv (fun y => seedU y t i)]

private lemma liftedA_germ (p : ST) (k : Fin 3 → ℤ)
    (hk : ‖p.1 + periodVec k‖ < 4) :
    fieldA liftedU =ᶠ[𝓝 p]
      (fun q => fieldA seedU (q.1 + periodVec k, q.2)) := by
  filter_upwards [shift_near_st p k hk] with q hq
  exact liftedA_eq q.1 k hq q.2

private lemma liftedA_periodic (t : ℝ) :
    IsPeriodic (fun x => fieldA liftedU (x, t)) := by
  intro x l
  let k := chosenShift x
  have he : x + periodVec l + periodVec (k - l) = x + periodVec k := by
    rw [periodVec_sub]
    abel
  have hk : ‖x + periodVec l + periodVec (k - l)‖ < 4 := by
    rw [he]
    exact chosenShift_spec x
  change fieldA liftedU (x + periodVec l, t) = fieldA liftedU (x, t)
  rw [liftedA_eq _ _ hk, he, liftedA_eq x k (chosenShift_spec x)]

private lemma shift_st_smooth (k : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (fun q : ST => (q.1 + periodVec k, q.2)) := by
  fun_prop

private lemma shifted_good (p : ST) (hp : p ∈ goodSet) (k : Fin 3 → ℤ) :
    0 < vecNormSq (p.1 + periodVec k) - p.2 := by
  have ht : p.2 ≤ 0 := hp.1.2
  have hn := vec_sq_nonneg (p.1 + periodVec k)
  by_contra! h
  have ht0 : p.2 = 0 := by linarith
  have hx0 : vecNormSq (p.1 + periodVec k) = 0 := by linarith
  apply hp.2
  refine ⟨ht0, ?_⟩
  intro i
  refine ⟨-k i, ?_⟩
  have hi := vec_coord_le (p.1 + periodVec k) i
  rw [vecNorm, hx0, Real.sqrt_zero, abs_nonpos_iff] at hi
  change p.1 i = 2 * Real.pi * ((-k i : ℤ) : ℝ)
  simp only [Pi.add_apply, periodVec] at hi
  rw [Int.cast_neg]
  linarith

private lemma liftedU_smooth (p : ST) (hp : p ∈ goodSet) :
    ContDiffAt ℝ ∞ (Function.uncurry liftedU) p := by
  let k := chosenShift p.1
  have hs := seedU_smooth (p.1 + periodVec k, p.2) (shifted_good p hp k)
  have hc : ContDiffAt ℝ ∞ (Function.uncurry seedU ∘ fun q : ST => (q.1 + periodVec k, q.2)) p :=
    hs.comp p (shift_st_smooth k).contDiffAt
  exact hc.congr_of_eventuallyEq
    (periodicLift_germ _ seedU_outside p k (chosenShift_spec p.1))

private lemma liftedU_initial :
    ContDiff ℝ ∞ (fun x => liftedU x (-1)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hp : (x, (-1 : ℝ)) ∈ goodSet := by
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    rintro ⟨h, _⟩
    norm_num at h
  exact (liftedU_smooth _ hp).comp x
    (contDiffAt_id.prodMk contDiffAt_const)

private lemma liftedU_singular :
    ¬ DifferentiableAt ℝ (fun x => liftedU x 0) 0 := by
  intro hd
  have hn : ‖(0 : Vec 3) + periodVec 0‖ < 4 := by
    rw [periodVec_zero]
    norm_num
  have hr : vecNormSq (0 : Vec 3) < 1 / 2 := by
    norm_num [vecNormSq, vecDot]
  have he : (fun x => localU x 0) =ᶠ[𝓝 (0 : Vec 3)]
      (fun x => liftedU x 0) := by
    filter_upwards [shift_near 0 0 hn,
      vecNormSq_smooth.continuous.continuousAt.eventually
        (Iio_mem_nhds hr)] with x hx hx'
    rw [liftedU_eq x 0 hx, periodVec_zero, add_zero, seedU_core x hx']
  exact localU_not_differentiableAt_zero (hd.congr_of_eventuallyEq he)

private lemma liftedU_continuous :
    ContinuousOn (Function.uncurry liftedU) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0) := by
  intro p hp
  let k := chosenShift p.1
  let f : ST → ST := fun q => (q.1 + periodVec k, q.2)
  have hm : MapsTo f (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0)
      (Set.univ ×ˢ Set.Iic (0 : ℝ)) :=
    fun _ hq => ⟨Set.mem_univ _, hq.2.2⟩
  have hc : ContinuousOn f (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0) :=
    (shift_st_smooth k).continuous.continuousOn
  have hs := (seedU_continuous.comp hc hm) p hp
  have he : Function.uncurry liftedU =ᶠ[𝓝 p] Function.uncurry seedU ∘ f :=
    periodicLift_germ _ seedU_outside p k (chosenShift_spec p.1)
  exact hs.congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds)
    he.eq_of_nhds

private lemma liftedA_smooth (p : ST) (k : Fin 3 → ℤ)
    (hk : ‖p.1 + periodVec k‖ < 4)
    (hd : 0 < vecNormSq (p.1 + periodVec k) - p.2) :
    ContDiffAt ℝ ∞ (fieldA liftedU) p := by
  have hs := seedA_smooth (p.1 + periodVec k, p.2) hd
  have hc : ContDiffAt ℝ ∞ (fieldA seedU ∘ fun q : ST => (q.1 + periodVec k, q.2)) p :=
    hs.comp p (shift_st_smooth k).contDiffAt
  exact hc.congr_of_eventuallyEq (liftedA_germ p k hk)

private lemma liftedB_smooth (F₀ : SmallMat → ℝ)
    (hF : ContDiff ℝ ∞ F₀) (hzero : gradF F₀ 0 = 0)
    (p : ST) (hp : p ∈ wideSlab) :
    ContDiffAt ℝ ∞ (liftedB F₀) p := by
  let k := chosenShift p.1
  have hm : (p.1 + periodVec k, p.2) ∈ wideSlab := ⟨Set.mem_univ _, hp.2⟩
  have hs := seedB_smooth F₀ hF _ hm
  have hc : ContDiffAt ℝ ∞ (seedB F₀ ∘ fun q : ST => (q.1 + periodVec k, q.2)) p :=
    hs.comp p (shift_st_smooth k).contDiffAt
  exact hc.congr_of_eventuallyEq
    (periodicLift_germ _ (seedB_outside F₀ hzero) p k (chosenShift_spec p.1))

private lemma lifted_regular (F₀ : SmallMat → ℝ)
    (hzero : gradF F₀ 0 = 0) (p : ST) (hp : p ∈ wideSlab) :
    ContDiffAt ℝ ∞ (fieldA liftedU) p ∨
      liftedB F₀ =ᶠ[𝓝 p] (fun _ => 0) := by
  let k := chosenShift p.1
  have hm : (p.1 + periodVec k, p.2) ∈ wideSlab := ⟨Set.mem_univ _, hp.2⟩
  rcases seed_regular F₀ _ hm with hd | hz
  · exact Or.inl (liftedA_smooth p k (chosenShift_spec p.1) hd)
  · right
    have he := periodicLift_germ _ (seedB_outside F₀ hzero) p k
      (chosenShift_spec p.1)
    exact he.trans ((shift_st_smooth k).continuous.continuousAt.eventually hz)

private lemma lifted_equation (F₀ : SmallMat → ℝ)
    (hmatch : ∀ v : Vec 3, vecNorm v ≤ 1 →
      gradF F₀ (PField v) = (1 / 2 : ℝ) • GField v)
    (hzero : gradF F₀ 0 = 0) (x : Vec 3) (t : ℝ) (ht : t < 0) :
    deriv (fun s => liftedU x s) t =
      rowDiv (fun y => gradF F₀ (fieldA liftedU (y, t)) + liftedB F₀ (y, t)) x := by
  let k := chosenShift x
  have hk : ‖x + periodVec k‖ < 4 := chosenShift_spec x
  have he : (fun s => liftedU x s) = (fun s => seedU (x + periodVec k) s) :=
    funext (liftedU_eq x k hk)
  rw [he, seed_flux_divergence _ _ ht]
  funext i
  unfold rowDiv
  apply Finset.sum_congr rfl
  intro j _
  have hf :
      (fun y => (gradF F₀ (fieldA liftedU (y, t)) + liftedB F₀ (y, t)) i j)
        =ᶠ[𝓝 x] (fun y => seedFlux (y + periodVec k, t) i j) := by
    filter_upwards [shift_near x k hk] with y hy
    have hb : liftedB F₀ (y, t) = seedB F₀ (y + periodVec k, t) :=
      periodicLift_eq _ (seedB_outside F₀ hzero) y k hy t
    rw [liftedA_eq y k hy t, hb, seed_flux_match F₀ hmatch _ _ ht]
  unfold pderiv
  rw [hf.fderiv_eq, translated_fderiv (fun y => seedFlux (y, t) i j)]

private lemma seedA_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Vec 3, ∀ t ∈ Set.Ico (-1 : ℝ) 0,
      ‖fieldA seedU (x, t)‖ ≤ M := by
  let D : Set ST :=
    (Metric.closedBall (0 : Vec 3) 1 ×ˢ Set.Icc (-1 : ℝ) 0) ∩
      {p | 1 / 4 ≤ vecNormSq p.1}
  have hc : Continuous (fun q : ST => vecNormSq q.1) :=
    vecNormSq_smooth.continuous.comp continuous_fst
  have hD : IsCompact D :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
      (isClosed_le continuous_const hc)
  have ha : ContinuousOn (fieldA seedU) D := by
    intro p hp
    have hr : 1 / 4 ≤ vecNormSq p.1 := hp.2
    have ht : p.2 ≤ 0 := hp.1.2.2
    exact (seedA_smooth p (by linarith)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (hD.image_of_continuousOn ha).isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Vec 3) 1).image
    PField_contDiff.continuous).isBounded.exists_norm_le
  refine ⟨max 0 (max C B), le_max_left _ _, ?_⟩
  intro x t ht
  by_cases hx : 1 ≤ ‖x‖
  · rw [seedA_outside x hx t, norm_zero]
    exact le_max_left _ _
  by_cases hr : vecNormSq x < 1 / 2
  · have hd : 0 < vecNormSq x - t := by linarith [vec_sq_nonneg x, ht.2]
    rw [seedA_core x t hr hd]
    have hm : paramV x t ∈ Metric.closedBall (0 : Vec 3) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_vecNorm _).trans
        (localU_param_norm_le_one x t ht.2.le hd)
    exact (hB _ ⟨_, hm, rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · have hm : (x, t) ∈ D := by
      refine ⟨⟨?_, ht.1, ht.2.le⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (lt_of_not_ge hx).le
      · change 1 / 4 ≤ vecNormSq x
        linarith
    exact (hC _ ⟨_, hm, rfl⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))

private lemma liftedA_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Vec 3, ∀ t ∈ Set.Ico (-1 : ℝ) 0,
      ‖fieldA liftedU (x, t)‖ ≤ M := by
  obtain ⟨M, hM, hb⟩ := seedA_bounded
  refine ⟨M, hM, ?_⟩
  intro x t ht
  rw [liftedA_eq x _ (chosenShift_spec x) t]
  exact hb _ _ ht

private lemma coord_fderiv_bound (f : Vec 3 → ℝ) (x : Vec 3) (M : ℝ)
    (hM : 0 ≤ M) (hb : ∀ j : Fin 3, |pderiv j f x| ≤ M) :
    ‖fderiv ℝ f x‖ ≤ 3 * M := by
  let L := fderiv ℝ f x
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have he : z = ∑ j : Fin 3, z j • (Pi.single j (1 : ℝ) : Vec 3) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hterm (j : Fin 3) :
      ‖L (z j • (Pi.single j (1 : ℝ) : Vec 3))‖ ≤ M * ‖z‖ := by
    rw [map_smul, norm_smul, mul_comm]
    have hj : ‖L (Pi.single j (1 : ℝ))‖ ≤ M := by
      rw [Real.norm_eq_abs]
      exact hb j
    exact mul_le_mul hj (norm_le_pi_norm z j) (norm_nonneg _) hM
  calc
    ‖L z‖ = ‖∑ j : Fin 3, L (z j • (Pi.single j (1 : ℝ) : Vec 3))‖ := by
      rw [← map_sum, ← he]
    _ ≤ ∑ j : Fin 3, ‖L (z j • (Pi.single j (1 : ℝ) : Vec 3))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, M * ‖z‖ := Finset.sum_le_sum fun j _ => hterm j
    _ = 3 * M * ‖z‖ := by simp; ring

private lemma liftedU_coord_lipschitz (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x : Vec 3, ∀ t ∈ Set.Ico (-1 : ℝ) 0,
      ‖fieldA liftedU (x, t)‖ ≤ M)
    (t : ℝ) (ht : t ∈ Set.Ico (-1 : ℝ) 0)
    (x y : Vec 3) (i : Fin 10) :
    |liftedU x t i - liftedU y t i| ≤ 3 * M * vecNorm (x - y) := by
  let f : Vec 3 → ℝ := fun z => liftedU z t i
  have hd : ∀ z : Vec 3, DifferentiableAt ℝ f z := by
    intro z
    have hm : (z, t) ∈ goodSet :=
      ⟨⟨ht.1, ht.2.le⟩, fun h => ht.2.ne h.1⟩
    have hs : ContDiffAt ℝ ∞ (fun w => liftedU w t) z :=
      (liftedU_smooth _ hm).comp z (contDiffAt_id.prodMk contDiffAt_const)
    exact (contDiffAt_pi.mp hs i).differentiableAt (by simp)
  have hbound : ∀ z : Vec 3, ‖fderiv ℝ f z‖ ≤ 3 * M := by
    intro z
    apply coord_fderiv_bound f z M hM
    intro j
    have h₁ := norm_le_pi_norm (fieldA liftedU (z, t)) i
    have h₂ := norm_le_pi_norm (fieldA liftedU (z, t) i) j
    rw [Real.norm_eq_abs] at h₂
    exact h₂.trans (h₁.trans (hb z t ht))
  have hh := (convex_univ : Convex ℝ (Set.univ : Set (Vec 3))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => hbound z) (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (norm_le_vecNorm _) (by positivity))

private lemma liftedU_coord_lipschitz_closed (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x : Vec 3, ∀ t ∈ Set.Ico (-1 : ℝ) 0,
      ‖fieldA liftedU (x, t)‖ ≤ M)
    (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 0)
    (x y : Vec 3) (i : Fin 10) :
    |liftedU x t i - liftedU y t i| ≤ 3 * M * vecNorm (x - y) := by
  rcases lt_or_eq_of_le ht.2 with h | h
  · exact liftedU_coord_lipschitz M hM hb t ⟨ht.1, h⟩ x y i
  · subst t
    have hc (z : Vec 3) :
        ContinuousOn (fun s => liftedU z s i) (Set.Icc (-1 : ℝ) 0) := by
      have hf : ContinuousOn (fun s : ℝ => (z, s)) (Set.Icc (-1 : ℝ) 0) :=
        (continuous_const.prodMk continuous_id).continuousOn
      have hm : MapsTo (fun s : ℝ => (z, s)) (Set.Icc (-1 : ℝ) 0)
          (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0) :=
        fun _ hs => ⟨Set.mem_univ _, hs⟩
      exact continuousOn_pi.mp (liftedU_continuous.comp hf hm) i
    have hmem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
    have hs : Set.Icc (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
        with s h₁ h₂
      exact ⟨le_of_lt h₂, le_of_lt h₁⟩
    have htend (z : Vec 3) :
        Tendsto (fun s => liftedU z s i) (𝓝[<] (0 : ℝ)) (𝓝 (liftedU z 0 i)) :=
      (hc z 0 hmem).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hs))
    apply le_of_tendsto ((htend x).sub (htend y)).abs
    filter_upwards [self_mem_nhdsWithin, hs] with s h₁ h₂
    exact liftedU_coord_lipschitz M hM hb s ⟨h₂.1, h₁⟩ x y i

private lemma liftedU_lipschitz :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ x y : Vec 3,
      vecNorm (liftedU x t - liftedU y t) ≤ L * vecNorm (x - y) := by
  obtain ⟨M, hM, hb⟩ := liftedA_bounded
  refine ⟨10 * (3 * M), by positivity, ?_⟩
  intro t ht x y
  let R := 3 * M * vecNorm (x - y)
  let w := liftedU x t - liftedU y t
  have hR : 0 ≤ R := mul_nonneg (by positivity) (vec_nonneg _)
  have hs : vecNormSq w ≤ 10 * R ^ 2 := by
    unfold vecNormSq vecDot
    calc
      _ ≤ ∑ _i : Fin 10, R ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi : |w i| ≤ R :=
          liftedU_coord_lipschitz_closed M hM hb t ht x y i
        simpa [sq_abs, sq] using pow_le_pow_left₀ (abs_nonneg (w i)) hi 2
      _ = 10 * R ^ 2 := by simp
  rw [mul_assoc]
  change Real.sqrt (vecNormSq w) ≤ 10 * R
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg R]⟩

private lemma lifted_work_smooth (F₀ : SmallMat → ℝ)
    (hF : ContDiff ℝ ∞ F₀) (hzero : gradF F₀ 0 = 0) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (workField liftedU (liftedB F₀) μ) wideSlab := by
  intro p hp
  suffices ContDiffAt ℝ ∞ (workField liftedU (liftedB F₀) μ) p from
    this.contDiffWithinAt
  rcases lifted_regular F₀ hzero p hp with ha | hz
  · have hd : ContDiffAt ℝ ∞ (fderiv ℝ (fieldA liftedU)) p :=
      ha.fderiv_right (by simp)
    have hv : ContDiffAt ℝ ∞ (dir (fieldA liftedU) (axis μ)) p :=
      hd.clm_apply contDiffAt_const
    exact ((pairBilin 10 3).contDiff.contDiffAt.comp p
      (liftedB_smooth F₀ hF hzero p hp)).clm_apply hv
  · have he : workField liftedU (liftedB F₀) μ =ᶠ[𝓝 p]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hz] with q hq
      unfold workField
      rw [hq]
      simp [frobInner]
    exact contDiffAt_const.congr_of_eventuallyEq he

private lemma lifted_work_eq (F₀ : SmallMat → ℝ)
    (hzero : gradF F₀ 0 = 0) (μ : Fin 4) (x : Vec 3)
    (k : Fin 3 → ℤ) (hk : ‖x + periodVec k‖ < 4) (t : ℝ) :
    workField liftedU (liftedB F₀) μ (x, t) =
      workField seedU (seedB F₀) μ (x + periodVec k, t) := by
  have hb : liftedB F₀ (x, t) = seedB F₀ (x + periodVec k, t) :=
    periodicLift_eq _ (seedB_outside F₀ hzero) x k hk t
  have he : fieldA liftedU =ᶠ[𝓝 (x, t)]
      (fun q : ST => fieldA seedU (q + (periodVec k, (0 : ℝ)))) := by
    filter_upwards [liftedA_germ (x, t) k hk] with q hq
    change fieldA liftedU q = fieldA seedU (q.1 + periodVec k, q.2 + 0)
    rw [add_zero]
    exact hq
  have hd : fderiv ℝ (fieldA liftedU) (x, t) =
      fderiv ℝ (fieldA seedU) (x + periodVec k, t) := by
    rw [he.fderiv_eq, translated_fderiv]
    have hp : (x, t) + (periodVec k, (0 : ℝ)) = (x + periodVec k, t) := by
      apply Prod.ext
      · rfl
      · exact add_zero t
    rw [hp]
  unfold workField dir
  rw [hb, hd]

private lemma lifted_work_periodic (F₀ : SmallMat → ℝ)
    (hzero : gradF F₀ 0 = 0) (μ : Fin 4) (t : ℝ) :
    IsPeriodic (fun x => workField liftedU (liftedB F₀) μ (x, t)) := by
  intro x l
  let k := chosenShift x
  have he : x + periodVec l + periodVec (k - l) = x + periodVec k := by
    rw [periodVec_sub]
    abel
  have hk : ‖x + periodVec l + periodVec (k - l)‖ < 4 := by
    rw [he]
    exact chosenShift_spec x
  change workField liftedU (liftedB F₀) μ (x + periodVec l, t) =
    workField liftedU (liftedB F₀) μ (x, t)
  rw [lifted_work_eq F₀ hzero μ _ _ hk, he,
    lifted_work_eq F₀ hzero μ x k (chosenShift_spec x)]

private lemma seedU_even (x : Vec 3) (t : ℝ) : seedU (-x) t = seedU x t := by
  unfold seedU
  have hsq : vecNormSq (-x) = vecNormSq x := by
    simp [vecNormSq, vecDot, Fin.sum_univ_three]
  rw [hsq, localU_even]

private lemma seedA_odd (x : Vec 3) (t : ℝ) :
    fieldA seedU (-x, t) = -fieldA seedU (x, t) := by
  funext i j
  change pderiv j (fun y => seedU y t i) (-x) = -(pderiv j (fun y => seedU y t i) x)
  unfold pderiv
  have heq : (fun y : Vec 3 => seedU y t i) = fun y => seedU (-y) t i := by
    funext y; exact (congrFun (seedU_even y t) i).symm
  have hneg : ∀ f : Vec 3 → ℝ, fderiv ℝ (fun y => f (-y)) x = -(fderiv ℝ f (-x)) := by
    intro f
    by_cases hf : DifferentiableAt ℝ f (-x)
    · have hc : HasFDerivAt (fun y : Vec 3 => f (-y))
          ((fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ (Vec 3))) x :=
        hf.hasFDerivAt.comp x (-ContinuousLinearMap.id ℝ (Vec 3)).hasFDerivAt
      rw [hc.fderiv]; ext v; simp
    · have hnf : ¬ DifferentiableAt ℝ (fun y => f (-y)) x := by
        intro h
        have hneg_diff : DifferentiableAt ℝ (fun y : Vec 3 => -y) (-x) := differentiableAt_id.neg
        have hcomp : DifferentiableAt ℝ ((fun y => f (-y)) ∘ (fun y : Vec 3 => -y)) (-x) :=
          DifferentiableAt.comp (-x) (by simpa [neg_neg] using h) hneg_diff
        have hfun : ((fun y => f (-y)) ∘ (fun y : Vec 3 => -y)) = f := by
          funext y; simp
        rw [hfun] at hcomp
        exact hf hcomp
      rw [fderiv_zero_of_not_differentiableAt hnf, fderiv_zero_of_not_differentiableAt hf, neg_zero]
  have h1 := congrArg (fun L : Vec 3 →L[ℝ] ℝ => L (Pi.single j 1)) (hneg (fun y => seedU y t i))
  rw [← heq] at h1
  change (fderiv ℝ (fun y => seedU y t i) x) (Pi.single j 1) =
    -((fderiv ℝ (fun y => seedU y t i) (-x)) (Pi.single j 1)) at h1
  linarith

private lemma seedFlux_odd (x : Vec 3) (t : ℝ) :
    seedFlux (-x, t) = -seedFlux (x, t) := by
  have hsq : vecNormSq (-x) = vecNormSq x := by
    simp [vecNormSq, vecDot, Fin.sum_univ_three]
  have hpv : paramV (-x) t = -paramV x t := by
    funext l; simp [paramV, hsq, neg_div]
  have hW (k : Fin 5) (j : Fin 3) : WMat (-x) k j = -WMat x k j := by
    rw [← neg_one_smul ℝ x, WMat_smul]; ring
  have hR (k : Fin 5) (j : Fin 3) : RMat (-x) k j = -RMat x k j := by
    rw [← neg_one_smul ℝ x, RMat_smul]; ring
  have hG (v : Vec 3) : GField (-v) = -GField v := by
    have hvsq : vecNormSq (-v) = vecNormSq v := by
      simp [vecNormSq, vecDot, Fin.sum_univ_three]
    funext i j
    have hw : ∀ k, WMat (-v) k j = -WMat v k j := fun k => by rw [← neg_one_smul ℝ v, WMat_smul]; ring
    have hr : ∀ k, RMat (-v) k j = -RMat v k j := fun k => by rw [← neg_one_smul ℝ v, RMat_smul]; ring
    by_cases hi : i.1 < 5
    · simp only [GField, hi, ↓reduceDIte, hvsq, hw, hr, Pi.neg_apply]; ring
    · simp only [GField, hi, ↓reduceDIte, hvsq, hw, hr, Pi.neg_apply]; ring
  funext i j
  by_cases hi : i.1 < 5
  · simp only [seedFlux, hi, ↓reduceDIte, hsq, hpv, hG, hW, hR, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]
    ring
  · simp only [seedFlux, hi, ↓reduceDIte, hsq, hpv, hG, hW, hR, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]
    ring

private lemma integral_odd_torusCube3 (g : Vec 3 → ℝ) (hodd : ∀ x, g (-x) = -g x) :
    ∫ x in torusCube 3, g x = 0 := by
  have hmp : MeasurePreserving (fun x : Vec 3 => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun x : Vec 3 => -x) ⁻¹' torusCube 3 = torusCube 3 := by
    ext x
    simp only [Set.mem_preimage, torusCube, Set.mem_pi, Set.mem_univ, Set.mem_Ioo,
      Pi.neg_apply, forall_true_left]
    constructor <;> intro h i
    · have := h i; constructor <;> linarith
    · have := h i; constructor <;> linarith
  have heq := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (Vec 3)).measurableEmbedding g (torusCube 3)
  rw [hpre] at heq
  have hneg : (∫ x in torusCube 3, g (-x)) = -(∫ x in torusCube 3, g x) := by
    simp_rw [hodd, integral_neg]
  linarith

private lemma integral_pderiv_compact_torusCube3 (g : Vec 3 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hsupp : ∀ x : Vec 3, 1 ≤ ‖x‖ → g x = 0) (j : Fin 3) :
    ∫ x in torusCube 3, pderiv j g x = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j
  let S : Set (ℝ × (Fin 2 → ℝ)) := Set.Ioo (-Real.pi) Real.pi ×ˢ torusCube 2
  have hpre : e ⁻¹' S = torusCube 3 := by
    ext x
    simp only [Set.mem_preimage, S, Set.mem_prod, torusCube, Set.mem_pi, Set.mem_univ,
      forall_true_left, e, MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨hj, hrest⟩ i
      by_cases hij : i = j
      · subst hij; exact hj
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        exact hrest k
    · intro hx
      exact ⟨hx j, fun k => hx (j.succAbove k)⟩
  have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => pderiv j g (e.symm p)) S
  rw [hpre] at h1
  have h1' : (∫ x in torusCube 3, pderiv j g x) =
      ∫ p in S, pderiv j g (e.symm p) := by
    simpa only [MeasurableEquiv.symm_apply_apply] using h1
  rw [h1']
  have hcont : Continuous (fun p : ℝ × (Fin 2 → ℝ) => pderiv j g (e.symm p)) := by
    have hp : Continuous (fun x : Vec 3 => pderiv j g x) :=
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    have he_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) => j.insertNth (α := fun _ : Fin 3 => ℝ) p.1 p.2) := by
      rw [continuous_pi_iff]
      intro l
      by_cases hlj : l = j
      · subst hlj; simp only [Fin.insertNth_apply_same]; exact continuous_fst
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
        simp only [Fin.insertNth_apply_succAbove]
        exact (continuous_apply k).comp continuous_snd
    exact hp.comp he_cont
  have hS_sub : S ⊆ Set.Icc (-Real.pi) Real.pi ×ˢ (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-Real.pi) Real.pi) :=
    Set.prod_mono Set.Ioo_subset_Icc_self (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self)
  have hK : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ
      (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-Real.pi) Real.pi)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hint : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => pderiv j g (e.symm p)) S :=
    (hcont.continuousOn.integrableOn_compact hK).mono_set hS_sub
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => pderiv j g (e.symm p))
      ((volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod (volume.restrict (torusCube 2))) := by
    rw [Measure.prod_restrict]; exact hint
  have hvol_eq : volume.restrict S =
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod (volume.restrict (torusCube 2)) := by
    rw [Measure.prod_restrict]; rfl
  rw [hvol_eq, integral_prod_symm _ hint_prod]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r => g (j.insertNth (α := fun _ : Fin 3 => ℝ) r y))
      (pderiv j g (j.insertNth (α := fun _ : Fin 3 => ℝ) s y)) s := by
    intro s
    have hline : HasDerivAt (fun r : ℝ => j.insertNth (α := fun _ : Fin 3 => ℝ) r y) (Pi.single j (1 : ℝ)) s := by
      rw [hasDerivAt_pi]
      intro l
      by_cases hlj : l = j
      · subst hlj; simp only [Fin.insertNth_apply_same, Pi.single_eq_same]; exact hasDerivAt_id s
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
        simp only [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne j k)]
        exact hasDerivAt_const s (y k)
    exact (hg.differentiable (by simp) (j.insertNth (α := fun _ : Fin 3 => ℝ) s y)).hasFDerivAt.comp_hasDerivAt s hline
  have hcont_s : Continuous (fun s : ℝ => pderiv j g (j.insertNth (α := fun _ : Fin 3 => ℝ) s y)) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have hint_eq : (∫ s in Set.Ioo (-Real.pi) Real.pi, pderiv j g (e.symm (s, y))) =
      ∫ s in (-Real.pi)..Real.pi, pderiv j g (j.insertNth (α := fun _ : Fin 3 => ℝ) s y) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    rfl
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont_s.intervalIntegrable _ _)]
  have hpi1 : 1 ≤ ‖j.insertNth (α := fun _ : Fin 3 => ℝ) Real.pi y‖ := by
    have h := norm_le_pi_norm (j.insertNth (α := fun _ : Fin 3 => ℝ) Real.pi y) j
    rw [Fin.insertNth_apply_same, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
    linarith [Real.pi_gt_three]
  have hpi2 : 1 ≤ ‖j.insertNth (α := fun _ : Fin 3 => ℝ) (-Real.pi) y‖ := by
    have h := norm_le_pi_norm (j.insertNth (α := fun _ : Fin 3 => ℝ) (-Real.pi) y) j
    rw [Fin.insertNth_apply_same, Real.norm_eq_abs, abs_neg, abs_of_pos Real.pi_pos] at h
    linarith [Real.pi_gt_three]
  rw [hsupp _ hpi1, hsupp _ hpi2, sub_self]

private lemma fderiv_eq_frobInner_gradF {m n : ℕ} (F : Mat m n → ℝ) (X V : Mat m n) :
    fderiv ℝ F X V = frobInner (gradF F X) V := by
  have hexp : (∑ a : Fin m, ∑ b : Fin n,
      V a b • (Pi.single a (Pi.single b (1 : ℝ)) : Mat m n)) = V := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
    · simp
  conv_lhs => rw [← hexp]
  simp only [map_sum, map_smul, smul_eq_mul, frobInner, gradF, mul_comm]

private lemma seed_spatial_mean (F₀ : SmallMat → ℝ)
    (hF : ContDiff ℝ ∞ F₀)
    (hmatch : ∀ v : Vec 3, vecNorm v ≤ 1 →
      gradF F₀ (PField v) = (1 / 2 : ℝ) • GField v)
    (μ : Fin 4) (hμ : μ.1 < 3) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    ∫ x in torusCube 3, workField seedU (seedB F₀) μ (x, t) = 0 := by
  let j : Fin 3 := ⟨μ.1, hμ⟩
  have hA_smooth : ContDiff ℝ ∞ (fun x : Vec 3 => fieldA seedU (x, t)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hd : 0 < vecNormSq x - t := by linarith [vec_sq_nonneg x, ht.2]
    exact (seedA_smooth (x, t) hd).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hflux_smooth : ContDiff ℝ ∞ (fun x : Vec 3 => seedFlux (x, t)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hd : 0 < vecNormSq x - t := by linarith [vec_sq_nonneg x, ht.2]
    exact (seedFlux_smooth (x, t) hd).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hdirA (x : Vec 3) :
      dir (fieldA seedU) (axis μ) (x, t) = pderiv j (fun y => fieldA seedU (y, t)) x := by
    have hd : 0 < vecNormSq x - t := by linarith [vec_sq_nonneg x, ht.2]
    have hda : DifferentiableAt ℝ (fieldA seedU) (x, t) :=
      (seedA_smooth (x, t) hd).differentiableAt (by simp)
    have hline : HasFDerivAt (fun y : Vec 3 => (y, t))
        ((ContinuousLinearMap.id ℝ (Vec 3)).prod (0 : Vec 3 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
    have hcomp := hda.hasFDerivAt.comp x hline
    have hcomp' : HasFDerivAt (fun y : Vec 3 => fieldA seedU (y, t))
        ((fderiv ℝ (fieldA seedU) (x, t)).comp ((ContinuousLinearMap.id ℝ (Vec 3)).prod 0)) x :=
      hcomp
    unfold dir pderiv axis
    simp only [hμ, ↓reduceDIte]
    rw [hcomp'.fderiv]
    rfl
  let g : Vec 3 → ℝ := fun x => F₀ (fieldA seedU (x, t)) - F₀ 0
  have hg_smooth : ContDiff ℝ ∞ g := (hF.comp hA_smooth).sub contDiff_const
  have hg_pderiv (x : Vec 3) :
      pderiv j g x =
        frobInner (gradF F₀ (fieldA seedU (x, t))) (pderiv j (fun y => fieldA seedU (y, t)) x) := by
    have h1 : HasFDerivAt g
        ((fderiv ℝ F₀ (fieldA seedU (x, t))).comp (fderiv ℝ (fun y => fieldA seedU (y, t)) x) - 0) x :=
      ((hF.differentiable (by simp) (fieldA seedU (x, t))).hasFDerivAt.comp x
        (hA_smooth.differentiable (by simp) x).hasFDerivAt).fun_sub (hasFDerivAt_const (F₀ 0) x)
    unfold pderiv
    rw [h1.fderiv]
    change fderiv ℝ F₀ (fieldA seedU (x, t)) ((fderiv ℝ (fun y => fieldA seedU (y, t)) x) (Pi.single j 1)) - 0 = _
    rw [sub_zero]
    exact fderiv_eq_frobInner_gradF F₀ (fieldA seedU (x, t)) (pderiv j (fun y => fieldA seedU (y, t)) x)
  have hsplit (x : Vec 3) :
      workField seedU (seedB F₀) μ (x, t) =
        frobInner (seedFlux (x, t)) (pderiv j (fun y => fieldA seedU (y, t)) x) - pderiv j g x := by
    unfold workField
    rw [hdirA x, hg_pderiv x]
    have hmatch' := seed_flux_match F₀ hmatch x t ht.2
    have hB : seedB F₀ (x, t) = seedFlux (x, t) - gradF F₀ (fieldA seedU (x, t)) := by
      have := congrArg (fun M => M - gradF F₀ (fieldA seedU (x, t))) hmatch'
      simpa [add_sub_cancel_left] using this
    rw [hB]
    simp [frobInner, sub_mul, Finset.sum_sub_distrib]
  simp_rw [hsplit]
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : torusCube 3 ⊆ Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-Real.pi) Real.pi :=
    Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self
  have hint1 : IntegrableOn (fun x => frobInner (seedFlux (x, t)) (pderiv j (fun y => fieldA seedU (y, t)) x))
      (torusCube 3) := by
    have hc : Continuous (fun x => frobInner (seedFlux (x, t)) (pderiv j (fun y => fieldA seedU (y, t)) x)) := by
      have hp : Continuous (fun x => pderiv j (fun y => fieldA seedU (y, t)) x) :=
        ((hA_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      exact ((pairBilin 10 3).continuous.comp hflux_smooth.continuous).clm_apply hp
    exact (hc.continuousOn.integrableOn_compact hK).mono_set hsub
  have hint2 : IntegrableOn (fun x => pderiv j g x) (torusCube 3) := by
    have hc : Continuous (fun x => pderiv j g x) :=
      ((hg_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    exact (hc.continuousOn.integrableOn_compact hK).mono_set hsub
  rw [integral_sub hint1 hint2]
  have hzero1 : (∫ x in torusCube 3,
      frobInner (seedFlux (x, t)) (pderiv j (fun y => fieldA seedU (y, t)) x)) = 0 := by
    apply integral_odd_torusCube3
    intro x
    have hpA_even : pderiv j (fun y => fieldA seedU (y, t)) (-x) =
        pderiv j (fun y => fieldA seedU (y, t)) x := by
      have hneg : HasFDerivAt (fun y : Vec 3 => fieldA seedU (-y, t))
          (-(fderiv ℝ (fun y => fieldA seedU (y, t)) (-x))) x := by
        have hc : HasFDerivAt (fun y : Vec 3 => fieldA seedU (-y, t))
            ((fderiv ℝ (fun y => fieldA seedU (y, t)) (-x)).comp (-ContinuousLinearMap.id ℝ (Vec 3))) x :=
          (hA_smooth.differentiable (by simp) (-x)).hasFDerivAt.comp x
            (-ContinuousLinearMap.id ℝ (Vec 3)).hasFDerivAt
        convert hc using 1
        ext v; simp
      have hodd : (fun y : Vec 3 => fieldA seedU (-y, t)) = fun y => -fieldA seedU (y, t) :=
        funext fun y => seedA_odd y t
      have hneg2 : HasFDerivAt (fun y : Vec 3 => -fieldA seedU (y, t))
          (-(fderiv ℝ (fun y => fieldA seedU (y, t)) x)) x :=
        (hA_smooth.differentiable (by simp) x).hasFDerivAt.neg
      rw [hodd] at hneg
      have heq := neg_injective (hneg.unique hneg2)
      unfold pderiv
      exact congrArg (fun L : Vec 3 →L[ℝ] SmallMat => L (Pi.single j 1)) heq
    rw [seedFlux_odd x t, hpA_even]
    simp [frobInner, Finset.sum_neg_distrib]
  have hzero2 : (∫ x in torusCube 3, pderiv j g x) = 0 :=
    integral_pderiv_compact_torusCube3 g hg_smooth (fun x hx => by
      simp [g, seedA_outside x hx t]) j
  rw [hzero1, hzero2, sub_self]

private lemma torusCube_norm (x : Vec 3) (hx : x ∈ torusCube 3) :
    ‖x‖ < 4 := by
  have hb : ‖x‖ ≤ Real.pi := by
    apply (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
    intro i
    have hi : x i ∈ Set.Ioo (-Real.pi) Real.pi := hx i (Set.mem_univ _)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hi.1.le, hi.2.le⟩
  exact hb.trans_lt Real.pi_lt_four

private lemma lifted_spatial_mean (F₀ : SmallMat → ℝ)
    (hF : ContDiff ℝ ∞ F₀)
    (hmatch : ∀ v : Vec 3, vecNorm v ≤ 1 →
      gradF F₀ (PField v) = (1 / 2 : ℝ) • GField v)
    (hzero : gradF F₀ 0 = 0)
    (μ : Fin 4) (hμ : μ.1 < 3) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    ∫ x in torusCube 3, workField liftedU (liftedB F₀) μ (x, t) = 0 := by
  rw [← seed_spatial_mean F₀ hF hmatch μ hμ t ht]
  apply setIntegral_congr_fun
  · exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)
  · intro x hx
    have hk : ‖x + periodVec 0‖ < 4 := by
      rw [periodVec_zero, add_zero]
      exact torusCube_norm x hx
    dsimp only
    rw [lifted_work_eq F₀ hzero μ x 0 hk t, periodVec_zero, add_zero]

private lemma exists_localized
    (lam₀ Lam₀ : ℝ) (F₀ : SmallMat → ℝ)
    (hF₀ : IsUniformlyConvexDensity F₀ lam₀ Lam₀)
    (hmatch : ∀ v : Vec 3, vecNorm v ≤ 1 →
      gradF F₀ (PField v) = (1 / 2 : ℝ) • GField v)
    (hzero : gradF F₀ 0 = 0) :
    ∃ (v : Vec 3 → ℝ → Vec 10) (b : ST → SmallMat),
      Localized F₀ v b := by
  have hF := hF₀.2.2.1
  obtain ⟨M, _, hM⟩ := liftedA_bounded
  refine ⟨liftedU, liftedB F₀, ?_⟩
  refine
    { initial := liftedU_initial
      periodic := fun t _ => periodicLift_periodic _ seedU_outside t
      smooth := liftedU_smooth
      continuous := liftedU_continuous
      lipschitz := liftedU_lipschitz
      singular := liftedU_singular
      equation := fun x t ht => lifted_equation F₀ hmatch hzero x t ht.2
      bounded := ⟨M, fun x t ht => hM x t ⟨ht.1.le, ht.2⟩⟩
      aSmooth := ?_
      aPeriodic := fun t _ => liftedA_periodic t
      bSmooth := liftedB_smooth F₀ hF hzero
      bPeriodic := fun t _ => periodicLift_periodic _ (seedB_outside F₀ hzero) t
      regularSupport := lifted_regular F₀ hzero
      workSmooth := lifted_work_smooth F₀ hF hzero
      workPeriodic := fun μ t _ => lifted_work_periodic F₀ hzero μ t
      spatialMean := lifted_spatial_mean F₀ hF hmatch hzero }
  intro x t ht
  apply liftedA_smooth (x, t) (chosenShift x) (chosenShift_spec x)
  change 0 < vecNormSq (x + periodVec (chosenShift x)) - t
  linarith [vec_sq_nonneg (x + periodVec (chosenShift x)), ht.2]

private lemma wideInterval_uniqueDiff : UniqueDiffOn ℝ wideInterval :=
  uniqueDiffOn_Icc (by norm_num : (-5 / 4 : ℝ) < 1 / 16)

private lemma wideSlab_uniqueDiff : UniqueDiffOn ℝ wideSlab :=
  uniqueDiffOn_univ.prod wideInterval_uniqueDiff

private lemma torus_integral_hasDerivWithinAt (f : ST → ℝ)
    (hs : ContDiffOn ℝ ∞ f wideSlab) (t : ℝ) (ht : t ∈ wideInterval) :
    HasDerivWithinAt (fun s => ∫ x in torusCube 3, f (x, s))
      (∫ x in torusCube 3, fderivWithin ℝ f wideSlab (x, t) (0, 1)) wideInterval t := by
  let ft : ST → ℝ := fun p => fderivWithin ℝ f wideSlab p (0, 1)
  have hft_smooth : ContDiffOn ℝ ∞ ft wideSlab :=
    (hs.fderivWithin wideSlab_uniqueDiff (by simp)).clm_apply contDiffOn_const
  let K : Set ST := (Metric.closedBall (0 : Vec 3) 4) ×ˢ wideInterval
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hK_sub : K ⊆ wideSlab := fun _ hp => ⟨Set.mem_univ _, hp.2⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hft_smooth.continuousOn.mono hK_sub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, t) ⟨Metric.mem_closedBall_self (by norm_num), ht⟩)
  have hsub_ball : torusCube 3 ⊆ Metric.closedBall (0 : Vec 3) 4 := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (torusCube_norm x hx).le
  have hderiv_x (x : Vec 3) (s : ℝ) (hs_mem : s ∈ wideInterval) :
      HasDerivWithinAt (fun r => f (x, r)) (ft (x, s)) wideInterval s := by
    have hline : HasDerivWithinAt (fun r : ℝ => (x, r)) ((0 : Vec 3), (1 : ℝ)) wideInterval s :=
      (hasDerivWithinAt_const s wideInterval x).prodMk (hasDerivWithinAt_id s wideInterval)
    have hmaps : Set.MapsTo (fun r : ℝ => (x, r)) wideInterval wideSlab :=
      fun _ hr => ⟨Set.mem_univ _, hr⟩
    have hf_diff : HasFDerivWithinAt f (fderivWithin ℝ f wideSlab (x, s)) wideSlab (x, s) :=
      (hs.differentiableOn (by simp) (x, s) ⟨Set.mem_univ _, hs_mem⟩).hasFDerivWithinAt
    exact hf_diff.comp_hasDerivWithinAt s hline hmaps
  have hint_f (s : ℝ) (hs_mem : s ∈ wideInterval) :
      IntegrableOn (fun x => f (x, s)) (torusCube 3) := by
    have hc : ContinuousOn (fun x : Vec 3 => f (x, s)) (Metric.closedBall (0 : Vec 3) 4) :=
      hs.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ => ⟨Set.mem_univ _, hs_mem⟩)
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub_ball
  have hint_ft : IntegrableOn (fun x => ft (x, t)) (torusCube 3) := by
    have hc : ContinuousOn (fun x : Vec 3 => ft (x, t)) (Metric.closedBall (0 : Vec 3) 4) :=
      hft_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ => ⟨Set.mem_univ _, ht⟩)
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub_ball
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ s ∈ wideInterval \ {t},
      slope (fun r => ∫ x in torusCube 3, f (x, r)) t s =
        ∫ x in torusCube 3, slope (fun r => f (x, r)) t s := by
    intro s hs_mem
    simp only [slope_def_field]
    rw [← integral_sub (hint_f s hs_mem.1) (hint_f t ht), ← integral_div]
  have hmeas_cube : MeasurableSet (torusCube 3) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hfin_cube : IsFiniteMeasure (volume.restrict (torusCube 3)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hsub_ball).trans_lt (isCompact_closedBall (0 : Vec 3) 4).measure_lt_top⟩
  refine Filter.Tendsto.congr' (f₁ := fun s => ∫ x in torusCube 3, slope (fun r => f (x, r)) t s) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs_mem
    exact (hslope_eq s hs_mem).symm
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (integrable_const M) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs_mem
      have hmeas_s : AEStronglyMeasurable (fun x => (f (x, s) - f (x, t)) / (s - t))
          (volume.restrict (torusCube 3)) :=
        (((hint_f s hs_mem.1).sub (hint_f t ht)).div_const (s - t)).aestronglyMeasurable
      simpa only [slope_def_field] using hmeas_s
    · filter_upwards [self_mem_nhdsWithin] with s hs_mem
      refine ae_restrict_of_forall_mem hmeas_cube fun x hx => ?_
      have hdiff_on : DifferentiableOn ℝ (fun r => f (x, r)) wideInterval :=
        fun r hr => (hderiv_x x r hr).differentiableWithinAt
      have hbound : ∀ r ∈ wideInterval, ‖derivWithin (fun u => f (x, u)) wideInterval r‖ ≤ M := by
        intro r hr
        rw [(hderiv_x x r hr).derivWithin (wideInterval_uniqueDiff r hr)]
        exact hM (x, r) ⟨hsub_ball hx, hr⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff_on hbound
        (convex_Icc (-5 / 4 : ℝ) (1 / 16)) ht hs_mem.1
      have hne : s - t ≠ 0 := sub_ne_zero.mpr hs_mem.2
      rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
      exact hmvt
    · refine ae_restrict_of_forall_mem hmeas_cube fun x _ => ?_
      exact (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv_x x t ht))

private lemma torus_integral_contDiffOn_nat (n : ℕ) :
    ∀ (f : ST → ℝ), ContDiffOn ℝ ∞ f wideSlab →
      ContDiffOn ℝ n (fun t => ∫ x in torusCube 3, f (x, t)) wideInterval := by
  induction n with
  | zero =>
    intro f hs
    simp only [Nat.cast_zero, contDiffOn_zero]
    intro t ht
    exact (torus_integral_hasDerivWithinAt f hs t ht).continuousWithinAt
  | succ n ih =>
    intro f hs
    simp only [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin wideInterval_uniqueDiff]
    refine ⟨fun t ht => (torus_integral_hasDerivWithinAt f hs t ht).differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    let ft : ST → ℝ := fun p => fderivWithin ℝ f wideSlab p (0, 1)
    have hft : ContDiffOn ℝ ∞ ft wideSlab :=
      (hs.fderivWithin wideSlab_uniqueDiff (by simp)).clm_apply contDiffOn_const
    exact (ih ft hft).congr fun t ht =>
      (torus_integral_hasDerivWithinAt f hs t ht).derivWithin (wideInterval_uniqueDiff t ht)

private lemma torus_integral_smooth (f : ST → ℝ)
    (hs : ContDiffOn ℝ ∞ f wideSlab) :
    ContDiffOn ℝ ∞ (fun t => ∫ x in torusCube 3, f (x, t)) wideInterval :=
  contDiffOn_infty.mpr fun n => torus_integral_contDiffOn_nat n f hs

private lemma smooth_interval_primitive (m : ℝ → ℝ)
    (hm : ContDiffOn ℝ ∞ m wideInterval) :
    ∃ h : ℝ → ℝ, ContDiffOn ℝ ∞ h wideInterval ∧
      ∀ t ∈ Set.Ioo (-1 : ℝ) 0, deriv h t = m t := by
  let c : ℝ → ℝ := fun t => max (-5 / 4) (min (1 / 16) t)
  have hc : Continuous c := by
    unfold c
    fun_prop
  have hmem (t : ℝ) : c t ∈ wideInterval := by
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have he (t : ℝ) (ht : t ∈ wideInterval) : c t = t := by
    unfold c
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let g : ℝ → ℝ := fun t => m (c t)
  have hg : Continuous g := hm.continuousOn.comp_continuous hc hmem
  let h : ℝ → ℝ := fun t => ∫ s in (-1 : ℝ)..t, g s
  have hd (t : ℝ) : HasDerivAt h (g t) t := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  have hu : UniqueDiffOn ℝ wideInterval :=
    uniqueDiffOn_Icc (by norm_num : (-5 / 4 : ℝ) < 1 / 16)
  refine ⟨h, ?_, ?_⟩
  · rw [contDiffOn_infty_iff_derivWithin hu]
    refine ⟨fun t _ => (hd t).differentiableAt.differentiableWithinAt, ?_⟩
    apply hm.congr
    intro t ht
    rw [(hd t).hasDerivWithinAt.derivWithin (hu t ht)]
    exact congrArg m (he t ht)
  · intro t ht
    have ht' : t ∈ wideInterval := by
      unfold wideInterval
      constructor <;> linarith [ht.1, ht.2]
    rw [(hd t).deriv]
    exact congrArg m (he t ht')

private lemma smooth_torus_means
    (f : Fin 4 → ST → ℝ)
    (hs : ∀ μ, ContDiffOn ℝ ∞ (f μ) wideSlab)
    (hp : ∀ μ, ∀ t ∈ wideInterval, IsPeriodic (fun x => f μ (x, t))) :
    ∃ (m : Fin 4 → ℝ → ℝ) (h : ℝ → ℝ),
      (∀ μ, ContDiffOn ℝ ∞ (m μ) wideInterval) ∧
      ContDiffOn ℝ ∞ h wideInterval ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 0, deriv h t = m 3 t) ∧
      (∀ μ, ∀ t ∈ wideInterval,
        ∫ x in torusCube 3, (m μ t - f μ (x, t)) = 0) ∧
      (∀ μ, ∀ t ∈ wideInterval,
        (∫ x in torusCube 3, f μ (x, t)) = 0 → m μ t = 0) := by
  let D := Metric.closedBall (0 : Vec 3) 4
  have hD : IsCompact D := isCompact_closedBall _ _
  have hsub : torusCube 3 ⊆ D := by
    intro x hx
    rw [show D = Metric.closedBall (0 : Vec 3) 4 from rfl,
      Metric.mem_closedBall, dist_zero_right]
    exact (torusCube_norm x hx).le
  let V : ℝ := (volume (torusCube 3)).toReal
  let m : Fin 4 → ℝ → ℝ :=
    fun μ t => V⁻¹ * ∫ x in torusCube 3, f μ (x, t)
  have hm : ∀ μ, ContDiffOn ℝ ∞ (m μ) wideInterval := by
    intro μ
    exact contDiffOn_const.mul (torus_integral_smooth (f μ) (hs μ))
  obtain ⟨h, hh, hd⟩ := smooth_interval_primitive (m 3) (hm 3)
  refine ⟨m, h, hm, hh, hd, ?_, ?_⟩
  · intro μ t ht
    have hcont : ContinuousOn (fun x => f μ (x, t)) D := by
      have hc : ContinuousOn (fun x : Vec 3 => (x, t)) D :=
        (continuous_id.prodMk continuous_const).continuousOn
      exact (hs μ).continuousOn.comp hc (fun _ _ => ⟨Set.mem_univ _, ht⟩)
    have hi : IntegrableOn (fun x => f μ (x, t)) (torusCube 3) :=
      (hcont.integrableOn_compact hD).mono_set hsub
    have hi' : IntegrableOn (fun _ : Vec 3 => m μ t) (torusCube 3) :=
      (continuousOn_const.integrableOn_compact hD).mono_set hsub
    by_cases hz : volume (torusCube 3) = 0
    · rw [Measure.restrict_eq_zero.mpr hz]
      simp
    · have hfin : volume (torusCube 3) < ⊤ :=
        (measure_mono hsub).trans_lt hD.measure_lt_top
      have hv : V ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hz, hfin.ne⟩
      rw [integral_sub hi' hi, setIntegral_const, smul_eq_mul]
      change V * (V⁻¹ * ∫ x in torusCube 3, f μ (x, t)) -
        (∫ x in torusCube 3, f μ (x, t)) = 0
      rw [mul_inv_cancel_left₀ hv, sub_self]
  · intro μ t _ ht
    change V⁻¹ * (∫ x in torusCube 3, f μ (x, t)) = 0
    rw [ht, mul_zero]

private lemma inner_time_mem {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    t ∈ wideInterval := by
  unfold wideInterval
  constructor <;> linarith [ht.1, ht.2]

private lemma wide_time_nhds {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    wideInterval ∈ 𝓝 t := by
  apply Icc_mem_nhds
  · linarith [ht.1]
  · linarith [ht.2]

private lemma wide_slab_nhds (x : Vec 3) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    wideSlab ∈ 𝓝 (x, t) := by
  exact prod_mem_nhds univ_mem (wide_time_nhds ht)

private lemma inner_good (x : Vec 3) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    (x, t) ∈ goodSet := by
  exact ⟨⟨ht.1.le, ht.2.le⟩, fun h => ht.2.ne h.1⟩

private def timeField (h : ℝ → ℝ) (p : ST) : ℝ := h p.2

private lemma timeField_dir (h : ℝ → ℝ) (p : ST)
    (hh : DifferentiableAt ℝ h p.2) (v : ST) :
    dir (timeField h) v p = fderiv ℝ h p.2 v.2 := by
  let L : ST →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Vec 3) ℝ
  change dir (fun q => h (L q)) v p = _
  rw [dir_comp L h v p L.differentiableAt hh, dir_linear]
  rfl

private lemma modeField_axis (μ : Fin 4) (x : Vec 3) (t : ℝ) :
    dir modeField (axis μ) (x, t) = spacetimeDerivZ μ x t := by
  have hm : DifferentiableAt ℝ modeField (x, t) :=
    (heatGrad_smooth.differentiable (by simp)) (x, t)
  by_cases h : μ.1 < 3
  · let j : Fin 3 := ⟨μ.1, h⟩
    let L : Vec 3 →L[ℝ] ST := ContinuousLinearMap.inl ℝ (Vec 3) ℝ
    have hl : HasFDerivAt (fun y : Vec 3 => (y, t)) L x := by
      have hc : HasFDerivAt (fun _ : Vec 3 => ((0 : Vec 3), t))
          (0 : Vec 3 →L[ℝ] ST) x := hasFDerivAt_const ..
      have he : (fun y : Vec 3 => (y, t)) =
          (fun y : Vec 3 => L y + ((0 : Vec 3), t)) := by
        funext y
        change (y, t) = (y + 0, 0 + t)
        simp
      rw [he]
      have hh := L.hasFDerivAt.add hc
      rw [add_zero] at hh
      exact hh
    have he := hm.hasFDerivAt.comp x hl
    simp only [axis, dif_pos h, spacetimeDerivZ]
    unfold pderiv dir
    exact (congrArg
      (fun A : Vec 3 →L[ℝ] HeatMat => A (Pi.single j 1))
      he.fderiv).symm
  · let L : ℝ →L[ℝ] ST := ContinuousLinearMap.inr ℝ (Vec 3) ℝ
    have hl : HasFDerivAt (fun s : ℝ => (x, s)) L t := by
      have hc : HasFDerivAt (fun _ : ℝ => (x, (0 : ℝ)))
          (0 : ℝ →L[ℝ] ST) t := hasFDerivAt_const ..
      have he : (fun s : ℝ => (x, s)) =
          (fun s : ℝ => (x, (0 : ℝ)) + L s) := by
        funext s
        change (x, s) = (x + 0, 0 + s)
        simp
      rw [he]
      have hh := hc.add L.hasFDerivAt
      rw [zero_add] at hh
      exact hh
    have he := hm.hasFDerivAt.comp t hl
    simp only [axis, dif_neg h, spacetimeDerivZ]
    unfold dir deriv
    exact (congrArg (fun A : ℝ →L[ℝ] HeatMat => A 1) he.fderiv).symm

private lemma axis_ext (L : ST →L[ℝ] ℝ)
    (h : ∀ μ : Fin 4, L (axis μ) = 0) :
    ∀ v, L v = 0 := by
  intro v
  have he : v =
      v.1 0 • axis 0 + v.1 1 • axis 1 +
      v.1 2 • axis 2 + v.2 • axis 3 := by
    apply Prod.ext
    · funext i
      fin_cases i <;>
        norm_num [axis, Pi.single_apply, Prod.smul_fst, Prod.fst_add]
    · norm_num [axis, Prod.smul_snd, Prod.snd_add]
  rw [he]
  simp [h]

private def Compatible (v : Vec 3 → ℝ → Vec 10) (b : ST → SmallMat)
    (h : ℝ → ℝ) (H : ST → HeatMat) : Prop :=
  ∀ x : Vec 3, ∀ t ∈ Set.Ioo (-1 : ℝ) 0, ∀ w : ST,
    dir (timeField h) w (x, t) =
      frobInner (b (x, t)) (dir (fieldA v) w (x, t)) +
      frobInner (H (x, t)) (dir modeField w (x, t))

private lemma exists_compatible_flux
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b) :
    ∃ (h : ℝ → ℝ) (H : ST → HeatMat),
      ContDiffOn ℝ ∞ h wideInterval ∧
      ContDiffOn ℝ ∞ H wideSlab ∧
      (∀ t ∈ wideInterval, IsPeriodic (fun x => H (x, t))) ∧
      (∀ x : Vec 3, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
        rowDiv (fun y => H (y, t)) x = 0) ∧
      Compatible v b h H := by
  obtain ⟨m, h, hm, hh, hder, hmean, hmzero⟩ :=
    smooth_torus_means (workField v b) hv.workSmooth hv.workPeriodic
  let g : Fin 4 → Vec 3 → ℝ → ℝ :=
    fun μ x t => m μ t - workField v b μ (x, t)
  have hgs : ∀ μ, ContDiffOn ℝ ∞ (Function.uncurry (g μ)) wideSlab := by
    intro μ
    have hsnd : ContDiffOn ℝ ∞ (fun p : ST => p.2) wideSlab :=
      contDiff_snd.contDiffOn
    have hmap : MapsTo (fun p : ST => p.2) wideSlab wideInterval :=
      fun _ hp => hp.2
    exact ((hm μ).comp hsnd hmap).sub (hv.workSmooth μ)
  have hgp : ∀ μ, ∀ t ∈ wideInterval, IsPeriodic (fun x => g μ x t) := by
    intro μ t ht x k
    exact congrArg (fun z : ℝ => m μ t - z) (hv.workPeriodic μ t ht x k)
  obtain ⟨H, hHs, hHp, hHd, hHc⟩ :=
    exists_auxiliary_flux_on (-5 / 4) (1 / 16) (by norm_num)
      g hgs hgp hmean
  refine ⟨h, Function.uncurry H, hh, hHs, hHp, ?_, ?_⟩
  · intro x t ht
    exact hHd x t (inner_time_mem ht)
  · intro x t ht
    let p : ST := (x, t)
    let L : ST →L[ℝ] ℝ :=
      fderiv ℝ (timeField h) p -
        (pairCL (b p)).comp (fderiv ℝ (fieldA v) p) -
        (pairCL (H x t)).comp (fderiv ℝ modeField p)
    have hh' : DifferentiableAt ℝ h t :=
      (hh.contDiffAt (wide_time_nhds ht)).differentiableAt (by simp)
    have haxis : ∀ μ : Fin 4, L (axis μ) = 0 := by
      intro μ
      change dir (timeField h) (axis μ) (x, t) -
        workField v b μ (x, t) -
        frobInner (H x t) (dir modeField (axis μ) (x, t)) = 0
      rw [modeField_axis, hHc μ x t (inner_time_mem ht)]
      unfold g
      rw [timeField_dir h (x, t) hh']
      by_cases hμ : μ.1 < 3
      · have hm' := hmzero μ t (inner_time_mem ht) (hv.spatialMean μ hμ t ht)
        simp [axis, hμ, hm']
      · have he : μ = 3 := by
          apply Fin.ext
          change μ.1 = 3
          omega
        subst μ
        have hd : fderiv ℝ h t 1 = m 3 t := hder t ht
        simp [axis, hd]
    intro w
    have hw := axis_ext L haxis w
    change dir (timeField h) w (x, t) -
        frobInner (b (x, t)) (dir (fieldA v) w (x, t)) -
        frobInner (H x t) (dir modeField w (x, t)) = 0 at hw
    change dir (timeField h) w (x, t) =
      frobInner (b (x, t)) (dir (fieldA v) w (x, t)) +
        frobInner (H x t) (dir modeField w (x, t))
    linarith

private def graphPoint (v : Vec 3 → ℝ → Vec 10) (s : ℝ) (p : ST) : BigMat :=
  joinRows (s • fieldA v p) (modeField p)

private def chartFormula (v : Vec 3 → ℝ → Vec 10) (b : ST → SmallMat)
    (h : ℝ → ℝ) (H : ST → HeatMat) (s : ℝ) (r : BigMat → ST)
    (X : BigMat) : ℝ :=
  s * timeField h (r X) +
    frobInner (b (r X)) (upper X - s • fieldA v (r X)) +
    s * frobInner (H (r X)) (lower X - modeField (r X))

private lemma smooth_compact_cutoff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (K : Set E)
    (hK : IsCompact K)
    (hf : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ J : E → ℝ, ContDiff ℝ ∞ J ∧ HasCompactSupport J ∧
      ∀ x ∈ K, J =ᶠ[𝓝 x] f := by
  classical
  have hr : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      Metric.ball (x : E) r ⊆ {y | ContDiffAt ℝ ∞ f y} := by
    intro x
    exact Metric.mem_nhds_iff.mp (hf x x.property)
  choose r hrpos hrsub using hr
  let φ : ∀ x : K, ContDiffBump (x : E) := fun x =>
    { rIn := r x / 4
      rOut := r x / 2
      rIn_pos := by linarith [hrpos x]
      rIn_lt_rOut := by linarith [hrpos x] }
  let U : K → Set E := fun x => Metric.ball (x : E) (r x / 4)
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro y hy
    let x : K := ⟨y, hy⟩
    exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by
      change 0 < r x / 4
      linarith [hrpos x])⟩
  obtain ⟨t, ht⟩ :=
    hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  let η : E → ℝ := fun y => 1 - ∏ x ∈ t, (1 - φ x y)
  have hprod (u : Finset K) :
      ContDiff ℝ ∞ (fun y : E => ∏ x ∈ u, (1 - φ x y)) := by
    induction u using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact contDiff_const
    | @insert a u ha ih =>
      simp only [Finset.prod_insert ha]
      exact (contDiff_const.sub (φ a).contDiff).mul ih
  have hη : ContDiff ℝ ∞ η := contDiff_const.sub (hprod t)
  let S : Set E := ⋃ x ∈ t, Metric.closedBall (x : E) (r x / 2)
  have hcompact : IsCompact S := by
    have aux (u : Finset K) :
        IsCompact (⋃ x ∈ u, Metric.closedBall (x : E) (r x / 2)) := by
      induction u using Finset.induction_on with
      | empty =>
        simp
      | @insert a u ha ih =>
        have he :
            (⋃ x ∈ insert a u, Metric.closedBall (x : E) (r x / 2)) =
              Metric.closedBall (a : E) (r a / 2) ∪
                ⋃ x ∈ u, Metric.closedBall (x : E) (r x / 2) := by
          ext z
          simp only [mem_iUnion, Finset.mem_insert, mem_union]
          constructor
          · rintro ⟨x, hx | hx, hz⟩
            · subst x
              exact Or.inl hz
            · exact Or.inr ⟨x, hx, hz⟩
          · rintro (hz | ⟨x, hx, hz⟩)
            · exact ⟨a, Or.inl rfl, hz⟩
            · exact ⟨x, Or.inr hx, hz⟩
        rw [he]
        exact (isCompact_closedBall _ _).union ih
    exact aux t
  have hzero : ∀ y ∉ S, η y = 0 := by
    intro y hy
    have hone : ∀ x ∈ t, 1 - φ x y = 1 := by
      intro x hx
      have hdist : r x / 2 ≤ dist y (x : E) := by
        by_contra! hd
        exact hy (mem_iUnion.mpr ⟨x, mem_iUnion.mpr
          ⟨hx, Metric.mem_closedBall.mpr hd.le⟩⟩)
      have hz : φ x y = 0 := (φ x).zero_of_le_dist hdist
      rw [hz, sub_zero]
    unfold η
    rw [Finset.prod_eq_one hone, sub_self]
  let J : E → ℝ := fun y => η y * f y
  refine ⟨J, ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨x, hx⟩ := mem_iUnion.mp hy
      obtain ⟨_, hxy⟩ := mem_iUnion.mp hx
      have hdist := Metric.mem_closedBall.mp hxy
      have hfy : ContDiffAt ℝ ∞ f y :=
        hrsub x (Metric.mem_ball.mpr (by linarith [hrpos x]))
      exact hη.contDiffAt.mul hfy
    · have he : J =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hcompact.isClosed.isOpen_compl.mem_nhds hy] with z hz
        change η z * f z = 0
        rw [hzero z hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · have hsub : Function.support J ⊆ S := by
      intro y hy
      by_contra hys
      apply hy
      change η y * f y = 0
      rw [hzero y hys, zero_mul]
    exact hcompact.of_isClosed_subset (isClosed_tsupport J)
      (closure_minimal hsub hcompact.isClosed)
  · intro y hy
    obtain ⟨x, hx⟩ := mem_iUnion.mp (ht hy)
    obtain ⟨hxt, hxy⟩ := mem_iUnion.mp hx
    have hU : U x ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hxy
    filter_upwards [hU] with z hz
    have hone : φ x z = 1 :=
      (φ x).one_of_mem_closedBall
        (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz).le)
    have hp : ∏ a ∈ t, (1 - φ a z) = 0 :=
      Finset.prod_eq_zero hxt (by rw [hone, sub_self])
    change (1 - ∏ a ∈ t, (1 - φ a z)) * f z = f z
    rw [hp, sub_zero, one_mul]

private def along (a b u : ℝ) : ℝ :=
  a * Real.cos u + b * Real.sin u

private def across (a b u : ℝ) : ℝ :=
  b * Real.cos u - a * Real.sin u

private def aligned (a b u : ℝ) : Prop :=
  across a b u = 0 ∧ 0 < along a b u

private def localAngle (a b u : ℝ) : ℝ :=
  u + Real.arctan (across a b u / along a b u)

private lemma localAngle_aligned (a b u : ℝ) (hu : 0 < along a b u) :
    aligned a b (localAngle a b u) := by
  let x := along a b u
  let y := across a b u
  let z := Real.arctan (y / x)
  have hx : 0 < x := hu
  have hc : 0 < Real.cos z := by
    unfold z
    rw [Real.cos_arctan]
    positivity
  have hs : Real.sin z = y / x * Real.cos z := by
    have ht : Real.tan z = y / x := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos] at ht
    exact (div_eq_iff hc.ne').mp ht
  change aligned a b (u + z)
  constructor
  · calc
      across a b (u + z) = y * Real.cos z - x * Real.sin z := by
        unfold y x across along
        rw [Real.cos_add, Real.sin_add]
        ring
      _ = 0 := by
        rw [hs]
        field_simp
        <;> ring
  · have hyy : 0 ≤ y * (y / x) := by
      rw [← mul_div_assoc]
      exact div_nonneg (mul_self_nonneg _) hx.le
    calc
      0 < x * Real.cos z + y * (y / x) * Real.cos z :=
        add_pos_of_pos_of_nonneg (mul_pos hx hc) (mul_nonneg hyy hc.le)
      _ = x * Real.cos z + y * Real.sin z := by rw [hs, mul_assoc y]
      _ = along a b (u + z) := by
        unfold y x along across
        rw [Real.cos_add, Real.sin_add]
        ring

private lemma aligned_period (a b u v : ℝ)
    (hu : aligned a b u) (hv : aligned a b v) :
    ∃ k : ℤ, v = u + 2 * Real.pi * (k : ℝ) := by
  have hsq (w : ℝ) :
      along a b w ^ 2 + across a b w ^ 2 = a ^ 2 + b ^ 2 := by
    unfold along across
    linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq w
  have h₁ := hsq u
  have h₂ := hsq v
  rw [hu.1] at h₁
  rw [hv.1] at h₂
  have he : along a b u = along a b v := by
    have hz : (along a b u - along a b v) *
        (along a b u + along a b v) = 0 := by
      nlinarith only [h₁, h₂]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
      (add_pos hu.2 hv.2).ne')
  have hc : along a b u * Real.cos (v - u) = along a b v := by
    calc
      _ = along a b u * Real.cos (v - u) +
          across a b u * Real.sin (v - u) := by rw [hu.1, zero_mul, add_zero]
      _ = along a b v * (Real.sin u ^ 2 + Real.cos u ^ 2) := by
        unfold along across
        rw [Real.cos_sub, Real.sin_sub]
        ring
      _ = along a b v := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hc' : Real.cos (v - u) = 1 := by
    apply mul_left_cancel₀ hu.2.ne'
    rw [hc, mul_one, he]
  rw [Real.cos_eq_one_iff] at hc'
  obtain ⟨k, hk⟩ := hc'
  exact ⟨k, by linarith⟩

private def chosenAngle (a b : ℝ) : ℝ := by
  classical
  exact if h : ∃ u, aligned a b u then Classical.choose h else 0

private lemma chosenAngle_period (a b u : ℝ) (hu : 0 < along a b u) :
    ∃ k : ℤ, chosenAngle a b = localAngle a b u + 2 * Real.pi * (k : ℝ) := by
  classical
  have hl := localAngle_aligned a b u hu
  have hex : ∃ v, aligned a b v := ⟨_, hl⟩
  unfold chosenAngle
  rw [dif_pos hex]
  exact aligned_period a b _ _ hl (Classical.choose_spec hex)

private def cosSample (i : Fin 3) (X : BigMat) : ℝ :=
  lower X ⟨2 * i.1 + 1, by omega⟩ i

private def sinSample (i : Fin 3) (X : BigMat) : ℝ :=
  -lower X ⟨2 * i.1, by omega⟩ i

private def recoveredTime (X : BigMat) : ℝ :=
  -Real.log (cosSample 0 X ^ 2 + sinSample 0 X ^ 2) / 2

private def readChart (x : Vec 3) (X : BigMat) : ST :=
  (fun i => localAngle (cosSample i X) (sinSample i X) (x i),
    recoveredTime X)

private def chosenChart (X : BigMat) : ST :=
  (fun i => chosenAngle (cosSample i X) (sinSample i X), recoveredTime X)

private def chartDomain (x : Vec 3) (X : BigMat) : Prop :=
  (∀ i : Fin 3, 0 < along (cosSample i X) (sinSample i X) (x i)) ∧
    recoveredTime X ∈ Set.Ioo (-5 / 4 : ℝ) (1 / 16)

private lemma samples_join (P : SmallMat) (x : Vec 3) (t : ℝ) (i : Fin 3) :
    cosSample i (joinRows P (modeField (x, t))) =
        Real.exp (-t) * Real.cos (x i) ∧
    sinSample i (joinRows P (modeField (x, t))) =
        Real.exp (-t) * Real.sin (x i) := by
  simp only [cosSample, sinSample, lower_join]
  fin_cases i <;>
    norm_num [modeField, heatGradZ, heatWaves, vecNormSq, vecDot,
      Fin.sum_univ_succ] <;> ring

private lemma recoveredTime_join (P : SmallMat) (x : Vec 3) (t : ℝ) :
    recoveredTime (joinRows P (modeField (x, t))) = t := by
  unfold recoveredTime
  rw [(samples_join P x t 0).1, (samples_join P x t 0).2]
  have he :
      (Real.exp (-t) * Real.cos (x 0)) ^ 2 +
        (Real.exp (-t) * Real.sin (x 0)) ^ 2 = Real.exp (-t + -t) := by
    rw [Real.exp_add]
    linear_combination (Real.exp (-t)) ^ 2 * Real.sin_sq_add_cos_sq (x 0)
  rw [he, Real.log_exp]
  ring

private lemma along_join (P : SmallMat) (x : Vec 3) (t : ℝ) (i : Fin 3) :
    along (cosSample i (joinRows P (modeField (x, t))))
      (sinSample i (joinRows P (modeField (x, t)))) (x i) =
      Real.exp (-t) := by
  unfold along
  rw [(samples_join P x t i).1, (samples_join P x t i).2]
  linear_combination Real.exp (-t) * Real.sin_sq_add_cos_sq (x i)

private lemma chartDomain_join (P : SmallMat) (x : Vec 3) (t : ℝ)
    (ht : t ∈ Set.Icc (-1 : ℝ) 0) :
    chartDomain x (joinRows P (modeField (x, t))) := by
  constructor
  · intro i
    rw [along_join]
    exact Real.exp_pos _
  · rw [recoveredTime_join]
    constructor <;> linarith [ht.1, ht.2]

private lemma readChart_join (P : SmallMat) (x : Vec 3) (t : ℝ) :
    readChart x (joinRows P (modeField (x, t))) = (x, t) := by
  apply Prod.ext
  · funext i
    change localAngle _ _ (x i) = x i
    unfold localAngle
    rw [along_join]
    have hz :
        across (cosSample i (joinRows P (modeField (x, t))))
          (sinSample i (joinRows P (modeField (x, t)))) (x i) = 0 := by
      unfold across
      rw [(samples_join P x t i).1, (samples_join P x t i).2]
      ring
    rw [hz, zero_div, Real.arctan_zero, add_zero]
  · exact recoveredTime_join P x t

private lemma recoveredTime_smooth (x : Vec 3) (X : BigMat)
    (hd : chartDomain x X) : ContDiffAt ℝ ∞ recoveredTime X := by
  have hn : cosSample 0 X ^ 2 + sinSample 0 X ^ 2 ≠ 0 := by
    intro he
    have ha : cosSample 0 X = 0 := by
      nlinarith [sq_nonneg (sinSample 0 X)]
    have hb : sinSample 0 X = 0 := by
      nlinarith [sq_nonneg (cosSample 0 X)]
    have hh := hd.1 0
    simp [along, ha, hb] at hh
  have hs : ContDiff ℝ ∞
      (fun Y => cosSample 0 Y ^ 2 + sinSample 0 Y ^ 2) := by
    unfold cosSample sinSample
    fun_prop
  exact (hs.contDiffAt.log hn).neg.div_const 2

private lemma readChart_smooth (x : Vec 3) (X : BigMat)
    (hd : chartDomain x X) : ContDiffAt ℝ ∞ (readChart x) X := by
  unfold readChart
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    have ha : ContDiff ℝ ∞
        (fun Y => along (cosSample i Y) (sinSample i Y) (x i)) := by
      unfold along cosSample sinSample
      fun_prop
    have hb : ContDiff ℝ ∞
        (fun Y => across (cosSample i Y) (sinSample i Y) (x i)) := by
      unfold across cosSample sinSample
      fun_prop
    have hq := hb.contDiffAt.div ha.contDiffAt (hd.1 i).ne'
    exact contDiffAt_const.add hq.arctan
  · exact recoveredTime_smooth x X hd

private lemma chartDomain_near (x : Vec 3) (X : BigMat)
    (hd : chartDomain x X) : ∀ᶠ Y in 𝓝 X, chartDomain x Y := by
  have ha : ∀ᶠ Y in 𝓝 X, ∀ i : Fin 3,
      0 < along (cosSample i Y) (sinSample i Y) (x i) := by
    rw [Filter.eventually_all]
    intro i
    have hcont : Continuous
        (fun Y => along (cosSample i Y) (sinSample i Y) (x i)) := by
      unfold along cosSample sinSample
      fun_prop
    exact hcont.continuousAt.eventually (Ioi_mem_nhds (hd.1 i))
  have ht : ∀ᶠ Y in 𝓝 X,
      recoveredTime Y ∈ Set.Ioo (-5 / 4 : ℝ) (1 / 16) :=
    (recoveredTime_smooth x X hd).continuousAt.eventually
      (Ioo_mem_nhds hd.2.1 hd.2.2)
  exact ha.and ht

private lemma chart_periodic_value {E : Type*} (f : ST → E)
    (hp : ∀ t ∈ wideInterval, IsPeriodic (fun y => f (y, t)))
    (x : Vec 3) (X : BigMat) (hd : chartDomain x X) :
    f (chosenChart X) = f (readChart x X) := by
  have hshift : ∀ i : Fin 3, ∃ k : ℤ,
      chosenAngle (cosSample i X) (sinSample i X) =
        localAngle (cosSample i X) (sinSample i X) (x i) +
          2 * Real.pi * (k : ℝ) := by
    intro i
    exact chosenAngle_period _ _ _ (hd.1 i)
  choose k hk using hshift
  have he : chosenChart X =
      ((fun i => (readChart x X).1 i + 2 * Real.pi * (k i : ℝ)),
        recoveredTime X) := by
    apply Prod.ext
    · exact funext hk
    · rfl
  rw [he]
  exact hp (recoveredTime X) ⟨hd.2.1.le, hd.2.2.le⟩ (readChart x X).1 k

private def chartCandidate (v : Vec 3 → ℝ → Vec 10) (b : ST → SmallMat)
    (h : ℝ → ℝ) (H : ST → HeatMat) (p : ℝ × BigMat) : ℝ :=
  chartFormula v b h H p.1 chosenChart p.2

private lemma chartCandidate_eq
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b) (h : ℝ → ℝ) (H : ST → HeatMat)
    (hHp : ∀ t ∈ wideInterval, IsPeriodic (fun x => H (x, t)))
    (x : Vec 3) (s : ℝ) (X : BigMat) (hd : chartDomain x X) :
    chartCandidate v b h H (s, X) =
      chartFormula v b h H s (readChart x) X := by
  have hz : ∀ t ∈ wideInterval, IsPeriodic (fun y => modeField (y, t)) :=
    fun t _ => heatGrad_periodic t
  unfold chartCandidate chartFormula
  rw [chart_periodic_value b hv.bPeriodic x X hd,
    chart_periodic_value (fieldA v) hv.aPeriodic x X hd,
    chart_periodic_value H hHp x X hd,
    chart_periodic_value modeField hz x X hd]
  rfl

private lemma chartCandidate_smooth_at
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b) (h : ℝ → ℝ) (H : ST → HeatMat)
    (hh : ContDiffOn ℝ ∞ h wideInterval)
    (hHs : ContDiffOn ℝ ∞ H wideSlab)
    (hHp : ∀ t ∈ wideInterval, IsPeriodic (fun x => H (x, t)))
    (x : Vec 3) (p : ℝ × BigMat) (hd : chartDomain x p.2) :
    ContDiffAt ℝ ∞ (chartCandidate v b h H) p := by
  let q : ℝ × BigMat → ST := fun z => readChart x z.2
  have hq : ContDiffAt ℝ ∞ q p :=
    (readChart_smooth x p.2 hd).comp p contDiffAt_snd
  have ht : wideInterval ∈ 𝓝 (q p).2 :=
    Icc_mem_nhds hd.2.1 hd.2.2
  have hn : wideSlab ∈ 𝓝 (q p) :=
    prod_mem_nhds univ_mem ht
  have hm : q p ∈ wideSlab := mem_of_mem_nhds hn
  have hfirst : ContDiffAt ℝ ∞ (fun z : ℝ × BigMat => z.1) p :=
    contDiffAt_fst
  have hu : ContDiffAt ℝ ∞ (fun z : ℝ × BigMat => upper z.2) p :=
    upper.contDiff.contDiffAt.comp p contDiffAt_snd
  have hl : ContDiffAt ℝ ∞ (fun z : ℝ × BigMat => lower z.2) p :=
    lower.contDiff.contDiffAt.comp p contDiffAt_snd
  have htime : ContDiffAt ℝ ∞ (fun z => timeField h (q z)) p :=
    (hh.contDiffAt ht).comp p hq.snd
  have hb : ContDiffAt ℝ ∞ (fun z => b (q z)) p :=
    (hv.bSmooth _ hm).comp p hq
  have hH : ContDiffAt ℝ ∞ (fun z => H (q z)) p :=
    (hHs.contDiffAt hn).comp p hq
  have hz : ContDiffAt ℝ ∞ (fun z => modeField (q z)) p :=
    heatGrad_smooth.contDiffAt.comp p hq
  have hsmall : ContDiffAt ℝ ∞
      (fun z => frobInner (b (q z)) (upper z.2 - z.1 • fieldA v (q z))) p := by
    rcases hv.regularSupport _ hm with ha | ha
    · have ha' : ContDiffAt ℝ ∞ (fun z => fieldA v (q z)) p :=
        ha.comp p hq
      exact ((pairBilin 10 3).contDiff.contDiffAt.comp p hb).clm_apply
        (hu.sub (hfirst.smul ha'))
    · have he :
          (fun z => frobInner (b (q z)) (upper z.2 - z.1 • fieldA v (q z)))
            =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
        filter_upwards [hq.continuousAt.eventually ha] with z hz'
        rw [hz']
        simp [frobInner]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hlarge : ContDiffAt ℝ ∞
      (fun z => frobInner (H (q z)) (lower z.2 - modeField (q z))) p :=
    ((pairBilin 12 3).contDiff.contDiffAt.comp p hH).clm_apply (hl.sub hz)
  have hs : ContDiffAt ℝ ∞
      (fun z : ℝ × BigMat => chartFormula v b h H z.1 (readChart x) z.2) p :=
    ((hfirst.mul htime).add hsmall).add (hfirst.mul hlarge)
  have he : chartCandidate v b h H =ᶠ[𝓝 p]
      (fun z => chartFormula v b h H z.1 (readChart x) z.2) := by
    have hsnd : ContinuousAt (fun z : ℝ × BigMat => z.2) p :=
      continuousAt_snd
    filter_upwards [hsnd.eventually (chartDomain_near x p.2 hd)] with z hz'
    exact chartCandidate_eq hv h H hHp x z.1 z.2 hz'
  exact hs.congr_of_eventuallyEq he

private def closedCube : Set (Vec 3) :=
  Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)

private lemma wrap_modeField (x : Vec 3) (t : ℝ) :
    ∃ y ∈ closedCube, modeField (y, t) = modeField (x, t) := by
  let k : Fin 3 → ℤ := fun i => -⌊(x i + Real.pi) / (2 * Real.pi)⌋
  let y : Vec 3 := fun i => x i + 2 * Real.pi * (k i : ℝ)
  have hp : 0 < 2 * Real.pi := by positivity
  have hy (i : Fin 3) : -Real.pi ≤ y i ∧ y i ≤ Real.pi := by
    have h₁ := (le_div_iff₀ hp).mp
      (Int.floor_le ((x i + Real.pi) / (2 * Real.pi)))
    have h₂ := (div_lt_iff₀ hp).mp
      (Int.lt_floor_add_one ((x i + Real.pi) / (2 * Real.pi)))
    unfold y k
    rw [Int.cast_neg]
    constructor <;> linarith
  exact ⟨y, ⟨fun i => (hy i).1, fun i => (hy i).2⟩, heatGrad_periodic t x k⟩

private lemma exists_compact_chart_extension
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b)
    (h : ℝ → ℝ) (H : ST → HeatMat)
    (hh : ContDiffOn ℝ ∞ h wideInterval)
    (hHs : ContDiffOn ℝ ∞ H wideSlab)
    (hHp : ∀ t ∈ wideInterval, IsPeriodic (fun x => H (x, t))) :
    ∃ (δ : ℝ) (J : ℝ × BigMat → ℝ),
      0 < δ ∧ ContDiff ℝ ∞ J ∧ HasCompactSupport J ∧
      ∀ s ∈ Set.Icc (0 : ℝ) δ, ∀ x : Vec 3, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
        ∃ r : BigMat → ST,
          ContDiffAt ℝ ∞ r (graphPoint v s (x, t)) ∧
          r (graphPoint v s (x, t)) = (x, t) ∧
          (fun X => J (s, X)) =ᶠ[𝓝 (graphPoint v s (x, t))]
            chartFormula v b h H s r := by
  obtain ⟨M, hM⟩ := hv.bounded
  let D : Set (ℝ × SmallMat × ST) :=
    Set.Icc (0 : ℝ) 1 ×ˢ
      (Metric.closedBall (0 : SmallMat) M ×ˢ
        (closedCube ×ˢ Set.Icc (-1 : ℝ) 0))
  let G : ℝ × SmallMat × ST → ℝ × BigMat :=
    fun z => (z.1, joinRows z.2.1 (modeField z.2.2))
  have hD : IsCompact D :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod
      (isCompact_Icc.prod isCompact_Icc))
  have hG : Continuous G := by
    apply Continuous.prodMk continuous_fst
    apply continuous_pi_iff.mpr
    apply all_rows
    · intro i
      simp only [joinRows_first]
      fun_prop
    · intro i
      simp only [joinRows_last]
      have hz : Continuous modeField := heatGrad_smooth.continuous
      exact (continuous_pi_iff.mp hz i).comp
        (continuous_snd.comp continuous_snd)
  let K := G '' D
  have hK : IsCompact K := hD.image hG
  have hnear : ∀ p ∈ K, ∀ᶠ z in 𝓝 p,
      ContDiffAt ℝ ∞ (chartCandidate v b h H) z := by
    rintro _ ⟨⟨s, P, x, t⟩, hz, rfl⟩
    have ht : t ∈ Set.Icc (-1 : ℝ) 0 := hz.2.2.2
    have hd := chartDomain_join P x t ht
    have hsnd : ContinuousAt (fun z : ℝ × BigMat => z.2)
        (G (s, P, x, t)) := continuousAt_snd
    filter_upwards [hsnd.eventually (chartDomain_near x _ hd)] with z hz'
    exact chartCandidate_smooth_at hv h H hh hHs hHp x z hz'
  obtain ⟨J, hJ, hJc, heq⟩ :=
    smooth_compact_cutoff (chartCandidate v b h H) K hK hnear
  refine ⟨1, J, zero_lt_one, hJ, hJc, ?_⟩
  intro s hs x t ht
  let P := s • fieldA v (x, t)
  let X := graphPoint v s (x, t)
  have hp : P ∈ Metric.closedBall (0 : SmallMat) M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold P
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc
      _ ≤ 1 * ‖fieldA v (x, t)‖ :=
        mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ ≤ M := by simpa using hM x t ht
  have ht' : t ∈ Set.Icc (-1 : ℝ) 0 := ⟨ht.1.le, ht.2.le⟩
  have hk : (s, X) ∈ K := by
    obtain ⟨y, hy, hmode⟩ := wrap_modeField x t
    refine ⟨(s, P, y, t), ⟨hs, hp, hy, ht'⟩, ?_⟩
    change (s, joinRows P (modeField (y, t))) =
      (s, joinRows P (modeField (x, t)))
    rw [hmode]
  have hd : chartDomain x X := chartDomain_join P x t ht'
  refine ⟨readChart x, readChart_smooth x X hd, readChart_join P x t, ?_⟩
  have hslice : ContinuousAt (fun Y : BigMat => (s, Y)) X :=
    continuousAt_const.prodMk continuousAt_id
  have he : ∀ᶠ Y in 𝓝 X, J (s, Y) = chartCandidate v b h H (s, Y) :=
    hslice.eventually (heq (s, X) hk)
  filter_upwards [he, chartDomain_near x X hd] with Y hY hdY
  exact hY.trans (chartCandidate_eq hv h H hHp x s Y hdY)

private lemma dir_slice (J : ℝ × BigMat → ℝ) (hJ : ContDiff ℝ ∞ J)
    (s : ℝ) (X D : BigMat) :
    dir (fun Y => J (s, Y)) D X = dir J (0, D) (s, X) := by
  let L : BigMat →L[ℝ] ℝ × BigMat :=
    ContinuousLinearMap.inr ℝ ℝ BigMat
  have hc : HasFDerivAt (fun _ : BigMat => (s, (0 : BigMat)))
      (0 : BigMat →L[ℝ] ℝ × BigMat) X := hasFDerivAt_const ..
  have hl : HasFDerivAt (fun Y : BigMat => (s, Y)) L X := by
    have he : (fun Y : BigMat => (s, Y)) =
        (fun Y : BigMat => (s, (0 : BigMat)) + L Y) := by
      funext Y
      change (s, Y) = (s + 0, 0 + Y)
      simp
    rw [he]
    have hh := hc.add L.hasFDerivAt
    rw [zero_add] at hh
    exact hh
  have h := ((hJ.differentiable (by simp)) (s, X)).hasFDerivAt.comp X hl
  exact congrArg (fun A : BigMat →L[ℝ] ℝ => A D) h.fderiv

private lemma chart_derivative
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b)
    (h : ℝ → ℝ) (H : ST → HeatMat)
    (hh : ContDiffOn ℝ ∞ h wideInterval)
    (hHs : ContDiffOn ℝ ∞ H wideSlab)
    (hc : Compatible v b h H)
    (s : ℝ) (x : Vec 3) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 0)
    (r : BigMat → ST)
    (hrs : ContDiffAt ℝ ∞ r (graphPoint v s (x, t)))
    (hr : r (graphPoint v s (x, t)) = (x, t))
    (D : BigMat) :
    dir (chartFormula v b h H s r) D (graphPoint v s (x, t)) =
      frobInner (b (x, t)) (upper D) + s * frobInner (H (x, t)) (lower D) := by
  let X := graphPoint v s (x, t)
  have hr' : r X = (x, t) := hr
  have hdr : DifferentiableAt ℝ r X := hrs.differentiableAt (by simp)
  have hda : DifferentiableAt ℝ (fieldA v) (r X) := by
    rw [hr']
    exact (hv.aSmooth x t ht).differentiableAt (by simp)
  have hdb : DifferentiableAt ℝ b (r X) := by
    rw [hr']
    exact (hv.bSmooth (x, t) ⟨Set.mem_univ _, inner_time_mem ht⟩).differentiableAt
      (by simp)
  have hdh : DifferentiableAt ℝ (timeField h) (r X) := by
    rw [hr']
    have hh' : DifferentiableAt ℝ h t :=
      (hh.contDiffAt (wide_time_nhds ht)).differentiableAt (by simp)
    exact hh'.comp (x, t) differentiableAt_snd
  have hdH : DifferentiableAt ℝ H (r X) := by
    rw [hr']
    exact (hHs.contDiffAt (wide_slab_nhds x ht)).differentiableAt (by simp)
  have hdz : DifferentiableAt ℝ modeField (r X) :=
    (heatGrad_smooth.differentiable (by simp)) _
  have ha : DifferentiableAt ℝ (fun Y => fieldA v (r Y)) X :=
    hda.comp X hdr
  have hb : DifferentiableAt ℝ (fun Y => b (r Y)) X :=
    hdb.comp X hdr
  have hf : DifferentiableAt ℝ (fun Y => timeField h (r Y)) X :=
    hdh.comp X hdr
  have hH : DifferentiableAt ℝ (fun Y => H (r Y)) X :=
    hdH.comp X hdr
  have hz : DifferentiableAt ℝ (fun Y => modeField (r Y)) X :=
    hdz.comp X hdr
  let P : BigMat → SmallMat := fun Y => upper Y - s • fieldA v (r Y)
  let W : BigMat → HeatMat := fun Y => lower Y - modeField (r Y)
  have hP : DifferentiableAt ℝ P X :=
    upper.differentiableAt.sub (ha.const_smul s)
  have hW : DifferentiableAt ℝ W X := lower.differentiableAt.sub hz
  have hP0 : P X = 0 := by
    unfold P
    rw [hr']
    simp [X, graphPoint]
  have hW0 : W X = 0 := by
    unfold W
    rw [hr']
    simp [X, graphPoint]
  have hP' : dir P D X =
      upper D - s • dir (fieldA v) (dir r D X) (r X) := by
    unfold P
    rw [dir_sub upper (fun Y => s • fieldA v (r Y)) D X
        upper.differentiableAt (ha.const_smul s),
      dir_linear, dir_smul s _ _ _ ha, dir_comp r (fieldA v) D X hdr hda]
  have hW' : dir W D X =
      lower D - dir modeField (dir r D X) (r X) := by
    unfold W
    rw [dir_sub _ _ _ _ lower.differentiableAt hz,
      dir_linear, dir_comp r modeField D X hdr hdz]
  have hbp : DifferentiableAt ℝ
      (fun Y => frobInner (b (r Y)) (P Y)) X :=
    ((pairBilin 10 3).differentiableAt.comp X hb).clm_apply hP
  have hHw : DifferentiableAt ℝ
      (fun Y => frobInner (H (r Y)) (W Y)) X :=
    ((pairBilin 12 3).differentiableAt.comp X hH).clm_apply hW
  change dir (fun Y => s * timeField h (r Y) +
    frobInner (b (r Y)) (P Y) +
    s * frobInner (H (r Y)) (W Y)) D X = _
  rw [dir_add
      (fun Y => s * timeField h (r Y) + frobInner (b (r Y)) (P Y))
      (fun Y => s * frobInner (H (r Y)) (W Y)) D X
      ((hf.const_mul s).add hbp) (hHw.const_mul s),
    dir_add (fun Y => s * timeField h (r Y))
      (fun Y => frobInner (b (r Y)) (P Y)) D X (hf.const_mul s) hbp,
    dir_mul_const_left s _ _ _ hf,
    dir_mul_const_left s _ _ _ hHw,
    dir_pair _ _ _ _ hb hP,
    dir_pair _ _ _ _ hH hW,
    dir_comp r (timeField h) D X hdr hdh,
    hP0, hW0, frob_zero_right, frob_zero_right, hP', hW', hr']
  have hcompat := hc x t ht (dir r D X)
  rw [hcompat]
  change s * (pairCL (b (x, t)) _ + pairCL (H (x, t)) _) +
    (0 + pairCL (b (x, t)) (upper D - s • _)) +
    s * (0 + pairCL (H (x, t)) (lower D - _)) =
      pairCL (b (x, t)) (upper D) + s * pairCL (H (x, t)) (lower D)
  rw [map_sub, map_smul, map_sub, smul_eq_mul]
  ring

private def JetCondition (v : Vec 3 → ℝ → Vec 10) (b : ST → SmallMat)
    (H : ST → HeatMat) (δ : ℝ) (J : ℝ × BigMat → ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) δ, ∀ x : Vec 3, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
    ∀ D : BigMat,
      dir J (0, D) (s, graphPoint v s (x, t)) =
        frobInner (b (x, t)) (upper D) + s * frobInner (H (x, t)) (lower D)

private lemma exists_compact_jet
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b)
    (h : ℝ → ℝ) (H : ST → HeatMat)
    (hh : ContDiffOn ℝ ∞ h wideInterval)
    (hHs : ContDiffOn ℝ ∞ H wideSlab)
    (hHp : ∀ t ∈ wideInterval, IsPeriodic (fun x => H (x, t)))
    (hc : Compatible v b h H) :
    ∃ (δ : ℝ) (J : ℝ × BigMat → ℝ),
      0 < δ ∧ ContDiff ℝ ∞ J ∧ HasCompactSupport J ∧
      JetCondition v b H δ J := by
  obtain ⟨δ, J, hδ, hJ, hJc, hlocal⟩ :=
    exists_compact_chart_extension hv h H hh hHs hHp
  refine ⟨δ, J, hδ, hJ, hJc, ?_⟩
  intro s hs x t ht D
  obtain ⟨r, hrs, hr, he⟩ := hlocal s hs x t ht
  rw [← dir_slice J hJ]
  have hd : dir (fun Y => J (s, Y)) D (graphPoint v s (x, t)) =
      dir (chartFormula v b h H s r) D (graphPoint v s (x, t)) := by
    unfold dir
    rw [he.fderiv_eq]
  exact hd.trans (chart_derivative hv h H hh hHs hc s x t ht r hrs hr D)

private def quadratic (W : HeatMat) : ℝ :=
  (1 / 2 : ℝ) * frobNormSq W

private lemma quadratic_smooth :
    ContDiff ℝ ∞ quadratic := by
  change ContDiff ℝ ∞ (fun W : HeatMat =>
    (1 / 2 : ℝ) * pairBilin 12 3 W W)
  exact contDiff_const.mul ((pairBilin 12 3).contDiff.clm_apply contDiff_id)

private lemma quadratic_dir (W V : HeatMat) :
    dir quadratic V W = frobInner W V := by
  have hi : DifferentiableAt ℝ (fun Y : HeatMat => Y) W :=
    differentiableAt_id
  have hp : DifferentiableAt ℝ (fun Y : HeatMat => frobInner Y Y) W :=
    ((pairBilin 12 3).differentiableAt).clm_apply hi
  change dir (fun Y : HeatMat => (1 / 2 : ℝ) * frobInner Y Y) V W = _
  rw [dir_mul_const_left _ _ _ _ hp, dir_pair _ _ _ _ hi hi]
  have hid : dir (fun Y : HeatMat => Y) V W = V := by
    exact dir_linear (ContinuousLinearMap.id ℝ HeatMat) V W
  rw [hid, frob_comm V W]
  ring

private def scaledPoint (s : ℝ) (X : BigMat) : ℝ × BigMat :=
  (s, s • X)

private lemma scaledPoint_smooth (s : ℝ) :
    ContDiff ℝ ∞ (scaledPoint s) := by
  unfold scaledPoint
  fun_prop

private lemma scaledPoint_dir (s : ℝ) (D X : BigMat) :
    dir (scaledPoint s) D X = s • ((0 : ℝ), D) := by
  let L : BigMat →L[ℝ] ℝ × BigMat :=
    s • ContinuousLinearMap.inr ℝ ℝ BigMat
  have hc : HasFDerivAt (fun _ : BigMat => (s, (0 : BigMat)))
      (0 : BigMat →L[ℝ] ℝ × BigMat) X := hasFDerivAt_const ..
  have he : scaledPoint s = (fun Y : BigMat => (s, (0 : BigMat)) + L Y) := by
    funext Y
    change (s, s • Y) = (s + s * 0, 0 + s • Y)
    simp
  have hd : HasFDerivAt (scaledPoint s) L X := by
    rw [he]
    have hh := hc.add L.hasFDerivAt
    rw [zero_add] at hh
    exact hh
  unfold dir
  rw [hd.fderiv]
  rfl

private def density (F₀ : SmallMat → ℝ) (J : ℝ × BigMat → ℝ)
    (K : ℝ) (X : BigMat) : ℝ :=
  F₀ (upper X) + quadratic (lower X) + K * J (scaledPoint K⁻¹ X)

private lemma density_smooth (F₀ : SmallMat → ℝ) (J : ℝ × BigMat → ℝ)
    (K : ℝ) (hF : ContDiff ℝ ∞ F₀) (hJ : ContDiff ℝ ∞ J) :
    ContDiff ℝ ∞ (density F₀ J K) := by
  exact ((hF.comp upper.contDiff).add
    (quadratic_smooth.comp lower.contDiff)).add
      (contDiff_const.mul (hJ.comp (scaledPoint_smooth K⁻¹)))

private lemma density_first (F₀ : SmallMat → ℝ) (J : ℝ × BigMat → ℝ)
    (K : ℝ) (hK : K ≠ 0) (hF : ContDiff ℝ ∞ F₀) (hJ : ContDiff ℝ ∞ J)
    (D X : BigMat) :
    dir (density F₀ J K) D X =
      dir F₀ (upper D) (upper X) + frobInner (lower X) (lower D) +
      dir J (0, D) (scaledPoint K⁻¹ X) := by
  have hf := (hF.differentiable (by simp)) (upper X)
  have hq := (quadratic_smooth.differentiable (by simp)) (lower X)
  have hj := (hJ.differentiable (by simp)) (scaledPoint K⁻¹ X)
  have hs := ((scaledPoint_smooth K⁻¹).differentiable (by simp)) X
  have hf' : DifferentiableAt ℝ (fun Y => F₀ (upper Y)) X :=
    hf.comp X upper.differentiableAt
  have hq' : DifferentiableAt ℝ (fun Y => quadratic (lower Y)) X :=
    hq.comp X lower.differentiableAt
  have hj' : DifferentiableAt ℝ (fun Y => J (scaledPoint K⁻¹ Y)) X :=
    hj.comp X hs
  unfold density
  rw [dir_add (fun Y => F₀ (upper Y) + quadratic (lower Y))
      (fun Y => K * J (scaledPoint K⁻¹ Y)) D X
      (hf'.add hq') (hj'.const_mul K),
    dir_add (fun Y => F₀ (upper Y)) (fun Y => quadratic (lower Y))
      D X hf' hq',
    dir_mul_const_left K _ _ _ hj',
    dir_comp upper F₀ D X upper.differentiableAt hf,
    dir_comp lower quadratic D X lower.differentiableAt hq,
    dir_comp (scaledPoint K⁻¹) J D X hs hj,
    dir_linear, dir_linear, quadratic_dir, scaledPoint_dir]
  unfold dir
  rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hK]

private lemma density_second (F₀ : SmallMat → ℝ) (J : ℝ × BigMat → ℝ)
    (K : ℝ) (hK : K ≠ 0) (hF : ContDiff ℝ ∞ F₀) (hJ : ContDiff ℝ ∞ J)
    (X D : BigMat) :
    hessF (density F₀ J K) X D =
      hessF F₀ (upper X) (upper D) + frobNormSq (lower D) +
        K⁻¹ * dir (dir J (0, D)) (0, D) (scaledPoint K⁻¹ X) := by
  have hf := ((dir_smooth F₀ hF (upper D)).differentiable (by simp)) (upper X)
  have hj := ((dir_smooth J hJ (0, D)).differentiable (by simp))
    (scaledPoint K⁻¹ X)
  have hs := ((scaledPoint_smooth K⁻¹).differentiable (by simp)) X
  have hf' : DifferentiableAt ℝ (fun Y => dir F₀ (upper D) (upper Y)) X :=
    hf.comp X upper.differentiableAt
  have hj' : DifferentiableAt ℝ
      (fun Y => dir J (0, D) (scaledPoint K⁻¹ Y)) X :=
    hj.comp X hs
  let Q : BigMat →L[ℝ] ℝ := (pairCL (lower D)).comp lower
  have hQ : (fun Y => frobInner (lower Y) (lower D)) = Q := by
    funext Y
    exact frob_comm _ _
  have he : dir (density F₀ J K) D =
      (fun Y => dir F₀ (upper D) (upper Y) + Q Y +
        dir J (0, D) (scaledPoint K⁻¹ Y)) := by
    funext Y
    rw [density_first F₀ J K hK hF hJ]
    exact congrArg
      (fun z => dir F₀ (upper D) (upper Y) + z +
        dir J (0, D) (scaledPoint K⁻¹ Y)) (congrFun hQ Y)
  change dir (dir (density F₀ J K) D) D X = _
  rw [he, dir_add (fun Y => dir F₀ (upper D) (upper Y) + Q Y)
      (fun Y => dir J (0, D) (scaledPoint K⁻¹ Y)) D X
      (hf'.add Q.differentiableAt) hj',
    dir_add (fun Y => dir F₀ (upper D) (upper Y)) Q D X
      hf' Q.differentiableAt,
    dir_comp upper (dir F₀ (upper D)) D X upper.differentiableAt hf,
    dir_comp (scaledPoint K⁻¹) (dir J (0, D)) D X hs hj,
    dir_linear, dir_linear, scaledPoint_dir]
  unfold dir
  rw [map_smul, smul_eq_mul]
  rfl

private lemma choose_scale (δ C ε : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ K⁻¹ ≤ δ ∧ K⁻¹ * C ≤ ε := by
  let K := max 1 (max δ⁻¹ (C / ε))
  have hk1 : 1 ≤ K := le_max_left _ _
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hk1
  have hkδ : δ⁻¹ ≤ K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hkC : C / ε ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hk, ?_, ?_⟩
  · rw [← one_div]
    apply (div_le_iff₀ hk).mpr
    have h : 1 / δ ≤ K := by simpa [one_div] using hkδ
    have h' := (div_le_iff₀ hδ).mp h
    simpa [mul_comm] using h'
  · rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hk).mpr
    simpa [mul_comm] using (div_le_iff₀ hε).mp hkC

private lemma exists_convex_scale
    (lam₀ Lam₀ : ℝ) (F₀ : SmallMat → ℝ)
    (hF₀ : IsUniformlyConvexDensity F₀ lam₀ Lam₀)
    (δ : ℝ) (hδ : 0 < δ) (J : ℝ × BigMat → ℝ)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    ∃ (K lam Lam : ℝ), 0 < K ∧ K⁻¹ ≤ δ ∧
      IsUniformlyConvexDensity (density F₀ J K) lam Lam := by
  obtain ⟨C, hC, hbound⟩ := compact_second_bound J hJ hJc
  let ε := min lam₀ 1 / 2
  have hε : 0 < ε := by
    unfold ε
    exact div_pos (lt_min hF₀.1 zero_lt_one) (by norm_num)
  have hε₁ : 2 * ε ≤ lam₀ := by
    unfold ε
    linarith [min_le_left lam₀ (1 : ℝ)]
  have hε₂ : 2 * ε ≤ 1 := by
    unfold ε
    linarith [min_le_right lam₀ (1 : ℝ)]
  obtain ⟨K, hK, hKδ, hKC⟩ := choose_scale δ C ε hδ hε
  have hLam : 0 < Lam₀ := lt_of_lt_of_le hF₀.1 hF₀.2.1
  refine ⟨K, ε, Lam₀ + 1 + ε, hK, hKδ, hε, by linarith,
    density_smooth F₀ J K hF₀.2.2.1 hJ, ?_⟩
  intro X D
  have h₁ := (hF₀.2.2.2 (upper X) (upper D)).1
  have h₂ := (hF₀.2.2.2 (upper X) (upper D)).2
  have h₃ := frob_nonneg (upper D)
  have h₄ := frob_nonneg (lower D)
  have h₅ := frob_nonneg D
  have hnorm : ‖((0 : ℝ), D)‖ = ‖D‖ := by
    simp [Prod.norm_def]
  have herr :
      |K⁻¹ * dir (dir J (0, D)) (0, D) (scaledPoint K⁻¹ X)| ≤
        ε * frobNormSq D := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hK)]
    calc
      _ ≤ K⁻¹ * (C * ‖((0 : ℝ), D)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (hbound (scaledPoint K⁻¹ X) (0, D)) (inv_pos.mpr hK).le
      _ = K⁻¹ * C * ‖D‖ ^ 2 := by rw [hnorm, mul_assoc]
      _ ≤ K⁻¹ * C * frobNormSq D :=
        mul_le_mul_of_nonneg_left (norm_sq_le_frob D)
          (mul_nonneg (inv_pos.mpr hK).le hC)
      _ ≤ ε * frobNormSq D :=
        mul_le_mul_of_nonneg_right hKC h₅
  obtain ⟨herr₁, herr₂⟩ := abs_le.mp herr
  rw [density_second F₀ J K hK.ne' hF₀.2.2.1 hJ]
  rw [split_frob D] at herr₁ herr₂ ⊢
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hε₁ h₃,
      mul_le_mul_of_nonneg_right hε₂ h₄]
  · nlinarith [mul_nonneg hLam.le h₄]

private lemma density_grad_on_graph
    {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat} {H : ST → HeatMat}
    {δ : ℝ} {J : ℝ × BigMat → ℝ}
    (F₀ : SmallMat → ℝ) (hF₀ : ContDiff ℝ ∞ F₀)
    (hJ : ContDiff ℝ ∞ J) (hjet : JetCondition v b H δ J)
    (K : ℝ) (hK : 0 < K) (hKδ : K⁻¹ ≤ δ)
    (x : Vec 3) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    gradF (density F₀ J K)
        (joinRows (fieldA v (x, t)) (K • heatGradZ x t)) =
      joinRows (gradF F₀ (fieldA v (x, t)) + b (x, t))
        (K • heatGradZ x t + K⁻¹ • H (x, t)) := by
  let X := joinRows (fieldA v (x, t)) (K • heatGradZ x t)
  have hu : upper X = fieldA v (x, t) := upper_join _ _
  have hl : lower X = K • heatGradZ x t := lower_join _ _
  have hs : scaledPoint K⁻¹ X = (K⁻¹, graphPoint v K⁻¹ (x, t)) := by
    apply Prod.ext
    · rfl
    · change K⁻¹ • X = graphPoint v K⁻¹ (x, t)
      funext i
      revert i
      apply all_rows
      · intro i
        simp [X, graphPoint]
      · intro i
        simp [X, graphPoint, modeField, smul_smul, hK.ne']
  have hdir : ∀ D : BigMat,
      dir (density F₀ J K) D X =
        dir F₀ (upper D) (fieldA v (x, t)) +
        frobInner (K • heatGradZ x t) (lower D) +
        (frobInner (b (x, t)) (upper D) +
          K⁻¹ * frobInner (H (x, t)) (lower D)) := by
    intro D
    rw [density_first F₀ J K hK.ne' hF₀ hJ, hu, hl, hs,
      hjet K⁻¹ ⟨(inv_pos.mpr hK).le, hKδ⟩ x t ht D]
  funext i
  revert i
  apply all_rows
  · intro i
    funext j
    rw [joinRows_first]
    change dir (density F₀ J K) (unitMat (firstIndex i) j) X =
      dir F₀ (unitMat i j) (fieldA v (x, t)) + b (x, t) i j
    rw [hdir, upper_unit_first, lower_unit_first, frob_zero_right,
      frob_unit, frob_zero_right]
    ring
  · intro i
    funext j
    rw [joinRows_last]
    change dir (density F₀ J K) (unitMat (lastIndex i) j) X =
      (K • heatGradZ x t) i j + K⁻¹ * H (x, t) i j
    rw [hdir, upper_unit_last, lower_unit_last, frob_unit,
      frob_zero_right, frob_unit]
    simp [dir]

private def combined (v : Vec 3 → ℝ → Vec 10) (K : ℝ)
    (x : Vec 3) (t : ℝ) : Vec 22 :=
  joinRows (v x t) (K • heatZ x t)

private lemma combined_initial
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b) (K : ℝ) :
    ContDiff ℝ ∞ (fun x => combined v K x (-1)) := by
  have hz : ContDiff ℝ ∞ (fun x => heatZ x (-1)) :=
    heat_smooth.comp (contDiff_id.prodMk contDiff_const)
  apply contDiff_pi.mpr
  apply all_rows
  · intro i
    simp only [combined, joinRows_first]
    exact contDiff_pi.mp hv.initial i
  · intro i
    simp only [combined, joinRows_last, Pi.smul_apply, smul_eq_mul]
    exact contDiff_const.mul (contDiff_pi.mp hz i)

private lemma combined_periodic
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b) (K : ℝ) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic (fun x => combined v K x t) := by
  intro t ht x k
  exact congrArg₂ (fun a : Vec 10 => fun z : Vec 12 => joinRows a (K • z))
    (hv.periodic t ht x k) (heat_periodic t x k)

private lemma combined_smooth_at
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b) (K : ℝ) (p : ST) (hp : p ∈ goodSet) :
    ContDiffAt ℝ ∞ (Function.uncurry (combined v K)) p := by
  apply contDiffAt_pi.mpr
  apply all_rows
  · intro i
    simp only [Function.uncurry, combined, joinRows_first]
    exact contDiffAt_pi.mp (hv.smooth p hp) i
  · intro i
    simp only [Function.uncurry, combined, joinRows_last, Pi.smul_apply,
      smul_eq_mul]
    exact contDiffAt_const.mul (contDiffAt_pi.mp heat_smooth.contDiffAt i)

private lemma combined_continuous
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b) (K : ℝ) :
    ContinuousOn (Function.uncurry (combined v K))
      (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0) := by
  apply continuousOn_pi.mpr
  apply all_rows
  · intro i
    simp only [Function.uncurry, combined, joinRows_first]
    exact continuousOn_pi.mp hv.continuous i
  · intro i
    simp only [Function.uncurry, combined, joinRows_last, Pi.smul_apply,
      smul_eq_mul]
    exact continuousOn_const.mul
      ((continuous_pi_iff.mp heat_smooth.continuous i).continuousOn)

private lemma combined_singular
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b) (K : ℝ) :
    ¬ DifferentiableAt ℝ (fun x => combined v K x 0) 0 := by
  intro hd
  apply hv.singular
  apply differentiableAt_pi.mpr
  intro i
  have h := differentiableAt_pi.mp hd (firstIndex i)
  simpa only [combined, joinRows_first] using h

private lemma combined_lipschitz
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b) (K : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ x y : Vec 3,
      vecNorm (combined v K x t - combined v K y t) ≤ L * vecNorm (x - y) := by
  obtain ⟨L, hL, hLip⟩ := hv.lipschitz
  let M := L + |K| * (3 * Real.exp 2)
  have hM : 0 ≤ M := by
    unfold M
    positivity
  refine ⟨22 * M, by positivity, ?_⟩
  intro t ht x y
  let w := combined v K x t - combined v K y t
  let R := M * vecNorm (x - y)
  have hR : 0 ≤ R := mul_nonneg hM (vec_nonneg _)
  have hw : ∀ i : Fin 22, |w i| ≤ R := by
    apply all_rows
    · intro i
      change |combined v K x t (firstIndex i) -
        combined v K y t (firstIndex i)| ≤ R
      simp only [combined, joinRows_first]
      have hc := vec_coord_le (v x t - v y t) i
      have hLM : L ≤ M := le_add_of_nonneg_right (by positivity)
      exact hc.trans ((hLip t ht x y).trans
        (mul_le_mul_of_nonneg_right hLM (vec_nonneg _)))
    · intro i
      change |combined v K x t (lastIndex i) -
        combined v K y t (lastIndex i)| ≤ R
      simp only [combined, joinRows_last, Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, abs_mul]
      calc
        _ ≤ |K| * ((3 * Real.exp 2) * vecNorm (x - y)) :=
          mul_le_mul_of_nonneg_left (heat_coord_lipschitz t ht x y i)
            (abs_nonneg _)
        _ = (|K| * (3 * Real.exp 2)) * vecNorm (x - y) := by ring
        _ ≤ R := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hL) (vec_nonneg _)
  have hs : vecNormSq w ≤ 22 * R ^ 2 := by
    unfold vecNormSq vecDot
    calc
      _ ≤ ∑ _i : Fin 22, R ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa [sq_abs, sq] using
          pow_le_pow_left₀ (abs_nonneg (w i)) (hw i) 2
      _ = 22 * R ^ 2 := by simp
  change Real.sqrt (vecNormSq w) ≤ 22 * M * vecNorm (x - y)
  rw [mul_assoc]
  change Real.sqrt (vecNormSq w) ≤ 22 * R
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg R]⟩

private lemma partial_const_mul (c : ℝ) (f : Vec 3 → ℝ) (x : Vec 3)
    (j : Fin 3) (hf : DifferentiableAt ℝ f x) :
    pderiv j (fun y => c * f y) x = c * pderiv j f x :=
  dir_mul_const_left c f (Pi.single j 1) x hf

private lemma partial_add (f g : Vec 3 → ℝ) (x : Vec 3)
    (j : Fin 3) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv j (fun y => f y + g y) x = pderiv j f x + pderiv j g x :=
  dir_add f g (Pi.single j 1) x hf hg

private lemma heat_spatial_coord_diff (x : Vec 3) (t : ℝ) (i : Fin 12) :
    DifferentiableAt ℝ (fun y => heatZ y t i) x := by
  have hz : ContDiff ℝ ∞ (fun y => heatZ y t) :=
    heat_smooth.comp (contDiff_id.prodMk contDiff_const)
  exact ((contDiff_pi.mp hz i).differentiable (by simp)) x

private lemma combined_gradient (v : Vec 3 → ℝ → Vec 10) (K : ℝ)
    (x : Vec 3) (t : ℝ) :
    spatialGrad (fun y => combined v K y t) x =
      joinRows (fieldA v (x, t)) (K • heatGradZ x t) := by
  funext i
  revert i
  apply all_rows
  · intro i
    funext j
    simp only [spatialGrad, combined, joinRows_first]
    rfl
  · intro i
    funext j
    simp only [spatialGrad, combined, joinRows_last, Pi.smul_apply, smul_eq_mul]
    rw [partial_const_mul K _ x j (heat_spatial_coord_diff x t i)]
    have he := congrFun (congrFun (heat_spatial_grad x t) i) j
    exact congrArg (fun a : ℝ => K * a) he

private lemma lower_flux_divergence (K : ℝ) (H : ST → HeatMat)
    (hHs : ContDiffOn ℝ ∞ H wideSlab)
    (hHd : ∀ x : Vec 3, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
      rowDiv (fun y => H (y, t)) x = 0)
    (x : Vec 3) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    rowDiv (fun y => K • heatGradZ y t + K⁻¹ • H (y, t)) x =
      K • deriv (fun s => heatZ x s) t := by
  rw [heat_equation]
  have hz : ContDiff ℝ ∞ (fun y => heatGradZ y t) :=
    heatGrad_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hH : ContDiffAt ℝ ∞ (fun y => H (y, t)) x :=
    (hHs.contDiffAt (wide_slab_nhds x ht)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  funext i
  have he : ∀ j : Fin 3,
      pderiv j (fun y => (K • heatGradZ y t + K⁻¹ • H (y, t)) i j) x =
        K * pderiv j (fun y => heatGradZ y t i j) x +
        K⁻¹ * pderiv j (fun y => H (y, t) i j) x := by
    intro j
    have h₁ : DifferentiableAt ℝ (fun y => heatGradZ y t i j) x :=
      ((contDiff_pi.mp (contDiff_pi.mp hz i) j).differentiable (by simp)) x
    have h₂ : DifferentiableAt ℝ (fun y => H (y, t) i j) x :=
      (contDiffAt_pi.mp (contDiffAt_pi.mp hH i) j).differentiableAt (by simp)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [partial_add _ _ _ _ (h₁.const_mul K) (h₂.const_mul K⁻¹),
      partial_const_mul _ _ _ _ h₁, partial_const_mul _ _ _ _ h₂]
  change (∑ j, pderiv j
      (fun y => (K • heatGradZ y t + K⁻¹ • H (y, t)) i j) x) =
    K * rowDiv (fun y => heatGradZ y t) x i
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change K * rowDiv (fun y => heatGradZ y t) x i +
      K⁻¹ * rowDiv (fun y => H (y, t)) x i =
    K * rowDiv (fun y => heatGradZ y t) x i
  rw [hHd x t ht]
  simp

private lemma rowDiv_join (A : Vec 3 → SmallMat) (W : Vec 3 → HeatMat)
    (x : Vec 3) :
    rowDiv (fun y => joinRows (A y) (W y)) x =
      joinRows (rowDiv A x) (rowDiv W x) := by
  funext i
  revert i
  apply all_rows
  · intro i
    simp only [rowDiv, joinRows_first]
  · intro i
    simp only [rowDiv, joinRows_last]

private lemma combined_time_derivative
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    (hv : Localized F₀ v b) (K : ℝ)
    (x : Vec 3) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv (fun s => combined v K x s) t =
      joinRows (deriv (fun s => v x s) t) (K • deriv (fun s => heatZ x s) t) := by
  have hv' : DifferentiableAt ℝ (fun s => v x s) t := by
    have hs : ContDiffAt ℝ ∞ (fun s => v x s) t :=
      (hv.smooth (x, t) (inner_good x ht)).comp t
        (contDiffAt_const.prodMk contDiffAt_id)
    exact hs.differentiableAt (by simp)
  have hz' : DifferentiableAt ℝ (fun s => heatZ x s) t := by
    have hs : ContDiff ℝ ∞ (fun s => heatZ x s) :=
      heat_smooth.comp (contDiff_const.prodMk contDiff_id)
    exact (hs.differentiable (by simp)) t
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  apply all_rows
  · intro i
    simp only [combined, joinRows_first]
    exact hasDerivAt_pi.mp hv'.hasDerivAt i
  · intro i
    simp only [combined, joinRows_last, Pi.smul_apply, smul_eq_mul]
    exact (hasDerivAt_pi.mp hz'.hasDerivAt i).const_mul K

private lemma combined_equation
    {F₀ : SmallMat → ℝ} {v : Vec 3 → ℝ → Vec 10} {b : ST → SmallMat}
    {H : ST → HeatMat} {δ : ℝ} {J : ℝ × BigMat → ℝ}
    (hv : Localized F₀ v b)
    (hF₀ : ContDiff ℝ ∞ F₀)
    (hHs : ContDiffOn ℝ ∞ H wideSlab)
    (hHd : ∀ x : Vec 3, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
      rowDiv (fun y => H (y, t)) x = 0)
    (hJ : ContDiff ℝ ∞ J) (hjet : JetCondition v b H δ J)
    (K : ℝ) (hK : 0 < K) (hKδ : K⁻¹ ≤ δ) :
    ∀ x : Vec 3, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
      deriv (fun s => combined v K x s) t =
        rowDiv (fun y => gradF (density F₀ J K)
          (spatialGrad (fun z => combined v K z t) y)) x := by
  intro x t ht
  have hflux :
      (fun y => gradF (density F₀ J K)
        (spatialGrad (fun z => combined v K z t) y)) =
      (fun y => joinRows
        (gradF F₀ (fieldA v (y, t)) + b (y, t))
        (K • heatGradZ y t + K⁻¹ • H (y, t))) := by
    funext y
    rw [combined_gradient]
    exact density_grad_on_graph F₀ hF₀ hJ hjet K hK hKδ y t ht
  rw [hflux, rowDiv_join, combined_time_derivative hv K x t ht,
    hv.equation x t ht, lower_flux_divergence K H hHs hHd x t ht]

end

theorem exists_dim3_classical_example :
    ∃ (lam Lam L : ℝ) (F : Mat 22 3 → ℝ) (u : Vec 3 → ℝ → Vec 22),
      IsUniformlyConvexDensity F lam Lam ∧
      0 ≤ L ∧
      ContDiff ℝ ∞ (fun x => u x (-1)) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic (fun x => u x t)) ∧
      ContDiffOn ℝ ∞ (Function.uncurry u)
        { p : Vec 3 × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬ (p.2 = 0 ∧ IsZeroMod2Pi3 (le_refl 3) p.1) } ∧
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ x y : Vec 3,
        vecNorm (u x t - u y t) ≤ L * vecNorm (x - y)) ∧
      (∀ x : Vec 3, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
        deriv (fun s => u x s) t =
          rowDiv (fun y => gradF F (spatialGrad (fun z => u z t) y)) x) ∧
      ¬ DifferentiableAt ℝ (fun x => u x 0) 0 := by
  obtain ⟨lam₀, Lam₀, F₀, hF₀, hmatch, hzero⟩ := exists_local_density
  obtain ⟨v, b, hv⟩ :=
    exists_localized lam₀ Lam₀ F₀ hF₀ hmatch hzero
  obtain ⟨h, H, hh, hHs, hHp, hHd, hc⟩ := exists_compatible_flux hv
  obtain ⟨δ, J, hδ, hJ, hJc, hjet⟩ :=
    exists_compact_jet hv h H hh hHs hHp hc
  obtain ⟨K, lam, Lam, hK, hKδ, hconvex⟩ :=
    exists_convex_scale lam₀ Lam₀ F₀ hF₀ δ hδ J hJ hJc
  obtain ⟨L, hL, hLip⟩ := combined_lipschitz hv K
  refine ⟨lam, Lam, L, density F₀ J K, combined v K,
    hconvex, hL, combined_initial hv K, combined_periodic hv K,
    ?_, combined_continuous hv K, hLip,
    combined_equation hv hF₀.2.2.1 hHs hHd hJ hjet K hK hKδ,
    combined_singular hv K⟩
  intro p hp
  exact (combined_smooth_at hv K p hp).contDiffWithinAt

end TorusGradFlow.Proofs
