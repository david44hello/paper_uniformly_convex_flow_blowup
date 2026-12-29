-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import GradientFlowBlowup5D.Proofs.LocalProfile
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Periodic Localization and Enlarged Density on $\mathbb{T}^5$ (Section 2)

Given the local 5D profile $(U, P, G, T_{\text{corr}})$, the globally smooth uniformly convex
density $F_0$ realizing $DF_0(DU) = \rho G / 2$, and Lemma 2.2's auxiliary flux construction,
constructs the periodic localization $v = \chi U$, the smooth compactly supported extensions
$b_0, c_0$ via the explicit smooth retraction $\Pi$ of the 30-mode heat gradient embedding $Z$,
the active-region truncation $L_R$, and the enlarged globally uniformly convex density
$\widetilde F(P, S) = F_0(P) + \frac{1}{2}|S|^2 + b_0(S/K) : L_R(P) + c_0(S/K)$
on $\mathbb{R}^{73 \times 5}$ with periodic $u = (v, K z)$, smooth off the terminal singularity.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

namespace GradientFlowBlowup5D

/-! ### Generic calculus helpers -/

private lemma infty_ne_zero' : (∞ : WithTop ℕ∞) ≠ 0 := by simp

private lemma partialX_const_mul {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → ℝ) (j : Fin n)
    (x : Fin n → ℝ) : partialX (fun y => c * f y) j x = c * partialX f j x := by
  have h : fderiv ℝ (c • f) = c • fderiv ℝ f := fderiv_const_smul_field c
  have h1 : fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x := congrFun h x
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j (1 : ℝ))) h1

private lemma partialX_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    partialX (fun y => f y + g y) j x = partialX f j x + partialX g j x := by
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j (1 : ℝ)))
    (fderiv_fun_add hf hg)

private lemma partialX_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : f =ᶠ[nhds x] g) (j : Fin n) : partialX f j x = partialX g j x := by
  unfold partialX
  rw [h.fderiv_eq]

private lemma spatialGradAt_congr {m n : ℕ} {f g : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (h : ∀ᶠ y in nhds x, f y = g y) : spatialGradAt f x = spatialGradAt g x := by
  funext a j
  have h1 : (fun y => f y a) =ᶠ[nhds x] (fun y => g y a) := h.mono fun y hy => congrFun hy a
  exact partialX_congr h1 j

private lemma spatialDivAt_congr {m n : ℕ} {f g : (Fin n → ℝ) → Mat m n} {x : Fin n → ℝ}
    (h : ∀ᶠ y in nhds x, f y = g y) : spatialDivAt f x = spatialDivAt g x := by
  funext a
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (fun y => f y a j) =ᶠ[nhds x] (fun y => g y a j) :=
    h.mono fun y hy => congrFun (congrFun hy a) j
  exact partialX_congr h1 j

private lemma spatialDivAt_const_smul {m n : ℕ} (c : ℝ) (M : (Fin n → ℝ) → Mat m n)
    (x : Fin n → ℝ) : spatialDivAt (fun y => c • M y) x = c • spatialDivAt M x := by
  funext a
  have h1 : ∀ j : Fin n, partialX (fun y => (c • M y) a j) j x
      = c * partialX (fun y => M y a j) j x :=
    fun j => partialX_const_mul c (fun y => M y a j) j x
  show ∑ j : Fin n, partialX (fun y => (c • M y) a j) j x
      = c * ∑ j : Fin n, partialX (fun y => M y a j) j x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h1 j

private lemma spatialGradAt_zero {m n : ℕ} (x : Fin n → ℝ) :
    spatialGradAt (fun _ : Fin n → ℝ => (0 : Fin m → ℝ)) x = 0 := by
  funext a j
  have h : fderiv ℝ (fun _ : Fin n → ℝ => (0 : ℝ)) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j (1 : ℝ))) h

private lemma partialX_slice {f : (Fin 5 → ℝ) → ℝ → ℝ} {x : Fin 5 → ℝ} {t : ℝ}
    (h : DifferentiableAt ℝ (fun p : (Fin 5 → ℝ) × ℝ => f p.1 p.2) (x, t)) (j : Fin 5) :
    partialX (fun y => f y t) j x =
      fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => f p.1 p.2) (x, t) (Pi.single j (1 : ℝ), (0 : ℝ)) := by
  have h1 : HasFDerivAt (fun y : Fin 5 → ℝ => (y, t))
      (ContinuousLinearMap.inl ℝ (Fin 5 → ℝ) ℝ) x := hasFDerivAt_prodMk_left x t
  have h2 := HasFDerivAt.comp (g := fun p : (Fin 5 → ℝ) × ℝ => f p.1 p.2)
    (f := fun y : Fin 5 → ℝ => (y, t)) x h.hasFDerivAt h1
  have h3 : fderiv ℝ (fun y => f y t) x =
      (fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => f p.1 p.2) (x, t)).comp
        (ContinuousLinearMap.inl ℝ (Fin 5 → ℝ) ℝ) := h2.fderiv
  exact congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ => L (Pi.single j (1 : ℝ))) h3

private lemma differentiableAt_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 5 → ℝ) → ℝ → E} {x : Fin 5 → ℝ} {t : ℝ}
    (h : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => f p.1 p.2) (x, t)) :
    DifferentiableAt ℝ (fun s => f x s) t := by
  have h1 : DifferentiableAt ℝ (fun s : ℝ => (x, s)) t :=
    (hasFDerivAt_prodMk_right x t).differentiableAt
  exact DifferentiableAt.comp (g := fun p : (Fin 5 → ℝ) × ℝ => f p.1 p.2)
    (f := fun s : ℝ => (x, s)) t (h.differentiableAt infty_ne_zero') h1

/-! ### Norm helpers -/

private lemma abs_mul_self_le {a D : ℝ} (h : |a| ≤ D) : a * a ≤ D * D := by
  have h1 := mul_self_le_mul_self (abs_nonneg a) h
  rwa [abs_mul_abs_self] at h1

private lemma exists_vecNorm_bound (m : ℕ) (D : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ w : Fin m → ℝ, (∀ a, |w a| ≤ D) → vecNorm w ≤ S := by
  refine ⟨Real.sqrt (∑ _a : Fin m, D * D), Real.sqrt_nonneg _, fun w hw => ?_⟩
  have h : ∑ a : Fin m, w a * w a ≤ ∑ _a : Fin m, D * D :=
    Finset.sum_le_sum fun a _ => abs_mul_self_le (hw a)
  have h' : vecNormSq w ≤ ∑ _a : Fin m, D * D := h
  exact Real.sqrt_le_sqrt h'

private lemma exists_frobNorm_bound (m n : ℕ) (D : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ A : Mat m n, (∀ a j, |A a j| ≤ D) →
      Real.sqrt (frobNormSq A) ≤ S := by
  refine ⟨Real.sqrt (∑ _a : Fin m, ∑ _j : Fin n, D * D), Real.sqrt_nonneg _, fun A hA => ?_⟩
  have h : ∑ a : Fin m, ∑ j : Fin n, A a j * A a j ≤ ∑ _a : Fin m, ∑ _j : Fin n, D * D :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => abs_mul_self_le (hA a j)
  have h' : frobNormSq A ≤ ∑ _a : Fin m, ∑ _j : Fin n, D * D := h
  exact Real.sqrt_le_sqrt h'

private lemma norm5Sq_nonneg (x : Fin 5 → ℝ) : 0 ≤ norm5Sq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private lemma sq_le_norm5Sq (x : Fin 5 → ℝ) (i : Fin 5) : x i ^ 2 ≤ norm5Sq x :=
  Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private lemma norm5Sq_smooth : ContDiff ℝ ∞ norm5Sq := by
  have h : ContDiff ℝ ∞ (fun x : Fin 5 → ℝ => ∑ i : Fin 5, (x i) ^ 2) := by fun_prop
  exact h

private lemma eq_zero_of_norm5Sq {x : Fin 5 → ℝ} (h : norm5Sq x ≤ 0) : x = 0 := by
  funext i
  have h1 := sq_le_norm5Sq x i
  have h2 : x i ^ 2 = 0 := le_antisymm (h1.trans h) (sq_nonneg _)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h2

private lemma norm5_neg (x : Fin 5 → ℝ) : norm5 (-x) = norm5 x := by
  have h : norm5Sq (-x) = norm5Sq x :=
    Finset.sum_congr rfl fun i _ => neg_sq (x i)
  unfold norm5
  rw [h]

private lemma norm5_lt {x : Fin 5 → ℝ} (h : norm5Sq x < 9 / 25) : norm5 x < 3 / 5 :=
  (Real.sqrt_lt' (by norm_num)).2 (lt_of_lt_of_eq h (by norm_num))

private lemma lt_norm5 {x : Fin 5 → ℝ} (h : 49 / 100 < norm5Sq x) : 7 / 10 < norm5 x :=
  (Real.lt_sqrt (by norm_num)).2 (lt_of_eq_of_lt (by norm_num) h)

private lemma le_norm5 {x : Fin 5 → ℝ} (h : 9 / 16 ≤ norm5Sq x) : 3 / 4 ≤ norm5 x :=
  (Real.le_sqrt' (by norm_num)).2 (le_of_eq_of_le (by norm_num) h)

private lemma eventually_inner {y : Fin 5 → ℝ} (h : norm5Sq y < 9 / 25) :
    ∀ᶠ z in nhds y, norm5 z < 3 / 5 := by
  have h1 : ∀ᶠ z in nhds y, norm5Sq z < 9 / 25 :=
    (isOpen_lt norm5Sq_smooth.continuous continuous_const).mem_nhds h
  exact h1.mono fun z hz => norm5_lt hz

private lemma eventually_outer {y : Fin 5 → ℝ} (h : 49 / 100 < norm5Sq y) :
    ∀ᶠ z in nhds y, 7 / 10 < norm5 z := by
  have h1 : ∀ᶠ z in nhds y, 49 / 100 < norm5Sq z :=
    (isOpen_lt continuous_const norm5Sq_smooth.continuous).mem_nhds h
  exact h1.mono fun z hz => lt_norm5 hz

/-! ### Radial cutoff -/

private structure IsCutoff (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ r, 0 ≤ χ r
  le_one : ∀ r, χ r ≤ 1
  one : ∀ r, r ≤ 3 / 5 → χ r = 1
  zero : ∀ r, 7 / 10 ≤ r → χ r = 0

private lemma exists_cutoff : ∃ χ : ℝ → ℝ, IsCutoff χ := by
  have h0 : ContDiff ℝ ∞ (fun r : ℝ => 7 - 10 * r) := by fun_prop
  refine ⟨fun r => Real.smoothTransition (7 - 10 * r), ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff (n := ⊤)).comp h0
  · exact fun r => Real.smoothTransition.nonneg _
  · exact fun r => Real.smoothTransition.le_one _
  · exact fun r hr => Real.smoothTransition.one_of_one_le (by linarith)
  · exact fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma cutoff_deriv_inner {χ : ℝ → ℝ} (hχ : IsCutoff χ) {r : ℝ} (h : r < 3 / 5) :
    deriv χ r = 0 := by
  have h1 : χ =ᶠ[nhds r] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds h] with s hs
    exact hχ.one s (le_of_lt hs)
  rw [h1.deriv_eq]
  exact deriv_const r 1

private lemma cutoff_deriv_outer {χ : ℝ → ℝ} (hχ : IsCutoff χ) {r : ℝ} (h : 7 / 10 < r) :
    deriv χ r = 0 := by
  have h1 : χ =ᶠ[nhds r] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact hχ.zero s (le_of_lt hs)
  rw [h1.deriv_eq]
  exact deriv_const r 0

private lemma radial_smooth {g : ℝ → ℝ} {c : ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : ∀ r, r < 3 / 5 → g r = c) : ContDiff ℝ ∞ (fun x : Fin 5 → ℝ => g (norm5 x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : norm5Sq x = 0
  · have hlt : norm5Sq x < 9 / 25 := by rw [hx]; norm_num
    have hev : (fun y : Fin 5 → ℝ => g (norm5 y)) =ᶠ[nhds x] fun _ => c :=
      (eventually_inner hlt).mono fun y hy => hc _ hy
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have h1 : ContDiffAt ℝ ∞ norm5 x := (norm5Sq_smooth.contDiffAt).sqrt hx
    exact hg.contDiffAt.comp x h1

/-! ### Periodic extension from the fundamental cell -/

private noncomputable def wrapPi (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => toIocMod Real.two_pi_pos (-Real.pi) (x i)

private noncomputable def perExt {E : Type*} (f : (Fin 5 → ℝ) → ℝ → E)
    (x : Fin 5 → ℝ) (t : ℝ) : E := f (wrapPi x) t

private lemma wrapPi_bounds (x : Fin 5 → ℝ) (i : Fin 5) :
    -Real.pi < wrapPi x i ∧ wrapPi x i ≤ Real.pi := by
  have h : wrapPi x i ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (x i)
  have h2 := h.2
  exact ⟨h.1, by linarith⟩

private lemma wrapPi_shift (x : Fin 5 → ℝ) (k : Fin 5 → ℤ) :
    wrapPi (fun i => x i + 2 * Real.pi * (k i : ℝ)) = wrapPi x := by
  funext i
  have h := toIocMod_add_zsmul Real.two_pi_pos (-Real.pi) (x i) (k i)
  have e : x i + 2 * Real.pi * (k i : ℝ) = x i + (k i) • (2 * Real.pi) := by
    rw [zsmul_eq_mul]; ring
  show toIocMod Real.two_pi_pos (-Real.pi) (x i + 2 * Real.pi * (k i : ℝ)) =
    toIocMod Real.two_pi_pos (-Real.pi) (x i)
  rw [e]
  exact h

private lemma wrapPi_self {x : Fin 5 → ℝ} (h : ∀ i, -Real.pi < x i ∧ x i ≤ Real.pi) :
    wrapPi x = x := by
  funext i
  exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨(h i).1, by linarith [(h i).2]⟩

private lemma exists_wrap (x : Fin 5 → ℝ) :
    ∃ k : Fin 5 → ℤ, ∀ i, wrapPi x i + 2 * Real.pi * (k i : ℝ) = x i := by
  refine ⟨fun i => toIocDiv Real.two_pi_pos (-Real.pi) (x i), fun i => ?_⟩
  have h : wrapPi x i + toIocDiv Real.two_pi_pos (-Real.pi) (x i) • (2 * Real.pi) = x i :=
    toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (x i)
  rw [zsmul_eq_mul] at h
  linarith

private lemma perExt_shift {E : Type*} (f : (Fin 5 → ℝ) → ℝ → E) (x : Fin 5 → ℝ)
    (k : Fin 5 → ℤ) (t : ℝ) :
    perExt f (fun i => x i + 2 * Real.pi * (k i : ℝ)) t = perExt f x t := by
  unfold perExt
  rw [wrapPi_shift]

private lemma perExt_near {E : Type*} [Zero E] {f : (Fin 5 → ℝ) → ℝ → E}
    (hf : ∀ x t, 3 / 4 ≤ norm5 x → f x t = 0) (y : Fin 5 → ℝ)
    (hy : ∀ i, |y i| < Real.pi + 1) (t : ℝ) : perExt f y t = f y t := by
  have hpi := Real.pi_gt_three
  by_cases h : ∀ i, -Real.pi < y i ∧ y i ≤ Real.pi
  · unfold perExt
    rw [wrapPi_self h]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have big : ∀ z : Fin 5 → ℝ, 1 ≤ |z i| → f z t = 0 := by
      intro z hz
      have h1 : |z i| ≤ norm5 z := Real.abs_le_sqrt (sq_le_norm5Sq z i)
      exact hf z t (by linarith)
    have habs : Real.pi ≤ |y i| := by
      by_contra hlt
      have h2 := abs_lt.1 (not_le.1 hlt)
      exact hi ⟨h2.1, h2.2.le⟩
    have hw : 1 ≤ |wrapPi y i| := by
      obtain ⟨k, hk⟩ := exists_wrap y
      have hki := hk i
      by_contra hlt
      have h2 := abs_lt.1 (not_le.1 hlt)
      have h3 := abs_lt.1 (hy i)
      have h4 := h2.1
      have h5 := h2.2
      have h6 := h3.1
      have h7 := h3.2
      have hk0 : k i = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have h8 : (k i : ℝ) ≤ -1 := by exact_mod_cast (show k i ≤ -1 by omega)
          have h9 : 2 * Real.pi * (k i : ℝ) ≤ 2 * Real.pi * (-1) :=
            mul_le_mul_of_nonneg_left h8 (by linarith)
          linarith
        · have h8 : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast (show 1 ≤ k i by omega)
          have h9 : 2 * Real.pi * 1 ≤ 2 * Real.pi * (k i : ℝ) :=
            mul_le_mul_of_nonneg_left h8 (by linarith)
          linarith
      rw [hk0, Int.cast_zero, mul_zero, add_zero] at hki
      rw [hki] at hlt
      exact hlt (by linarith)
    have e1 : perExt f y t = 0 := big (wrapPi y) hw
    rw [e1, big y (by linarith)]

private lemma perExt_local {E : Type*} [Zero E] {f : (Fin 5 → ℝ) → ℝ → E}
    (hf : ∀ x t, 3 / 4 ≤ norm5 x → f x t = 0) (x₀ : Fin 5 → ℝ) :
    ∀ᶠ x in nhds x₀, ∀ t, perExt f x t = f (x - (x₀ - wrapPi x₀)) t := by
  obtain ⟨k, hk⟩ := exists_wrap x₀
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx t
  have hy : ∀ i, |(x - (x₀ - wrapPi x₀)) i| < Real.pi + 1 := by
    intro i
    have h1 : dist x x₀ < 1 := hx
    have h2 : dist (x i) (x₀ i) ≤ dist x x₀ := dist_le_pi_dist x x₀ i
    rw [Real.dist_eq] at h2
    have h3 := abs_lt.1 (lt_of_le_of_lt h2 h1)
    have h4 := h3.1
    have h5 := h3.2
    have h6 := (wrapPi_bounds x₀ i).1
    have h7 := (wrapPi_bounds x₀ i).2
    show |x i - (x₀ i - wrapPi x₀ i)| < Real.pi + 1
    rw [abs_lt]
    constructor <;> linarith
  have hx' : x = fun i => (x - (x₀ - wrapPi x₀)) i + 2 * Real.pi * (k i : ℝ) := by
    funext i
    show x i = x i - (x₀ i - wrapPi x₀ i) + 2 * Real.pi * (k i : ℝ)
    linarith [hk i]
  calc perExt f x t
      = perExt f (fun i => (x - (x₀ - wrapPi x₀)) i + 2 * Real.pi * (k i : ℝ)) t :=
        congrArg (fun z => perExt f z t) hx'
    _ = perExt f (x - (x₀ - wrapPi x₀)) t := perExt_shift f _ k t
    _ = f (x - (x₀ - wrapPi x₀)) t := perExt_near hf _ hy t

private lemma perExt_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 5 → ℝ) → ℝ → E} (hf : ∀ x t, 3 / 4 ≤ norm5 x → f x t = 0)
    (x₀ : Fin 5 → ℝ) (t₀ : ℝ)
    (h : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => f p.1 p.2) (wrapPi x₀, t₀)) :
    ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => perExt f p.1 p.2) (x₀, t₀) := by
  have hev : (fun p : (Fin 5 → ℝ) × ℝ => perExt f p.1 p.2) =ᶠ[nhds (x₀, t₀)]
      fun p => f (p.1 - (x₀ - wrapPi x₀)) p.2 := by
    have h0 : Filter.Tendsto (fun p : (Fin 5 → ℝ) × ℝ => p.1) (nhds (x₀, t₀)) (nhds x₀) :=
      continuous_fst.tendsto (x₀, t₀)
    exact (h0.eventually (perExt_local hf x₀)).mono fun p hp => hp p.2
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hg : ContDiffAt ℝ ∞
      (fun p : (Fin 5 → ℝ) × ℝ => (p.1 - (x₀ - wrapPi x₀), p.2)) (x₀, t₀) :=
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffAt
  have h' : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => f p.1 p.2)
      (x₀ - (x₀ - wrapPi x₀), t₀) := by
    rw [sub_sub_cancel]
    exact h
  exact ContDiffAt.comp (g := fun p : (Fin 5 → ℝ) × ℝ => f p.1 p.2)
    (f := fun p : (Fin 5 → ℝ) × ℝ => (p.1 - (x₀ - wrapPi x₀), p.2)) (x₀, t₀) h' hg

private lemma perExt_partialX {E : Type*} [Zero E] {f : (Fin 5 → ℝ) → ℝ → E}
    (hf : ∀ x t, 3 / 4 ≤ norm5 x → f x t = 0) (φ : E → ℝ) (x₀ : Fin 5 → ℝ) (t : ℝ)
    (j : Fin 5) :
    partialX (fun y => φ (perExt f y t)) j x₀ = partialX (fun y => φ (f y t)) j (wrapPi x₀) := by
  have hev : (fun y => φ (perExt f y t)) =ᶠ[nhds x₀]
      fun y => φ (f (y - (x₀ - wrapPi x₀)) t) :=
    (perExt_local hf x₀).mono fun y hy => congrArg φ (hy t)
  rw [partialX_congr hev j]
  have h : fderiv ℝ (fun y => φ (f (y - (x₀ - wrapPi x₀)) t)) x₀
      = fderiv ℝ (fun y => φ (f y t)) (x₀ - (x₀ - wrapPi x₀)) :=
    fderiv_comp_sub (𝕜 := ℝ) (f := fun y => φ (f y t)) (x := x₀) (x₀ - wrapPi x₀)
  have e : x₀ - (x₀ - wrapPi x₀) = wrapPi x₀ := sub_sub_cancel _ _
  unfold partialX
  rw [h, e]

private lemma perExt_grad {m : ℕ} {f : (Fin 5 → ℝ) → ℝ → (Fin m → ℝ)}
    (hf : ∀ x t, 3 / 4 ≤ norm5 x → f x t = 0) (x₀ : Fin 5 → ℝ) (t : ℝ) :
    spatialGradAt (fun y => perExt f y t) x₀ = spatialGradAt (fun y => f y t) (wrapPi x₀) := by
  funext a j
  exact perExt_partialX hf (fun w : Fin m → ℝ => w a) x₀ t j

private lemma perExt_div {m : ℕ} {f : (Fin 5 → ℝ) → ℝ → Mat m 5}
    (hf : ∀ x t, 3 / 4 ≤ norm5 x → f x t = 0) (x₀ : Fin 5 → ℝ) (t : ℝ) :
    spatialDivAt (fun y => perExt f y t) x₀ = spatialDivAt (fun y => f y t) (wrapPi x₀) := by
  funext a
  exact Finset.sum_congr rfl fun j _ =>
    perExt_partialX hf (fun M : Mat m 5 => M a j) x₀ t j

private lemma perExt_neg {E : Type*} [Zero E] {f : (Fin 5 → ℝ) → ℝ → E}
    (hf : ∀ x t, 3 / 4 ≤ norm5 x → f x t = 0) (x : Fin 5 → ℝ) (t : ℝ) :
    perExt f (-x) t = f (-(wrapPi x)) t := by
  obtain ⟨k, hk⟩ := exists_wrap x
  have hx' : -x = fun i => (-(wrapPi x)) i + 2 * Real.pi * (((fun i => -(k i)) i : ℤ) : ℝ) := by
    funext i
    show -(x i) = -(wrapPi x i) + 2 * Real.pi * ((-(k i) : ℤ) : ℝ)
    rw [Int.cast_neg]
    linarith [hk i]
  have hy : ∀ i, |(-(wrapPi x)) i| < Real.pi + 1 := by
    intro i
    have h6 := (wrapPi_bounds x i).1
    have h7 := (wrapPi_bounds x i).2
    show |-(wrapPi x i)| < Real.pi + 1
    rw [abs_lt]
    constructor <;> linarith
  calc perExt f (-x) t
      = perExt f (fun i => (-(wrapPi x)) i
          + 2 * Real.pi * (((fun i => -(k i)) i : ℤ) : ℝ)) t :=
        congrArg (fun z => perExt f z t) hx'
    _ = perExt f (-(wrapPi x)) t := perExt_shift f _ (fun i => -(k i)) t
    _ = f (-(wrapPi x)) t := perExt_near hf _ hy t

private lemma wrapPi_cell {x : Fin 5 → ℝ} (hx : x ∈ torusCell 5) : wrapPi x = x :=
  wrapPi_self fun i => hx i (Set.mem_univ i)

private lemma wrapPi_ball {x : Fin 5 → ℝ} (hx : norm5Sq x ≤ 1 / 4) : wrapPi x = x := by
  refine wrapPi_self fun i => ?_
  have hpi := Real.pi_gt_three
  have h1 : |x i| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_le_norm5Sq x i])
  have h2 := abs_le.1 h1
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
/-! ### The localized field on one cell -/

private noncomputable def locV (χ : ℝ → ℝ) (U : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ))
    (x : Fin 5 → ℝ) (t : ℝ) : Fin 43 → ℝ := χ (norm5 x) • U x t

private noncomputable def locB (χ : ℝ → ℝ) (G : (Fin 5 → ℝ) → Mat 43 5)
    (Tcorr : (Fin 5 → ℝ) → ℝ → Mat 43 5) (x : Fin 5 → ℝ) (t : ℝ) : Mat 43 5 :=
  (χ (norm5 x) * rhoVal x t / 2) • G (simVec x t) + (deriv χ (norm5 x)) • Tcorr x t

private lemma locV_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) (U : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ))
    (x : Fin 5 → ℝ) (t : ℝ) (h : 7 / 10 < norm5 x) : locV χ U x t = 0 := by
  unfold locV
  rw [hχ.zero _ h.le, zero_smul]

private lemma locB_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) (G : (Fin 5 → ℝ) → Mat 43 5)
    (Tcorr : (Fin 5 → ℝ) → ℝ → Mat 43 5)
    (x : Fin 5 → ℝ) (t : ℝ) (h : 7 / 10 < norm5 x) : locB χ G Tcorr x t = 0 := by
  unfold locB
  rw [hχ.zero _ h.le, cutoff_deriv_outer hχ h, zero_mul, zero_div, zero_smul, zero_smul, add_zero]

private lemma locV_inner {χ : ℝ → ℝ} (hχ : IsCutoff χ) (U : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ))
    (x : Fin 5 → ℝ) (t : ℝ) (h : norm5 x < 3 / 5) : locV χ U x t = U x t := by
  unfold locV
  rw [hχ.one _ h.le, one_smul]

private lemma locB_inner {χ : ℝ → ℝ} (hχ : IsCutoff χ) (G : (Fin 5 → ℝ) → Mat 43 5)
    (Tcorr : (Fin 5 → ℝ) → ℝ → Mat 43 5)
    (x : Fin 5 → ℝ) (t : ℝ) (h : norm5 x < 3 / 5) :
    locB χ G Tcorr x t = (rhoVal x t / 2) • G (simVec x t) := by
  unfold locB
  rw [hχ.one _ h.le, cutoff_deriv_inner hχ h, one_mul, zero_smul, add_zero]

private lemma isOpen_reg : IsOpen {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 - p.2} :=
  isOpen_lt continuous_const
    ((norm5Sq_smooth.continuous.comp continuous_fst).sub continuous_snd)

private lemma locV_contDiffAt {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    {U : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)}
    (hU : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => U p.1 p.2)
      {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 - p.2})
    {y : Fin 5 → ℝ} {t : ℝ} (h : 0 < norm5Sq y - t) :
    ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => locV χ U p.1 p.2) (y, t) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => U p.1 p.2) (y, t) :=
    hU.contDiffAt (isOpen_reg.mem_nhds h)
  have h2 : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => χ (norm5 p.1)) (y, t) :=
    ((radial_smooth hχ.smooth fun r hr => hχ.one r hr.le).comp contDiff_fst).contDiffAt
  exact h2.smul h1

private lemma locB_contDiffAt {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    {G : (Fin 5 → ℝ) → Mat 43 5} {Tcorr : (Fin 5 → ℝ) → ℝ → Mat 43 5}
    (hG : ContDiff ℝ ∞ G)
    (hT : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => Tcorr p.1 p.2)
      {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 ∧ 0 < norm5Sq p.1 - p.2})
    {y : Fin 5 → ℝ} {t : ℝ} (h : 0 < norm5Sq y - t) :
    ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => locB χ G Tcorr p.1 p.2) (y, t) := by
  have hd : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => norm5Sq p.1 - p.2) (y, t) :=
    ((norm5Sq_smooth.comp contDiff_fst).sub contDiff_snd).contDiffAt
  have hne : norm5Sq y - t ≠ 0 := h.ne'
  have hχ' : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => χ (norm5 p.1)) (y, t) :=
    ((radial_smooth hχ.smooth fun r hr => hχ.one r hr.le).comp contDiff_fst).contDiffAt
  have hdχ : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => deriv χ (norm5 p.1)) (y, t) :=
    ((radial_smooth (contDiff_infty_iff_deriv.1 hχ.smooth).2
      fun r hr => cutoff_deriv_inner hχ hr).comp contDiff_fst).contDiffAt
  have hrho : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => rhoVal p.1 p.2) (y, t) :=
    hd.rpow_const_of_ne hne
  have hsim : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => simVec p.1 p.2) (y, t) := by
    refine contDiffAt_pi.2 fun i => ?_
    have h1 : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => p.1 i) (y, t) :=
      ((contDiff_pi.1 contDiff_id i).comp contDiff_fst).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => Real.sqrt (norm5Sq p.1 - p.2)) (y, t) :=
      hd.sqrt hne
    have h3 : Real.sqrt (norm5Sq y - t) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    have h4 := ContDiffAt.div h1 h2 h3
    exact h4
  have hGs : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => G (simVec p.1 p.2)) (y, t) :=
    ContDiffAt.comp (g := G) (f := fun p : (Fin 5 → ℝ) × ℝ => simVec p.1 p.2) (y, t)
      hG.contDiffAt hsim
  have hc : ContDiffAt ℝ ∞
      (fun p : (Fin 5 → ℝ) × ℝ => χ (norm5 p.1) * rhoVal p.1 p.2 / 2) (y, t) :=
    ContDiffAt.div_const (hχ'.mul hrho) 2
  have hA : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ =>
      (χ (norm5 p.1) * rhoVal p.1 p.2 / 2) • G (simVec p.1 p.2)) (y, t) := hc.smul hGs
  have hB : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ =>
      (deriv χ (norm5 p.1)) • Tcorr p.1 p.2) (y, t) := by
    rcases (norm5Sq_nonneg y).lt_or_eq with hpos | hzero
    · have ho : IsOpen {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 ∧ 0 < norm5Sq p.1 - p.2} :=
        (isOpen_lt continuous_const (norm5Sq_smooth.continuous.comp continuous_fst)).inter
          isOpen_reg
      have h1 : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => Tcorr p.1 p.2) (y, t) :=
        hT.contDiffAt (ho.mem_nhds ⟨hpos, h⟩)
      exact hdχ.smul h1
    · have hlt : norm5Sq y < 9 / 25 := by rw [← hzero]; norm_num
      have h0 : Filter.Tendsto (fun p : (Fin 5 → ℝ) × ℝ => p.1) (nhds (y, t)) (nhds y) :=
        continuous_fst.tendsto (y, t)
      have hev : (fun p : (Fin 5 → ℝ) × ℝ => (deriv χ (norm5 p.1)) • Tcorr p.1 p.2)
          =ᶠ[nhds (y, t)] fun _ => (0 : Mat 43 5) :=
        (h0.eventually (eventually_inner hlt)).mono fun p hp => by
          show (deriv χ (norm5 p.1)) • Tcorr p.1 p.2 = 0
          rw [cutoff_deriv_inner hχ hp, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact hA.add hB

/-- Bounds of the localized field and its gradient on the closed annulus. -/
private lemma locV_annulus_bound {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    {U : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)}
    (hU : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => U p.1 p.2)
      {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 - p.2}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y t, 1 / 4 ≤ norm5Sq y → norm5Sq y ≤ 9 / 16 → -1 ≤ t → t ≤ 0 →
      (∀ a, |locV χ U y t a| ≤ C) ∧
      ∀ a j, |spatialGradAt (fun z => locV χ U z t) y a j| ≤ C := by
  have hS : IsCompact {y : Fin 5 → ℝ | 1 / 4 ≤ norm5Sq y ∧ norm5Sq y ≤ 9 / 16} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const norm5Sq_smooth.continuous).inter
        (isClosed_le norm5Sq_smooth.continuous continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 5 → ℝ)) (r := 1)).subset ?_
      intro y hy
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_le_norm5Sq y i, hy.2])
  have hK := hS.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 0))
  have hreg : ∀ p ∈ {y : Fin 5 → ℝ | 1 / 4 ≤ norm5Sq y ∧ norm5Sq y ≤ 9 / 16} ×ˢ
      Set.Icc (-1 : ℝ) 0, 0 < norm5Sq p.1 - p.2 := by
    intro p hp
    have h1 : 1 / 4 ≤ norm5Sq p.1 := hp.1.1
    have h2 : p.2 ≤ 0 := hp.2.2
    linarith
  have hc1 : ContinuousOn (fun p : (Fin 5 → ℝ) × ℝ => locV χ U p.1 p.2)
      ({y : Fin 5 → ℝ | 1 / 4 ≤ norm5Sq y ∧ norm5Sq y ≤ 9 / 16} ×ˢ Set.Icc (-1 : ℝ) 0) :=
    fun p hp => (locV_contDiffAt hχ hU (y := p.1) (t := p.2)
      (hreg p hp)).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn
      (fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun z => locV χ U z p.2) p.1)
      ({y : Fin 5 → ℝ | 1 / 4 ≤ norm5Sq y ∧ norm5Sq y ≤ 9 / 16} ×ˢ Set.Icc (-1 : ℝ) 0) := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun j => ?_
    have hcomp : ∀ q : (Fin 5 → ℝ) × ℝ, 0 < norm5Sq q.1 - q.2 →
        ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => locV χ U p.1 p.2 a) q := fun q hq =>
      contDiffAt_pi.1 (locV_contDiffAt hχ hU (y := q.1) (t := q.2) hq) a
    have h1 : ContinuousAt (fun q : (Fin 5 → ℝ) × ℝ =>
        fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => locV χ U p.1 p.2 a) q
          (Pi.single j (1 : ℝ), (0 : ℝ))) p :=
      ((hcomp p (hreg p hp)).continuousAt_fderiv infty_ne_zero').clm_apply continuousAt_const
    refine h1.congr ?_
    have h2 : ∀ᶠ q in nhds p, 0 < norm5Sq q.1 - q.2 := isOpen_reg.mem_nhds (hreg p hp)
    refine h2.mono fun q hq => ?_
    exact (partialX_slice (f := fun y s => locV χ U y s a) (x := q.1) (t := q.2)
      ((hcomp q hq).differentiableAt infty_ne_zero') j).symm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2
  refine ⟨|C1| + |C2|, add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  intro y t h1 h2 h3 h4
  have hm : ((y, t) : (Fin 5 → ℝ) × ℝ) ∈
      {y : Fin 5 → ℝ | 1 / 4 ≤ norm5Sq y ∧ norm5Sq y ≤ 9 / 16} ×ˢ Set.Icc (-1 : ℝ) 0 :=
    ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have b1 : ‖locV χ U y t‖ ≤ C1 := hC1 (y, t) hm
  have b2 : ‖spatialGradAt (fun z => locV χ U z t) y‖ ≤ C2 := hC2 (y, t) hm
  have p1 := le_abs_self C1
  have p2 := le_abs_self C2
  have p3 := abs_nonneg C1
  have p4 := abs_nonneg C2
  constructor
  · intro a
    have h5 : ‖locV χ U y t a‖ ≤ ‖locV χ U y t‖ := norm_le_pi_norm _ a
    rw [Real.norm_eq_abs] at h5
    linarith
  · intro a j
    have h5 : ‖spatialGradAt (fun z => locV χ U z t) y a‖
        ≤ ‖spatialGradAt (fun z => locV χ U z t) y‖ := norm_le_pi_norm _ a
    have h6 : ‖spatialGradAt (fun z => locV χ U z t) y a j‖
        ≤ ‖spatialGradAt (fun z => locV χ U z t) y a‖ := norm_le_pi_norm _ j
    rw [Real.norm_eq_abs] at h6
    linarith

/-- Step 1 of the blueprint: the periodic localized field `v` and its flux `B`. -/
private lemma exists_localized_field
    (U : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ))
    (G : (Fin 5 → ℝ) → Mat 43 5)
    (Tcorr : (Fin 5 → ℝ) → ℝ → Mat 43 5)
    (hU_smooth : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => U p.1 p.2)
      {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 - p.2})
    (hG_smooth : ContDiff ℝ ∞ G)
    (hT_smooth : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => Tcorr p.1 p.2)
      {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 ∧ 0 < norm5Sq p.1 - p.2})
    (hdivG : ∀ x t, 0 < norm5Sq x - t →
      spatialDivAt (fun y => rhoVal y t • G (simVec y t)) x =
        (2 : ℝ) • deriv (fun τ => U x τ) t)
    (hTcorr : ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ →
      ∀ x t, 0 < norm5Sq x → 0 < norm5Sq x - t →
        spatialDivAt (fun y =>
          (χ (norm5 y) * rhoVal y t / 2) • G (simVec y t) +
          (deriv χ (norm5 y)) • Tcorr y t) x =
        χ (norm5 x) • deriv (fun τ => U x τ) t)
    (hparity : ∀ x t (a : Fin 43),
      U (-x) t a = if a.1 < 15 then -(U x t a) else U x t a)
    (F₀ : Mat 43 5 → ℝ)
    (hF₀_zero : fluxOf F₀ 0 = 0)
    (hF₀_realize : ∀ x t, norm5Sq x ≤ 1 → -1 ≤ t → t < 0 →
      fluxOf F₀ (spatialGradAt (fun y => U y t) x) = (rhoVal x t / 2) • G (simVec x t)) :
    ∃ (v : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)) (B : (Fin 5 → ℝ) → ℝ → Mat 43 5),
      (∀ t, IsPeriodic2Pi 5 (fun x => v x t)) ∧
      (∀ t, IsPeriodic2Pi 5 (fun x => B x t)) ∧
      (∀ x t, 0 < norm5Sq (wrapPi x) - t →
        ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => v p.1 p.2) (x, t)) ∧
      (∀ x t, 0 < norm5Sq (wrapPi x) - t →
        ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => B p.1 p.2) (x, t)) ∧
      (∀ x t, -1 ≤ t → t < 0 →
        (norm5Sq (wrapPi x) ≤ 1 / 3 ∨ 9 / 16 ≤ norm5Sq (wrapPi x)) →
        B x t = fluxOf F₀ (spatialGradAt (fun y => v y t) x)) ∧
      (∀ x t, t < 0 → spatialDivAt (fun y => B y t) x = deriv (fun s => v x s) t) ∧
      (∀ x t (a : Fin 43), v (-x) t a = if a.1 < 15 then -(v x t a) else v x t a) ∧
      (∀ x t, norm5Sq x ≤ 1 / 4 → v x t = U x t) ∧
      (∀ x ∈ torusCell 5, ∀ t a, |v x t a| ≤ |U x t a|) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ torusCell 5, ∀ t ∈ Set.Icc (-1 : ℝ) 0, 1 / 4 ≤ norm5Sq x →
        (∀ a, |v x t a| ≤ C) ∧ ∀ a j, |spatialGradAt (fun y => v y t) x a j| ≤ C) := by
  obtain ⟨χ, hχ⟩ := exists_cutoff
  have hV0 : ∀ x t, 3 / 4 ≤ norm5 x → locV χ U x t = 0 := fun x t h =>
    locV_zero hχ U x t (by linarith)
  have hB0 : ∀ x t, 3 / 4 ≤ norm5 x → locB χ G Tcorr x t = 0 := fun x t h =>
    locB_zero hχ G Tcorr x t (by linarith)
  refine ⟨perExt (locV χ U), perExt (locB χ G Tcorr), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t x k => perExt_shift _ x k t
  · exact fun t x k => perExt_shift _ x k t
  · exact fun x t h => perExt_contDiffAt hV0 x t (locV_contDiffAt hχ hU_smooth h)
  · exact fun x t h => perExt_contDiffAt hB0 x t (locB_contDiffAt hχ hG_smooth hT_smooth h)
  · intro x t ht1 ht0 hreg
    rw [perExt_grad hV0 x t]
    show locB χ G Tcorr (wrapPi x) t = _
    generalize wrapPi x = y at hreg ⊢
    rcases hreg with hin | hout
    · have hlt : norm5Sq y < 9 / 25 := by linarith
      have e1 : spatialGradAt (fun z => locV χ U z t) y = spatialGradAt (fun z => U z t) y :=
        spatialGradAt_congr ((eventually_inner hlt).mono fun z hz => locV_inner hχ U z t hz)
      rw [e1, hF₀_realize y t (by linarith) ht1 ht0, locB_inner hχ G Tcorr y t (norm5_lt hlt)]
    · have hlt : 49 / 100 < norm5Sq y := by linarith
      have e1 : spatialGradAt (fun z => locV χ U z t) y
          = spatialGradAt (fun _ : Fin 5 → ℝ => (0 : Fin 43 → ℝ)) y :=
        spatialGradAt_congr ((eventually_outer hlt).mono fun z hz => locV_zero hχ U z t hz)
      rw [e1, spatialGradAt_zero, hF₀_zero, locB_zero hχ G Tcorr y t (lt_norm5 hlt)]
  · intro x t ht0
    rw [perExt_div hB0 x t]
    show spatialDivAt (fun y => locB χ G Tcorr y t) (wrapPi x)
      = deriv (fun s => locV χ U (wrapPi x) s) t
    generalize wrapPi x = y
    have hnn := norm5Sq_nonneg y
    have hreg : 0 < norm5Sq y - t := by linarith
    have e2 : deriv (fun s => locV χ U y s) t = χ (norm5 y) • deriv (fun s => U y s) t :=
      deriv_fun_const_smul_field (χ (norm5 y)) (fun s => U y s)
    rw [e2]
    rcases hnn.lt_or_eq with hpos | hzero
    · exact hTcorr χ hχ.smooth y t hpos hreg
    · have hlt : norm5Sq y < 9 / 25 := by rw [← hzero]; norm_num
      have e1 : spatialDivAt (fun z => locB χ G Tcorr z t) y
          = spatialDivAt (fun z => (1 / 2 : ℝ) • (rhoVal z t • G (simVec z t))) y :=
        spatialDivAt_congr ((eventually_inner hlt).mono fun z hz => by
          show locB χ G Tcorr z t = (1 / 2 : ℝ) • (rhoVal z t • G (simVec z t))
          rw [locB_inner hχ G Tcorr z t hz, smul_smul]
          congr 1
          ring)
      rw [e1, spatialDivAt_const_smul (1 / 2 : ℝ) (fun z => rhoVal z t • G (simVec z t)) y,
        hdivG y t hreg, smul_smul, hχ.one _ (norm5_lt hlt).le]
      congr 1
      norm_num
  · intro x t a
    rw [perExt_neg hV0 x t]
    show χ (norm5 (-(wrapPi x))) * U (-(wrapPi x)) t a =
      if a.1 < 15 then -(χ (norm5 (wrapPi x)) * U (wrapPi x) t a)
      else χ (norm5 (wrapPi x)) * U (wrapPi x) t a
    rw [norm5_neg, hparity]
    split_ifs <;> ring
  · intro x t hx
    show locV χ U (wrapPi x) t = U x t
    rw [wrapPi_ball hx]
    exact locV_inner hχ U x t (norm5_lt (by linarith))
  · intro x hx t a
    show |locV χ U (wrapPi x) t a| ≤ |U x t a|
    rw [wrapPi_cell hx]
    show |χ (norm5 x) * U x t a| ≤ |U x t a|
    rw [abs_mul, abs_of_nonneg (hχ.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ.le_one _)
  · obtain ⟨C, hC0, hC⟩ := locV_annulus_bound hχ hU_smooth
    refine ⟨C, hC0, fun x hx t ht h4 => ?_⟩
    rw [perExt_grad hV0 x t]
    show (∀ a, |locV χ U (wrapPi x) t a| ≤ C) ∧ _
    rw [wrapPi_cell hx]
    by_cases h9 : norm5Sq x ≤ 9 / 16
    · exact hC x t h4 h9 ht.1 ht.2
    · have hlt : 49 / 100 < norm5Sq x := by linarith [not_le.1 h9]
      have e1 : spatialGradAt (fun z => locV χ U z t) x
          = spatialGradAt (fun _ : Fin 5 → ℝ => (0 : Fin 43 → ℝ)) x :=
        spatialGradAt_congr ((eventually_outer hlt).mono fun z hz => locV_zero hχ U z t hz)
      rw [e1, spatialGradAt_zero, locV_zero hχ U x t (lt_norm5 hlt)]
      constructor
      · intro a
        show |(0 : ℝ)| ≤ C
        rwa [abs_zero]
      · intro a j
        show |(0 : ℝ)| ≤ C
        rwa [abs_zero]
/-! ### Heat modes -/

private noncomputable def hk (α : Fin 30) (i : Fin 5) : ℝ :=
  (heatFreq ⟨α.1 / 2, by omega⟩ i : ℝ)

private noncomputable def hq (α : Fin 30) : ℝ := ∑ i : Fin 5, hk α i ^ 2

private noncomputable def phaseLin (α : Fin 30) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin 5, hk α i * x i
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_add (hk α i) (x i) (y i)
  map_smul' c x := by
    show ∑ i : Fin 5, hk α i * (c * x i) = c * ∑ i : Fin 5, hk α i * x i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm (hk α i) c (x i)

private noncomputable def phaseL (α : Fin 30) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (phaseLin α)

private lemma phaseL_apply (α : Fin 30) (x : Fin 5 → ℝ) :
    phaseL α x = ∑ i : Fin 5, hk α i * x i :=
  congrFun (LinearMap.coe_toContinuousLinearMap' (phaseLin α)) x

private lemma phaseL_single (α : Fin 30) (j : Fin 5) :
    phaseL α (Pi.single j (1 : ℝ)) = hk α j := by
  rw [phaseL_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma hq_nonneg (α : Fin 30) : 0 ≤ hq α :=
  Finset.sum_nonneg fun i _ => sq_nonneg (hk α i)

private lemma heatMode_eq (α : Fin 30) : ∃ θ : ℝ, ∀ x t,
    heatMode α x t = Real.exp (-hq α * t) * Real.cos (phaseL α x - θ) := by
  by_cases h : α.1 % 2 = 0
  · refine ⟨0, fun x t => ?_⟩
    have h1 : heatMode α x t
        = Real.exp (-hq α * t) * Real.cos (∑ i : Fin 5, hk α i * x i) := ite_eq_left h
    rw [h1, phaseL_apply, sub_zero]
  · refine ⟨Real.pi / 2, fun x t => ?_⟩
    have h1 : heatMode α x t
        = Real.exp (-hq α * t) * Real.sin (∑ i : Fin 5, hk α i * x i) := ite_eq_right h
    rw [h1, Real.cos_sub_pi_div_two, phaseL_apply]

private lemma partialX_cos (α : Fin 30) (E θ : ℝ) (j : Fin 5) (x : Fin 5 → ℝ) :
    partialX (fun y => E * Real.cos (phaseL α y - θ)) j x
      = -(E * hk α j) * Real.sin (phaseL α x - θ) := by
  have h : HasFDerivAt (fun y => phaseL α y - θ) (phaseL α) x :=
    (phaseL α).hasFDerivAt.sub_const θ
  have h2 := (h.cos).const_mul E
  unfold partialX
  rw [h2.fderiv]
  show E * (-Real.sin (phaseL α x - θ) * phaseL α (Pi.single j (1 : ℝ))) = _
  rw [phaseL_single]
  ring

private lemma partialX_sin (α : Fin 30) (E θ : ℝ) (j : Fin 5) (x : Fin 5 → ℝ) :
    partialX (fun y => E * Real.sin (phaseL α y - θ)) j x
      = E * hk α j * Real.cos (phaseL α x - θ) := by
  have h : HasFDerivAt (fun y => phaseL α y - θ) (phaseL α) x :=
    (phaseL α).hasFDerivAt.sub_const θ
  have h2 := (h.sin).const_mul E
  unfold partialX
  rw [h2.fderiv]
  show E * (Real.cos (phaseL α x - θ) * phaseL α (Pi.single j (1 : ℝ))) = _
  rw [phaseL_single]
  ring

private lemma heatGradZ_eq {α : Fin 30} {θ : ℝ}
    (hθ : ∀ x t, heatMode α x t = Real.exp (-hq α * t) * Real.cos (phaseL α x - θ))
    (x : Fin 5 → ℝ) (t : ℝ) (j : Fin 5) :
    heatGradZ x t α j = -(Real.exp (-hq α * t) * hk α j) * Real.sin (phaseL α x - θ) := by
  have e : (fun y => heatMode α y t)
      = fun y => Real.exp (-hq α * t) * Real.cos (phaseL α y - θ) := funext fun y => hθ y t
  show partialX (fun y => heatMode α y t) j x = _
  rw [e]
  exact partialX_cos α _ θ j x

private lemma heatMode_smooth (α : Fin 30) :
    ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => heatMode α p.1 p.2) := by
  obtain ⟨θ, hθ⟩ := heatMode_eq α
  have e : (fun p : (Fin 5 → ℝ) × ℝ => heatMode α p.1 p.2)
      = fun p => Real.exp (-hq α * p.2) * Real.cos (phaseL α p.1 - θ) :=
    funext fun p => hθ p.1 p.2
  rw [e]
  have h1 : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => phaseL α p.1 - θ) :=
    ((phaseL α).contDiff.comp contDiff_fst).sub contDiff_const
  have h2 : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => -hq α * p.2) :=
    contDiff_const.mul contDiff_snd
  exact h2.exp.mul h1.cos

private lemma heatGradZ_differentiable (t : ℝ) (α : Fin 30) (j : Fin 5) (x : Fin 5 → ℝ) :
    DifferentiableAt ℝ (fun y => heatGradZ y t α j) x := by
  obtain ⟨θ, hθ⟩ := heatMode_eq α
  have e : (fun y => heatGradZ y t α j)
      = fun y => -(Real.exp (-hq α * t) * hk α j) * Real.sin (phaseL α y - θ) :=
    funext fun y => heatGradZ_eq hθ y t j
  rw [e]
  have h : HasFDerivAt (fun y => phaseL α y - θ) (phaseL α) x :=
    (phaseL α).hasFDerivAt.sub_const θ
  exact ((h.sin).const_mul _).differentiableAt

private lemma heat_equation (α : Fin 30) (x : Fin 5 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => heatMode α x s)
      (∑ j : Fin 5, partialX (fun y => heatGradZ y t α j) j x) t := by
  obtain ⟨θ, hθ⟩ := heatMode_eq α
  have e1 : (fun s => heatMode α x s)
      = fun s => Real.exp (-hq α * s) * Real.cos (phaseL α x - θ) := funext fun s => hθ x s
  have h1 : HasDerivAt (fun s : ℝ => -hq α * s) (-hq α) t := by
    have h0 := (hasDerivAt_id' t).const_mul (-hq α)
    rwa [mul_one] at h0
  have h2 := h1.exp.mul_const (Real.cos (phaseL α x - θ))
  have e2 : ∀ j : Fin 5, partialX (fun y => heatGradZ y t α j) j x
      = hk α j ^ 2 * (-(Real.exp (-hq α * t) * Real.cos (phaseL α x - θ))) := by
    intro j
    have e : (fun y => heatGradZ y t α j)
        = fun y => -(Real.exp (-hq α * t) * hk α j) * Real.sin (phaseL α y - θ) :=
      funext fun y => heatGradZ_eq hθ y t j
    rw [e, partialX_sin]
    ring
  have e3 : ∑ j : Fin 5, partialX (fun y => heatGradZ y t α j) j x
      = Real.exp (-hq α * t) * (-hq α) * Real.cos (phaseL α x - θ) := by
    rw [Finset.sum_congr rfl fun j _ => e2 j, ← Finset.sum_mul]
    show hq α * _ = _
    ring
  rw [e1, e3]
  exact h2

private lemma heatMode_periodic (α : Fin 30) (t : ℝ) :
    IsPeriodic2Pi 5 (fun x => heatMode α x t) := by
  obtain ⟨θ, hθ⟩ := heatMode_eq α
  intro x m
  show heatMode α (fun i => x i + 2 * Real.pi * (m i : ℝ)) t = heatMode α x t
  rw [hθ, hθ]
  have e : phaseL α (fun i => x i + 2 * Real.pi * (m i : ℝ)) - θ
      = (phaseL α x - θ)
        + ((∑ i : Fin 5, heatFreq ⟨α.1 / 2, by omega⟩ i * m i : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [phaseL_apply, phaseL_apply, Int.cast_sum, Finset.sum_mul]
    have e1 : ∀ i : Fin 5, hk α i * (x i + 2 * Real.pi * (m i : ℝ))
        = hk α i * x i
          + ((heatFreq ⟨α.1 / 2, by omega⟩ i * m i : ℤ) : ℝ) * (2 * Real.pi) := by
      intro i
      rw [Int.cast_mul]
      unfold hk
      ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib]
    ring
  rw [e, Real.cos_add_int_mul_two_pi]

private lemma heat_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Fin 30) (x : Fin 5 → ℝ) (t : ℝ), -1 ≤ t →
    |heatMode α x t| ≤ C ∧ ∀ j, |heatGradZ x t α j| ≤ C := by
  have hterm : ∀ β : Fin 30, 0 ≤ Real.exp (hq β) * (1 + ∑ i : Fin 5, |hk β i|) := fun β =>
    mul_nonneg (Real.exp_pos _).le
      (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => abs_nonneg _))
  refine ⟨∑ β : Fin 30, Real.exp (hq β) * (1 + ∑ i : Fin 5, |hk β i|),
    Finset.sum_nonneg fun β _ => hterm β, fun α x t ht => ?_⟩
  obtain ⟨θ, hθ⟩ := heatMode_eq α
  have hle : Real.exp (hq α) * (1 + ∑ i : Fin 5, |hk α i|)
      ≤ ∑ β : Fin 30, Real.exp (hq β) * (1 + ∑ i : Fin 5, |hk β i|) :=
    Finset.single_le_sum (f := fun β : Fin 30 => Real.exp (hq β) * (1 + ∑ i : Fin 5, |hk β i|))
      (fun β _ => hterm β) (Finset.mem_univ α)
  have hE : Real.exp (-hq α * t) ≤ Real.exp (hq α) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (hq_nonneg α) (by linarith : (0 : ℝ) ≤ t + 1)]
  have hE0 := (Real.exp_pos (-hq α * t)).le
  have hS0 : 0 ≤ ∑ i : Fin 5, |hk α i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  constructor
  · refine le_trans ?_ hle
    rw [hθ, abs_mul, abs_of_nonneg hE0]
    exact mul_le_mul hE ((Real.abs_cos_le_one _).trans (by linarith)) (abs_nonneg _)
      (Real.exp_pos _).le
  · intro j
    refine le_trans ?_ hle
    have hj : |hk α j| ≤ ∑ i : Fin 5, |hk α i| :=
      Finset.single_le_sum (f := fun i => |hk α i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    rw [heatGradZ_eq hθ, abs_mul, abs_neg, abs_mul, abs_of_nonneg hE0, mul_assoc]
    refine mul_le_mul hE ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
    have h1 : |hk α j| * |Real.sin (phaseL α x - θ)| ≤ |hk α j| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    linarith

/-! ### Block vectors and matrices -/

private def blk (P : Mat 43 5) (S : Mat 30 5) : Mat 73 5 :=
  fun a j => if h : a.1 < 43 then P ⟨a.1, h⟩ j else S ⟨a.1 - 43, by omega⟩ j

private noncomputable def uSol (v : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)) (K : ℝ)
    (x : Fin 5 → ℝ) (t : ℝ) : Fin 73 → ℝ :=
  fun a => if h : a.1 < 43 then v x t ⟨a.1, h⟩ else K * heatMode ⟨a.1 - 43, by omega⟩ x t

private lemma uSol_inl (v : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)) (K : ℝ)
    (x : Fin 5 → ℝ) (t : ℝ) (a : Fin 43) (h : a.1 < 73) :
    uSol v K x t ⟨a.1, h⟩ = v x t a := by
  have h1 : (⟨a.1, h⟩ : Fin 73).1 < 43 := a.2
  exact dite_eq_left h1

private lemma uSol_inr (v : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)) (K : ℝ)
    (x : Fin 5 → ℝ) (t : ℝ) (a : Fin 30) (h : 43 + a.1 < 73) :
    uSol v K x t ⟨43 + a.1, h⟩ = K * heatMode a x t := by
  have hn : ¬ ((⟨43 + a.1, h⟩ : Fin 73).1 < 43) := by
    show ¬ (43 + a.1 < 43)
    omega
  have e : (⟨43 + a.1 - 43, by omega⟩ : Fin 30) = a := Fin.ext (by
    show 43 + a.1 - 43 = a.1
    omega)
  have h1 : uSol v K x t ⟨43 + a.1, h⟩
      = K * heatMode (⟨43 + a.1 - 43, by omega⟩ : Fin 30) x t := dite_eq_right hn
  rw [h1, e]

private lemma uSol_contDiffAt {v : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)} (K : ℝ)
    (p : (Fin 5 → ℝ) × ℝ)
    (hv : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => v p.1 p.2) p) :
    ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => uSol v K p.1 p.2) p := by
  refine contDiffAt_pi.2 fun a => ?_
  show ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => uSol v K p.1 p.2 a) p
  by_cases h : a.1 < 43
  · have e : (fun p : (Fin 5 → ℝ) × ℝ => uSol v K p.1 p.2 a)
        = fun p => v p.1 p.2 ⟨a.1, h⟩ := funext fun p => dite_eq_left h
    rw [e]
    exact contDiffAt_pi.1 hv ⟨a.1, h⟩
  · have e : (fun p : (Fin 5 → ℝ) × ℝ => uSol v K p.1 p.2 a)
        = fun p => K * heatMode ⟨a.1 - 43, by omega⟩ p.1 p.2 := funext fun p => dite_eq_right h
    rw [e]
    exact (contDiff_const.mul (heatMode_smooth _)).contDiffAt

private lemma uSol_periodic {v : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)} (K : ℝ) (t : ℝ)
    (hv : IsPeriodic2Pi 5 (fun x => v x t)) : IsPeriodic2Pi 5 (fun x => uSol v K x t) := by
  intro x k
  have h1 : v (fun i => x i + 2 * Real.pi * (k i : ℝ)) t = v x t := hv x k
  funext a
  show uSol v K (fun i => x i + 2 * Real.pi * (k i : ℝ)) t a = uSol v K x t a
  have h2 : ∀ α : Fin 30, heatMode α (fun i => x i + 2 * Real.pi * (k i : ℝ)) t
      = heatMode α x t := fun α => heatMode_periodic α t x k
  unfold uSol
  rw [h1]
  simp only [h2]

private lemma uSol_grad (v : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)) (K : ℝ)
    (x : Fin 5 → ℝ) (t : ℝ) :
    spatialGradAt (fun y => uSol v K y t) x
      = blk (spatialGradAt (fun y => v y t) x) (K • heatGradZ x t) := by
  funext a j
  show partialX (fun y => uSol v K y t a) j x = _
  by_cases h : a.1 < 43
  · have e : (fun y => uSol v K y t a) = fun y => v y t ⟨a.1, h⟩ := funext fun y => dite_eq_left h
    have e2 : blk (spatialGradAt (fun y => v y t) x) (K • heatGradZ x t) a j
        = spatialGradAt (fun y => v y t) x ⟨a.1, h⟩ j := dite_eq_left h
    rw [e, e2]
    rfl
  · have e : (fun y => uSol v K y t a)
        = fun y => K * heatMode ⟨a.1 - 43, by omega⟩ y t := funext fun y => dite_eq_right h
    have e2 : blk (spatialGradAt (fun y => v y t) x) (K • heatGradZ x t) a j
        = (K • heatGradZ x t) ⟨a.1 - 43, by omega⟩ j := dite_eq_right h
    rw [e, e2, partialX_const_mul]
    rfl

/-- The block system solves the PDE once its flux has the block form of the blueprint. -/
private lemma uSol_pde {v : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)}
    {B : (Fin 5 → ℝ) → ℝ → Mat 43 5} {H : (Fin 5 → ℝ) × ℝ → Mat 30 5} (K : ℝ)
    (x : Fin 5 → ℝ) (t : ℝ)
    (hv : DifferentiableAt ℝ (fun s => v x s) t)
    (hdiv : spatialDivAt (fun y => B y t) x = deriv (fun s => v x s) t)
    (hH : ContDiff ℝ ∞ H)
    (hHdiv : spatialDivAt (fun y => H (y, t)) x = 0) :
    deriv (fun s => uSol v K x s) t =
      spatialDivAt (fun y => blk (B y t) (K • heatGradZ y t + K⁻¹ • H (y, t))) x := by
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun a => ?_)
  show HasDerivAt (fun s => uSol v K x s a)
    (spatialDivAt (fun y => blk (B y t) (K • heatGradZ y t + K⁻¹ • H (y, t))) x a) t
  by_cases h : a.1 < 43
  · have e : (fun s => uSol v K x s a) = fun s => v x s ⟨a.1, h⟩ := funext fun s => dite_eq_left h
    have e2 : spatialDivAt (fun y => blk (B y t) (K • heatGradZ y t + K⁻¹ • H (y, t))) x a
        = spatialDivAt (fun y => B y t) x ⟨a.1, h⟩ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have e3 : (fun y => blk (B y t) (K • heatGradZ y t + K⁻¹ • H (y, t)) a j)
          = fun y => B y t ⟨a.1, h⟩ j := funext fun y => dite_eq_left h
      exact congrArg (fun q => partialX q j x) e3
    rw [e, e2, hdiv]
    exact hasDerivAt_pi.1 hv.hasDerivAt ⟨a.1, h⟩
  · have hlt : a.1 - 43 < 30 := by omega
    have e : (fun s => uSol v K x s a) = fun s => K * heatMode ⟨a.1 - 43, hlt⟩ x s :=
      funext fun s => dite_eq_right h
    have hH1 : ∀ j : Fin 5, DifferentiableAt ℝ (fun y => H (y, t) ⟨a.1 - 43, hlt⟩ j) x := by
      intro j
      have h1 : ContDiff ℝ ∞ (fun y : Fin 5 → ℝ => H (y, t)) :=
        hH.comp (contDiff_id.prodMk contDiff_const)
      have h2 := contDiff_pi.1 (contDiff_pi.1 h1 ⟨a.1 - 43, hlt⟩) j
      exact h2.contDiffAt.differentiableAt infty_ne_zero'
    have hH2 : ∑ j : Fin 5, partialX (fun y => H (y, t) ⟨a.1 - 43, hlt⟩ j) j x = 0 :=
      congrFun hHdiv ⟨a.1 - 43, hlt⟩
    have e2 : spatialDivAt (fun y => blk (B y t) (K • heatGradZ y t + K⁻¹ • H (y, t))) x a
        = K * ∑ j : Fin 5, partialX (fun y => heatGradZ y t ⟨a.1 - 43, hlt⟩ j) j x := by
      have e3 : ∀ j : Fin 5,
          partialX (fun y => blk (B y t) (K • heatGradZ y t + K⁻¹ • H (y, t)) a j) j x
          = K * partialX (fun y => heatGradZ y t ⟨a.1 - 43, hlt⟩ j) j x
            + K⁻¹ * partialX (fun y => H (y, t) ⟨a.1 - 43, hlt⟩ j) j x := by
        intro j
        have e4 : (fun y => blk (B y t) (K • heatGradZ y t + K⁻¹ • H (y, t)) a j)
            = fun y => K * heatGradZ y t ⟨a.1 - 43, hlt⟩ j
              + K⁻¹ * H (y, t) ⟨a.1 - 43, hlt⟩ j := funext fun y => dite_eq_right h
        rw [e4, partialX_add ((heatGradZ_differentiable t _ j x).const_mul K)
          ((hH1 j).const_mul K⁻¹) j, partialX_const_mul, partialX_const_mul]
      show ∑ j : Fin 5,
        partialX (fun y => blk (B y t) (K • heatGradZ y t + K⁻¹ • H (y, t)) a j) j x = _
      rw [Finset.sum_congr rfl fun j _ => e3 j, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hH2, mul_zero, add_zero]
    rw [e, e2]
    exact (heat_equation ⟨a.1 - 43, hlt⟩ x t).const_mul K

/-! ### The two open points: extensions `b₀, c₀` and the enlarged convex density -/

/-! ### The Frobenius form as a continuous bilinear map -/

private noncomputable def entL {m n : ℕ} (a : Fin m) (j : Fin n) : Mat m n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) a)

private lemma entL_apply {m n : ℕ} (a : Fin m) (j : Fin n) (A : Mat m n) :
    entL a j A = A a j := rfl

private noncomputable def frobB {m n : ℕ} : Mat m n →L[ℝ] Mat m n →L[ℝ] ℝ :=
  ∑ a : Fin m, ∑ j : Fin n, (entL a j).smulRight (entL a j)

private lemma frobB_apply {m n : ℕ} (A B : Mat m n) : frobB A B = frobInner A B := by
  simp [frobB, frobInner, entL_apply]

private lemma frobInner_comm {m n : ℕ} (A B : Mat m n) : frobInner A B = frobInner B A :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => mul_comm (A a j) (B a j)

private lemma frob_zero_left {m n : ℕ} (A : Mat m n) : frobInner 0 A = 0 := by
  rw [← frobB_apply]
  simp

private lemma frob_zero_right {m n : ℕ} (A : Mat m n) : frobInner A 0 = 0 := by
  rw [← frobB_apply]
  simp

private lemma frob_smul_right {m n : ℕ} (c : ℝ) (A B : Mat m n) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [← frobB_apply, ← frobB_apply, map_smul, smul_eq_mul]

private lemma frob_smul_left {m n : ℕ} (c : ℝ) (A B : Mat m n) :
    frobInner (c • A) B = c * frobInner A B := by
  rw [frobInner_comm, frob_smul_right, frobInner_comm]

private lemma frob_sub_right {m n : ℕ} (A B C : Mat m n) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  rw [← frobB_apply, ← frobB_apply, ← frobB_apply, map_sub]

private lemma frob_sub_left {m n : ℕ} (A B C : Mat m n) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  rw [frobInner_comm, frob_sub_right, frobInner_comm C A, frobInner_comm C B]

private lemma frob_single {m n : ℕ} (X : Mat m n) (a : Fin m) (j : Fin n) :
    frobInner X (Pi.single a (Pi.single j (1 : ℝ))) = X a j := by
  have h1 : ∑ i : Fin n, X a i * (Pi.single j (1 : ℝ) : Fin n → ℝ) i = X a j := by
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, mul_one]
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  unfold frobInner
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
    exact h1
  · intro b _ hb
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.single_eq_of_ne hb]
    exact mul_zero _
  · intro h
    exact absurd (Finset.mem_univ a) h

private lemma frob_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    {f g : E → Mat m n} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => frobInner (f y) (g y)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => (frobB (f y) : Mat m n →L[ℝ] ℝ)) x :=
    ContDiffAt.comp (g := fun A : Mat m n => (frobB A : Mat m n →L[ℝ] ℝ)) (f := f) x
      (frobB : Mat m n →L[ℝ] Mat m n →L[ℝ] ℝ).contDiff.contDiffAt hf
  have h2 := h1.clm_apply hg
  have e : (fun y => frobInner (f y) (g y)) = fun y => frobB (f y) (g y) :=
    funext fun y => (frobB_apply _ _).symm
  rw [e]
  exact h2

private lemma frob_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    {f g : E → Mat m n} {f' g' : E →L[ℝ] Mat m n} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    ∃ D : E →L[ℝ] ℝ, HasFDerivAt (fun y => frobInner (f y) (g y)) D x ∧
      ∀ w, D w = frobInner (f x) (g' w) + frobInner (f' w) (g x) := by
  have e : (fun y => frobInner (f y) (g y)) = fun y => frobB (f y) (g y) :=
    funext fun y => (frobB_apply _ _).symm
  rw [e]
  refine ⟨_, (frobB : Mat m n →L[ℝ] Mat m n →L[ℝ] ℝ).hasFDerivAt_of_bilinear hf hg,
    fun w => ?_⟩
  rw [← frobB_apply, ← frobB_apply]
  rfl

private lemma frobNormSq_nonneg {m n : ℕ} (V : Mat m n) : 0 ≤ frobNormSq V := by
  have h : 0 ≤ ∑ a : Fin m, ∑ j : Fin n, V a j * V a j :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (V a j)
  exact h

private lemma frobB_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    (A : Mat m n) (T : E →L[ℝ] Mat m n) (w : E) :
    ((frobB A).comp T) w = frobInner A (T w) := by
  have h : ((frobB A).comp T) w = frobB A (T w) := rfl
  rw [h, frobB_apply]

private lemma add_frobB_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    (L : E →L[ℝ] ℝ) (A : Mat m n) (T : E →L[ℝ] Mat m n) (w : E) :
    L w + frobInner (T w) A = (L + (frobB A).comp T) w := by
  have h : (L + (frobB A).comp T) w = L w + ((frobB A).comp T) w := rfl
  rw [h, frobB_comp, frobInner_comm]

private lemma sum4_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f₃ f₄ : E → ℝ} {d₁ d₂ d₃ d₄ : E →L[ℝ] ℝ} {x : E} (R : ℝ)
    (h₁ : HasFDerivAt f₁ d₁ x) (h₂ : HasFDerivAt f₂ d₂ x)
    (h₃ : HasFDerivAt f₃ d₃ x) (h₄ : HasFDerivAt f₄ d₄ x) :
    HasFDerivAt (fun M => (f₁ M + f₂ M) + (R * f₃ M + f₄ M))
      ((d₁ + d₂) + (R • d₃ + d₄)) x :=
  (h₁.fun_add h₂).fun_add ((h₃.const_mul R).fun_add h₄)

private lemma sum4_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d₁ d₂ d₃ d₄ : E →L[ℝ] ℝ) (R : ℝ) (w : E) :
    ((d₁ + d₂) + (R • d₃ + d₄)) w = (d₁ w + d₂ w) + (R * d₃ w + d₄ w) := rfl

private lemma norm_le_sqrt_frob {m n : ℕ} (V : Mat m n) : ‖V‖ ≤ Real.sqrt (frobNormSq V) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  have h1 : V a j * V a j ≤ ∑ i : Fin n, V a i * V a i :=
    Finset.single_le_sum (f := fun i => V a i * V a i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  have h2 : ∑ i : Fin n, V a i * V a i ≤ ∑ b : Fin m, ∑ i : Fin n, V b i * V b i :=
    Finset.single_le_sum (f := fun b => ∑ i : Fin n, V b i * V b i)
      (fun b _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Finset.mem_univ a)
  have h3 : ∑ b : Fin m, ∑ i : Fin n, V b i * V b i = frobNormSq V := rfl
  rw [pow_two]
  linarith

private lemma norm_mul_self_le_frob {m n : ℕ} (V : Mat m n) : ‖V‖ * ‖V‖ ≤ frobNormSq V := by
  have h := mul_self_le_mul_self (norm_nonneg V) (norm_le_sqrt_frob V)
  rwa [Real.mul_self_sqrt (frobNormSq_nonneg V)] at h

/-! ### Second derivatives on the diagonal -/

private lemma nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := mod_cast le_top

private lemma two_le_infty : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞ := nat_le_infty 2

private lemma hess_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x W, |iteratedFDeriv ℝ 2 g x ![W, W]| ≤ C * (‖W‖ * ‖W‖) := by
  have h1 : HasCompactSupport (iteratedFDeriv ℝ 2 g) :=
    HasCompactSupport.iteratedFDeriv (𝕜 := ℝ) hs 2
  obtain ⟨C, hC⟩ := h1.exists_bound_of_continuous
    (ContDiff.continuous_iteratedFDeriv two_le_infty hg)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun x W => ?_⟩
  have h2 := (iteratedFDeriv ℝ 2 g x).le_opNorm ![W, W]
  have h3 : ∏ i : Fin 2, ‖(![W, W] : Fin 2 → E) i‖ = ‖W‖ * ‖W‖ := by
    simp [Fin.prod_univ_two]
  rw [h3, Real.norm_eq_abs] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (hC x) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

private lemma hess_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (T : E →L[ℝ] E') {g : E' → ℝ}
    (hg : ContDiff ℝ ∞ g) (x V : E) :
    iteratedFDeriv ℝ 2 (fun z => g (T z)) x ![V, V]
      = iteratedFDeriv ℝ 2 g (T x) ![T V, T V] := by
  have h : iteratedFDeriv ℝ 2 (fun z => g (T z)) x
      = (iteratedFDeriv ℝ 2 g (T x)).compContinuousLinearMap fun _ => T :=
    T.iteratedFDeriv_comp_right hg x two_le_infty
  have h3 : (fun i => T ((![V, V] : Fin 2 → E) i)) = ![T V, T V] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact congrArg (fun m : Fin 2 → E' => iteratedFDeriv ℝ 2 g (T x) m) h3

private lemma hess_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x V : E) :
    iteratedFDeriv ℝ 2 (fun z => f z + g z) x ![V, V]
      = iteratedFDeriv ℝ 2 f x ![V, V] + iteratedFDeriv ℝ 2 g x ![V, V] := by
  have h : iteratedFDeriv ℝ 2 (fun z => f z + g z) x
      = iteratedFDeriv ℝ 2 f x + iteratedFDeriv ℝ 2 g x :=
    iteratedFDeriv_add_apply (hf.of_le two_le_infty).contDiffAt
      (hg.of_le two_le_infty).contDiffAt
  exact congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ => M ![V, V]) h

private lemma hess_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (c : ℝ) (x V : E) :
    iteratedFDeriv ℝ 2 (fun z => c * g z) x ![V, V] = c * iteratedFDeriv ℝ 2 g x ![V, V] := by
  have h : iteratedFDeriv ℝ 2 (fun z => c * g z) x = c • iteratedFDeriv ℝ 2 g x :=
    iteratedFDeriv_const_smul_apply' (a := c) (hg.of_le two_le_infty).contDiffAt
  exact congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ => M ![V, V]) h

private lemma quad_hasFDerivAt {m n : ℕ} (S : Mat m n) :
    HasFDerivAt (fun S : Mat m n => 1 / 2 * frobNormSq S) (frobB S) S := by
  obtain ⟨D, hD, hDw⟩ := frob_hasFDerivAt (hasFDerivAt_id S) (hasFDerivAt_id S)
  have e : (1 / 2 : ℝ) • D = frobB S := by
    refine ContinuousLinearMap.ext fun w => ?_
    have h1 : D w = frobInner S w + frobInner w S := hDw w
    show (1 / 2 : ℝ) * D w = frobB S w
    rw [h1, frobB_apply, frobInner_comm w S]
    ring
  rw [← e]
  exact hD.const_mul (1 / 2 : ℝ)

private lemma quad_contDiff {m n : ℕ} :
    ContDiff ℝ ∞ (fun S : Mat m n => 1 / 2 * frobNormSq S) := by
  have h : ContDiff ℝ ∞ (fun S : Mat m n => frobNormSq S) :=
    contDiff_iff_contDiffAt.2 fun S => frob_contDiffAt contDiffAt_id contDiffAt_id
  exact contDiff_const.mul h

private lemma hess_quad {m n : ℕ} (x V : Mat m n) :
    iteratedFDeriv ℝ 2 (fun S : Mat m n => 1 / 2 * frobNormSq S) x ![V, V] = frobNormSq V := by
  have h : fderiv ℝ (fun S : Mat m n => 1 / 2 * frobNormSq S)
      = fun S => (frobB S : Mat m n →L[ℝ] ℝ) := funext fun S => (quad_hasFDerivAt S).fderiv
  have h2 : fderiv ℝ (fun S : Mat m n => (frobB S : Mat m n →L[ℝ] ℝ)) x = frobB :=
    (frobB : Mat m n →L[ℝ] Mat m n →L[ℝ] ℝ).hasFDerivAt.fderiv
  rw [iteratedFDeriv_two_apply, h, h2]
  exact frobB_apply V V

/-! ### The two blocks as linear maps -/

private noncomputable def topL : Mat 73 5 →L[ℝ] Mat 43 5 :=
  ContinuousLinearMap.pi fun a : Fin 43 =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 73 => Fin 5 → ℝ) ⟨a.1, by omega⟩

private noncomputable def botL : Mat 73 5 →L[ℝ] Mat 30 5 :=
  ContinuousLinearMap.pi fun a : Fin 30 =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 73 => Fin 5 → ℝ) ⟨43 + a.1, by omega⟩

private lemma topL_apply (M : Mat 73 5) (a : Fin 43) : topL M a = M ⟨a.1, by omega⟩ := rfl

private lemma botL_apply (M : Mat 73 5) (a : Fin 30) : botL M a = M ⟨43 + a.1, by omega⟩ := rfl

private lemma topL_blk (P : Mat 43 5) (S : Mat 30 5) : topL (blk P S) = P := by
  funext a j
  rw [topL_apply]
  have h1 : (⟨a.1, by omega⟩ : Fin 73).1 < 43 := a.2
  exact dite_eq_left h1

private lemma botL_blk (P : Mat 43 5) (S : Mat 30 5) : botL (blk P S) = S := by
  funext a j
  rw [botL_apply]
  have hn : ¬ ((⟨43 + a.1, by omega⟩ : Fin 73).1 < 43) := by
    show ¬ (43 + a.1 < 43)
    omega
  have e : (⟨43 + a.1 - 43, by omega⟩ : Fin 30) = a := Fin.ext (by
    show 43 + a.1 - 43 = a.1
    omega)
  have h1 : blk P S ⟨43 + a.1, by omega⟩ j = S ⟨43 + a.1 - 43, by omega⟩ j := dite_eq_right hn
  rw [h1, e]

private lemma topL_norm_le (V : Mat 73 5) : ‖topL V‖ ≤ ‖V‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg V)).2 fun a => norm_le_pi_norm V ⟨a.1, by omega⟩

private lemma botL_norm_le (V : Mat 73 5) : ‖botL V‖ ≤ ‖V‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg V)).2 fun a => norm_le_pi_norm V ⟨43 + a.1, by omega⟩

private lemma frob_split (V : Mat 73 5) :
    frobNormSq V = frobNormSq (topL V) + frobNormSq (botL V) :=
  Fin.sum_univ_add (a := 43) (b := 30) (fun a : Fin (43 + 30) => ∑ j : Fin 5, V a j * V a j)

private lemma topL_single_lt (a : Fin 73) (h : a.1 < 43) (w : Fin 5 → ℝ) :
    topL (Pi.single a w) = Pi.single (⟨a.1, h⟩ : Fin 43) w := by
  funext b
  rw [topL_apply, Pi.single_apply, Pi.single_apply]
  refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
  · have e1 : b.1 = a.1 := congrArg Fin.val e
    exact Fin.ext e1
  · have e1 : b.1 = a.1 := congrArg Fin.val e
    exact Fin.ext e1

private lemma topL_single_ge (a : Fin 73) (h : ¬ a.1 < 43) (w : Fin 5 → ℝ) :
    topL (Pi.single a w) = 0 := by
  funext b
  rw [topL_apply, Pi.single_apply]
  refine ite_eq_right fun e => h ?_
  have e1 : b.1 = a.1 := congrArg Fin.val e
  rw [← e1]
  exact b.2

private lemma botL_single_lt (a : Fin 73) (h : a.1 < 43) (w : Fin 5 → ℝ) :
    botL (Pi.single a w) = 0 := by
  funext b
  rw [botL_apply, Pi.single_apply]
  refine ite_eq_right fun e => ?_
  have e1 : 43 + b.1 = a.1 := congrArg Fin.val e
  omega

private lemma botL_single_ge (a : Fin 73) (h : ¬ a.1 < 43) (w : Fin 5 → ℝ) :
    botL (Pi.single a w) = Pi.single (⟨a.1 - 43, by omega⟩ : Fin 30) w := by
  funext b
  rw [botL_apply, Pi.single_apply, Pi.single_apply]
  refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
  · have e1 : 43 + b.1 = a.1 := congrArg Fin.val e
    refine Fin.ext ?_
    show b.1 = a.1 - 43
    omega
  · have e1 : b.1 = a.1 - 43 := congrArg Fin.val e
    refine Fin.ext ?_
    show 43 + b.1 = a.1
    omega

/-! ### Periodicity of derivatives -/

private lemma per_wrap {E : Type*} {f : (Fin 5 → ℝ) → E} (hf : IsPeriodic2Pi 5 f)
    (x : Fin 5 → ℝ) : f (wrapPi x) = f x := by
  obtain ⟨k, hk⟩ := exists_wrap x
  have h1 := hf (wrapPi x) k
  have h2 : (fun i => wrapPi x i + 2 * Real.pi * (k i : ℝ)) = x := funext hk
  rw [h2] at h1
  exact h1.symm

private lemma grad_periodic {m : ℕ} {f : (Fin 5 → ℝ) → (Fin m → ℝ)} (hf : IsPeriodic2Pi 5 f) :
    IsPeriodic2Pi 5 (fun x => spatialGradAt f x) := by
  intro x k
  funext a j
  have e : (fun y : Fin 5 → ℝ => f (y + fun i => 2 * Real.pi * (k i : ℝ)) a)
      = fun y => f y a := funext fun y => congrFun (hf y k) a
  have h : fderiv ℝ (fun y : Fin 5 → ℝ => f (y + fun i => 2 * Real.pi * (k i : ℝ)) a) x
      = fderiv ℝ (fun y => f y a) (x + fun i => 2 * Real.pi * (k i : ℝ)) :=
    fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => f y a) (x := x)
      (fun i => 2 * Real.pi * (k i : ℝ))
  rw [e] at h
  exact congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ => L (Pi.single j (1 : ℝ))) h.symm

private lemma heatGradZ_periodic (t : ℝ) : IsPeriodic2Pi 5 (fun x => heatGradZ x t) :=
  grad_periodic (f := fun y α => heatMode α y t) fun x k =>
    funext fun α => heatMode_periodic α t x k

private lemma fderiv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 5 → ℝ) × ℝ → E} (hf : ∀ t, IsPeriodic2Pi 5 (fun x => f (x, t))) (t : ℝ) :
    IsPeriodic2Pi 5 (fun x => fderiv ℝ f (x, t)) := by
  intro x k
  have e : (fun p : (Fin 5 → ℝ) × ℝ => f (p + (fun i => 2 * Real.pi * (k i : ℝ), (0 : ℝ))))
      = f := by
    funext p
    have h1 := hf p.2 p.1 k
    have h2 : p + ((fun i => 2 * Real.pi * (k i : ℝ), (0 : ℝ)) : (Fin 5 → ℝ) × ℝ)
        = (fun i => p.1 i + 2 * Real.pi * (k i : ℝ), p.2) :=
      Prod.ext rfl (add_zero p.2)
    rw [h2]
    exact h1
  have h : fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ =>
        f (p + (fun i => 2 * Real.pi * (k i : ℝ), (0 : ℝ)))) (x, t)
      = fderiv ℝ f ((x, t) + (fun i => 2 * Real.pi * (k i : ℝ), (0 : ℝ))) :=
    fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (x, t))
      ((fun i => 2 * Real.pi * (k i : ℝ), (0 : ℝ)) : (Fin 5 → ℝ) × ℝ)
  rw [e] at h
  have h3 : ((x, t) + (fun i => 2 * Real.pi * (k i : ℝ), (0 : ℝ)) : (Fin 5 → ℝ) × ℝ)
      = (fun i => x i + 2 * Real.pi * (k i : ℝ), t) := Prod.ext rfl (add_zero t)
  rw [h3] at h
  exact h.symm

/-! ### Linear algebra: expansion in the standard basis -/

private lemma lin_expand₁ {n : ℕ} (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : Fin n → ℝ) :
    g c = ∑ i : Fin n, g (Pi.single i (1 : ℝ)) * c i := by
  rw [LinearMap.pi_apply_eq_sum_univ g c]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun j : Fin n => if i = j then (1 : ℝ) else 0) = Pi.single i (1 : ℝ) := by
    funext j
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [e, smul_eq_mul, mul_comm]

private lemma lin_expand {m n : ℕ} (l : Mat m n →L[ℝ] ℝ) (V : Mat m n) :
    l V = ∑ α : Fin m, ∑ i : Fin n, l (Pi.single α (Pi.single i (1 : ℝ))) * V α i := by
  have h1 : l V = ∑ α : Fin m, l (Pi.single α (V α)) :=
    (congrArg l (Finset.univ_sum_single V).symm).trans (map_sum l _ _)
  rw [h1]
  refine Finset.sum_congr rfl fun α _ => ?_
  exact lin_expand₁
    ((l : Mat m n →ₗ[ℝ] ℝ).comp (LinearMap.single ℝ (fun _ : Fin m => Fin n → ℝ) α)) (V α)

private lemma clm_ext_dirs {L₁ L₂ : (Fin 5 → ℝ) × ℝ →L[ℝ] ℝ}
    (h1 : ∀ j : Fin 5, L₁ (Pi.single j (1 : ℝ), 0) = L₂ (Pi.single j (1 : ℝ), 0))
    (h2 : L₁ (0, 1) = L₂ (0, 1)) (w : (Fin 5 → ℝ) × ℝ) : L₁ w = L₂ w := by
  have key : ∀ L : (Fin 5 → ℝ) × ℝ →L[ℝ] ℝ,
      L w = (∑ j : Fin 5, L (Pi.single j (1 : ℝ), 0) * w.1 j) + w.2 * L (0, 1) := by
    intro L
    have e1 : w = (w.1, 0) + w.2 • ((0, 1) : (Fin 5 → ℝ) × ℝ) := by
      refine Prod.ext ?_ ?_
      · show w.1 = w.1 + w.2 • (0 : Fin 5 → ℝ)
        rw [smul_zero, add_zero]
      · show w.2 = 0 + w.2 * 1
        rw [zero_add, mul_one]
    have e2 : L (w.1, 0) = ∑ j : Fin 5, L (Pi.single j (1 : ℝ), 0) * w.1 j :=
      lin_expand₁ ((L : (Fin 5 → ℝ) × ℝ →ₗ[ℝ] ℝ).comp (LinearMap.inl ℝ (Fin 5 → ℝ) ℝ)) w.1
    calc L w = L ((w.1, 0) + w.2 • ((0, 1) : (Fin 5 → ℝ) × ℝ)) := congrArg L e1
      _ = L (w.1, 0) + w.2 * L (0, 1) := by rw [L.map_add, L.map_smul, smul_eq_mul]
      _ = _ := by rw [e2]
  rw [key L₁, key L₂, h2]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [h1 j]

/-! ### Joint smoothness of gradients -/

private lemma grad_contDiffAt {m : ℕ} {v : (Fin 5 → ℝ) → ℝ → (Fin m → ℝ)}
    {p : (Fin 5 → ℝ) × ℝ}
    (h : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => v p.1 p.2) p) :
    ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun y => v y p.2) p.1) p := by
  refine contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun j => ?_
  have ha : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => v p.1 p.2 a) p := contDiffAt_pi.1 h a
  have h1 : ContDiffAt ℝ ∞ (fun q : (Fin 5 → ℝ) × ℝ =>
      fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => v p.1 p.2 a) q (Pi.single j (1 : ℝ), (0 : ℝ))) p :=
    (ha.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ q in nhds p,
      ContDiffAt ℝ 1 (fun p : (Fin 5 → ℝ) × ℝ => v p.1 p.2 a) q :=
    (ha.of_le (by exact_mod_cast le_top)).eventually (by simp)
  refine h2.mono fun q hq => ?_
  exact partialX_slice (f := fun y s => v y s a) (x := q.1) (t := q.2)
    (hq.differentiableAt one_ne_zero) j

private lemma heatGradZ_smooth :
    ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => heatGradZ p.1 p.2) :=
  contDiff_iff_contDiffAt.2 fun _ =>
    grad_contDiffAt (v := fun y t α => heatMode α y t)
      (contDiff_pi.2 fun α => heatMode_smooth α).contDiffAt

private lemma entry_fderiv {m n : ℕ} {f : (Fin 5 → ℝ) × ℝ → Mat m n} {p : (Fin 5 → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f p) (α : Fin m) (i : Fin n) (w : (Fin 5 → ℝ) × ℝ) :
    fderiv ℝ (fun q => f q α i) p w = fderiv ℝ f p w α i := by
  have h : HasFDerivAt (fun q => f q α i) ((entL α i).comp (fderiv ℝ f p)) p :=
    HasFDerivAt.comp (g := fun A : Mat m n => entL α i A) (f := f) p (entL α i).hasFDerivAt
      hf.hasFDerivAt
  exact congrArg (fun T : (Fin 5 → ℝ) × ℝ →L[ℝ] ℝ => T w) h.fderiv

private lemma time_slice {f : (Fin 5 → ℝ) × ℝ → ℝ} {x : Fin 5 → ℝ} {t : ℝ}
    (h : DifferentiableAt ℝ f (x, t)) :
    HasDerivAt (fun s => f (x, s)) (fderiv ℝ f (x, t) (0, 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : Fin 5 → ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact HasFDerivAt.comp_hasDerivAt (l := f) (f := fun s : ℝ => (x, s)) t h.hasFDerivAt h1

/-! ### The explicit retraction `Π` onto the heat gradient torus -/

private def rS (i : Fin 5) : Fin 30 := ⟨2 * i.1, by omega⟩
private def rC (i : Fin 5) : Fin 30 := ⟨2 * i.1 + 1, by omega⟩

private lemma freq_S : ∀ i j : Fin 5,
    heatFreq ⟨2 * i.1 / 2, by omega⟩ j = if j = i then 1 else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma freq_C : ∀ i j : Fin 5,
    heatFreq ⟨(2 * i.1 + 1) / 2, by omega⟩ j = if j = i then 1 else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma hk_rS (i j : Fin 5) : hk (rS i) j = if j = i then 1 else 0 := by
  show ((heatFreq ⟨2 * i.1 / 2, by omega⟩ j : ℤ) : ℝ) = _
  rw [freq_S]
  split_ifs <;> simp

private lemma hk_rC (i j : Fin 5) : hk (rC i) j = if j = i then 1 else 0 := by
  show ((heatFreq ⟨(2 * i.1 + 1) / 2, by omega⟩ j : ℤ) : ℝ) = _
  rw [freq_C]
  split_ifs <;> simp

private lemma hq_rS (i : Fin 5) : hq (rS i) = 1 := by simp [hq, hk_rS]
private lemma hq_rC (i : Fin 5) : hq (rC i) = 1 := by simp [hq, hk_rC]

private lemma phase_rS (i : Fin 5) (x : Fin 5 → ℝ) : phaseL (rS i) x = x i := by
  rw [phaseL_apply]
  simp [hk_rS]

private lemma phase_rC (i : Fin 5) (x : Fin 5 → ℝ) : phaseL (rC i) x = x i := by
  rw [phaseL_apply]
  simp [hk_rC]

private lemma Z_rS (x : Fin 5 → ℝ) (t : ℝ) (i : Fin 5) :
    heatGradZ x t (rS i) i = -(Real.exp (-t) * Real.sin (x i)) := by
  have e : (fun y => heatMode (rS i) y t)
      = fun y => Real.exp (-hq (rS i) * t) * Real.cos (phaseL (rS i) y - 0) := by
    funext y
    have h0 : (rS i).1 % 2 = 0 := by
      show 2 * i.1 % 2 = 0
      omega
    have h1 : heatMode (rS i) y t
        = Real.exp (-hq (rS i) * t) * Real.cos (∑ j : Fin 5, hk (rS i) j * y j) := ite_eq_left h0
    rw [h1, phaseL_apply, sub_zero]
  show partialX (fun y => heatMode (rS i) y t) i x = _
  rw [e, partialX_cos, sub_zero, phase_rS, hk_rS, hq_rS, ite_eq_left rfl,
    show -(1 : ℝ) * t = -t by ring]
  ring

private lemma Z_rC (x : Fin 5 → ℝ) (t : ℝ) (i : Fin 5) :
    heatGradZ x t (rC i) i = Real.exp (-t) * Real.cos (x i) := by
  have e : (fun y => heatMode (rC i) y t)
      = fun y => Real.exp (-hq (rC i) * t) * Real.sin (phaseL (rC i) y - 0) := by
    funext y
    have h0 : ¬ (rC i).1 % 2 = 0 := by
      show ¬ (2 * i.1 + 1) % 2 = 0
      omega
    have h1 : heatMode (rC i) y t
        = Real.exp (-hq (rC i) * t) * Real.sin (∑ j : Fin 5, hk (rC i) j * y j) := ite_eq_right h0
    rw [h1, phaseL_apply, sub_zero]
  have h2 : heatGradZ x t (rC i) i
      = Real.exp (-hq (rC i) * t) * hk (rC i) i * Real.cos (phaseL (rC i) x - 0) := by
    show partialX (fun y => heatMode (rC i) y t) i x = _
    rw [e]
    exact partialX_sin (rC i) _ 0 i x
  rw [h2, sub_zero, phase_rC, hk_rC, hq_rC, ite_eq_left rfl, mul_one,
    show -(1 : ℝ) * t = -t by ring]

/-- Squared radius of the `i`-th circle. -/
private noncomputable def radSq (W : Mat 30 5) (i : Fin 5) : ℝ :=
  W (rC i) i ^ 2 + W (rS i) i ^ 2

private noncomputable def PiW (W : Mat 30 5) : (Fin 5 → ℝ) × ℝ :=
  (fun i => Complex.arg ⟨W (rC i) i, -W (rS i) i⟩, -(1 / 2) * Real.log (radSq W 0))

private lemma radSq_Z (x : Fin 5 → ℝ) (t : ℝ) (i : Fin 5) :
    radSq (heatGradZ x t) i = Real.exp (-t) ^ 2 := by
  unfold radSq
  rw [Z_rS, Z_rC]
  linear_combination (Real.exp (-t) ^ 2) * Real.sin_sq_add_cos_sq (x i)

private lemma PiW_Z (x : Fin 5 → ℝ) (t : ℝ) : PiW (heatGradZ x t) = (wrapPi x, t) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · show Complex.arg ⟨heatGradZ x t (rC i) i, -heatGradZ x t (rS i) i⟩ = wrapPi x i
    obtain ⟨k, hk⟩ := exists_wrap x
    have hx : x i = wrapPi x i + (k i : ℝ) * (2 * Real.pi) := by linarith [hk i]
    have hc : Real.cos (x i) = Real.cos (wrapPi x i) :=
      (congrArg Real.cos hx).trans (Real.cos_add_int_mul_two_pi _ _)
    have hs : Real.sin (x i) = Real.sin (wrapPi x i) :=
      (congrArg Real.sin hx).trans (Real.sin_add_int_mul_two_pi _ _)
    rw [Z_rS, Z_rC, hc, hs, neg_neg]
    have hz : (⟨Real.exp (-t) * Real.cos (wrapPi x i), Real.exp (-t) * Real.sin (wrapPi x i)⟩ : ℂ)
        = ((Real.exp (-t) : ℝ) : ℂ) * (Complex.cos ((wrapPi x i : ℝ) : ℂ)
          + Complex.sin ((wrapPi x i : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
    rw [hz]
    exact Complex.arg_mul_cos_add_sin_mul_I (Real.exp_pos _) (wrapPi_bounds x i)
  · show -(1 / 2) * Real.log (radSq (heatGradZ x t) 0) = t
    rw [radSq_Z, Real.log_pow, Real.log_exp]
    push_cast
    ring

private lemma angle_local {u : ℝ} (hu : 0 < Real.cos u) :
    ∃ k : ℤ, u = Real.arctan (Real.tan u) + 2 * Real.pi * (k : ℝ) := by
  have hpi := Real.pi_pos
  obtain ⟨r, k, hr1, hr2, hk⟩ : ∃ (r : ℝ) (k : ℤ), -Real.pi < r ∧ r ≤ Real.pi ∧
      u = r + (k : ℝ) * (2 * Real.pi) := by
    have hmem : toIocMod Real.two_pi_pos (-Real.pi) u
        ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) u
    have h := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) u
    rw [zsmul_eq_mul] at h
    exact ⟨_, _, hmem.1, by linarith [hmem.2], h.symm⟩
  have hcos : Real.cos u = Real.cos r :=
    (congrArg Real.cos hk).trans (Real.cos_add_int_mul_two_pi _ _)
  have hsin : Real.sin u = Real.sin r :=
    (congrArg Real.sin hk).trans (Real.sin_add_int_mul_two_pi _ _)
  have htan : Real.tan u = Real.tan r := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsin, hcos]
  rw [hcos] at hu
  have h1 : r < Real.pi / 2 := by
    by_contra h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h) (by linarith)
    linarith
  have h2 : -(Real.pi / 2) < r := by
    by_contra h
    have h3 := not_lt.1 h
    have h4 := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -r) (by linarith) (by linarith)
    rw [Real.cos_neg] at h4
    linarith
  refine ⟨k, ?_⟩
  rw [htan, Real.arctan_tan h2 h1]
  linarith

private lemma arg_local (c s a : ℝ) (h : 0 < Real.cos a * c + Real.sin a * s) :
    ∃ k : ℤ, Complex.arg ⟨c, s⟩
      = a + Real.arctan ((Real.cos a * s - Real.sin a * c) / (Real.cos a * c + Real.sin a * s))
        + 2 * Real.pi * (k : ℝ) := by
  obtain ⟨r, θ, hr, hc, hs, hθ⟩ : ∃ r θ : ℝ, 0 ≤ r ∧ r * Real.cos θ = c ∧ r * Real.sin θ = s ∧
      Complex.arg ⟨c, s⟩ = θ :=
    ⟨‖(⟨c, s⟩ : ℂ)‖, Complex.arg ⟨c, s⟩, norm_nonneg _, Complex.norm_mul_cos_arg ⟨c, s⟩,
      Complex.norm_mul_sin_arg ⟨c, s⟩, rfl⟩
  have hD : Real.cos a * c + Real.sin a * s = r * Real.cos (θ - a) := by
    rw [Real.cos_sub, ← hc, ← hs]
    ring
  have hN : Real.cos a * s - Real.sin a * c = r * Real.sin (θ - a) := by
    rw [Real.sin_sub, ← hc, ← hs]
    ring
  rw [hD] at h
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact lt_irrefl _ h
  have hrp : 0 < r := lt_of_le_of_ne hr hr0.symm
  have hcp : 0 < Real.cos (θ - a) := (mul_pos_iff_of_pos_left hrp).1 h
  obtain ⟨k, hk⟩ := angle_local hcp
  refine ⟨k, ?_⟩
  rw [hθ, hD, hN, mul_div_mul_left _ _ hr0, ← Real.tan_eq_sin_div_cos]
  linarith

private lemma entry_smooth {m n : ℕ} (a : Fin m) (j : Fin n) :
    ContDiff ℝ ∞ (fun W : Mat m n => W a j) := (entL a j).contDiff

private lemma PiW_local (W₀ : Mat 30 5) (h : ∀ i, 0 < radSq W₀ i) :
    ∃ Ξ : Mat 30 5 → (Fin 5 → ℝ) × ℝ, ContDiffAt ℝ ∞ Ξ W₀ ∧ Ξ W₀ = PiW W₀ ∧
      ∀ᶠ W in nhds W₀, ∃ k : Fin 5 → ℤ,
        PiW W = (fun i => (Ξ W).1 i + 2 * Real.pi * (k i : ℝ), (Ξ W).2) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 5 → ℝ,
      ∀ i, a i = Complex.arg ⟨W₀ (rC i) i, -W₀ (rS i) i⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin 5 → Mat 30 5 → ℝ, ∀ i W,
      D i W = Real.cos (a i) * W (rC i) i + Real.sin (a i) * -W (rS i) i := ⟨_, fun _ _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Fin 5 → Mat 30 5 → ℝ, ∀ i W,
      N i W = Real.cos (a i) * -W (rS i) i - Real.sin (a i) * W (rC i) i := ⟨_, fun _ _ => rfl⟩
  have hDs : ∀ i, ContDiff ℝ ∞ (D i) := fun i => by
    have e : D i = fun W => Real.cos (a i) * W (rC i) i + Real.sin (a i) * -W (rS i) i :=
      funext (hD i)
    rw [e]
    exact (contDiff_const.mul (entry_smooth _ _)).add
      (contDiff_const.mul (entry_smooth _ _).neg)
  have hNs : ∀ i, ContDiff ℝ ∞ (N i) := fun i => by
    have e : N i = fun W => Real.cos (a i) * -W (rS i) i - Real.sin (a i) * W (rC i) i :=
      funext (hN i)
    rw [e]
    exact (contDiff_const.mul (entry_smooth _ _).neg).sub
      (contDiff_const.mul (entry_smooth _ _))
  have hval : ∀ i, 0 < D i W₀ ∧ N i W₀ = 0 := by
    intro i
    obtain ⟨r, hr, hc, hs⟩ : ∃ r : ℝ, 0 ≤ r ∧ r * Real.cos (a i) = W₀ (rC i) i ∧
        r * Real.sin (a i) = -W₀ (rS i) i := by
      refine ⟨‖(⟨W₀ (rC i) i, -W₀ (rS i) i⟩ : ℂ)‖, norm_nonneg _, ?_, ?_⟩
      · rw [ha i]
        exact Complex.norm_mul_cos_arg ⟨W₀ (rC i) i, -W₀ (rS i) i⟩
      · rw [ha i]
        exact Complex.norm_mul_sin_arg ⟨W₀ (rC i) i, -W₀ (rS i) i⟩
    have e1 : D i W₀ = r := by
      rw [hD, ← hc, ← hs]
      linear_combination r * Real.sin_sq_add_cos_sq (a i)
    have e2 : N i W₀ = 0 := by
      rw [hN, ← hc, ← hs]
      ring
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc hs
      have h1 := h i
      unfold radSq at h1
      have h2 : W₀ (rS i) i = 0 := by linarith
      rw [← hc, h2] at h1
      norm_num at h1
    rw [e1]
    exact ⟨lt_of_le_of_ne hr hr0.symm, e2⟩
  have hrad : ContDiff ℝ ∞ (fun W : Mat 30 5 => radSq W 0) :=
    ((entry_smooth (rC 0) (0 : Fin 5)).pow 2).add ((entry_smooth (rS 0) (0 : Fin 5)).pow 2)
  refine ⟨fun W => (fun i => a i + Real.arctan (N i W / D i W), -(1 / 2) * Real.log (radSq W 0)),
    ?_, ?_, ?_⟩
  · refine ContDiffAt.prodMk (contDiffAt_pi.2 fun i => ?_) ?_
    · exact contDiffAt_const.add
        ((ContDiffAt.div (hNs i).contDiffAt (hDs i).contDiffAt (hval i).1.ne').arctan)
    · exact contDiffAt_const.mul (hrad.contDiffAt.log (h 0).ne')
  · refine Prod.ext (funext fun i => ?_) rfl
    show a i + Real.arctan (N i W₀ / D i W₀) = Complex.arg ⟨W₀ (rC i) i, -W₀ (rS i) i⟩
    rw [(hval i).2, zero_div, Real.arctan_zero, add_zero, ha i]
  · have hev : ∀ᶠ W in nhds W₀, ∀ i, 0 < D i W :=
      Filter.eventually_all.2 fun i =>
        (isOpen_lt continuous_const (hDs i).continuous).mem_nhds (hval i).1
    refine hev.mono fun W hW => ?_
    have hk : ∀ i, ∃ k : ℤ, Complex.arg ⟨W (rC i) i, -W (rS i) i⟩
        = a i + Real.arctan (N i W / D i W) + 2 * Real.pi * (k : ℝ) := by
      intro i
      have h1 := hW i
      rw [hD] at h1
      rw [hN, hD]
      exact arg_local _ _ _ h1
    choose k hk using hk
    exact ⟨k, Prod.ext (funext hk) rfl⟩

private lemma lift_local {E : Type*} {f : (Fin 5 → ℝ) × ℝ → E}
    (hf : ∀ t, IsPeriodic2Pi 5 (fun x => f (x, t))) {W₀ : Mat 30 5}
    {Ξ : Mat 30 5 → (Fin 5 → ℝ) × ℝ}
    (h : ∀ᶠ W in nhds W₀, ∃ k : Fin 5 → ℤ,
        PiW W = (fun i => (Ξ W).1 i + 2 * Real.pi * (k i : ℝ), (Ξ W).2)) :
    (fun W => f (PiW W)) =ᶠ[nhds W₀] fun W => f (Ξ W) := by
  refine h.mono fun W hW => ?_
  obtain ⟨k, hk⟩ := hW
  show f (PiW W) = f (Ξ W)
  rw [hk]
  exact hf (Ξ W).2 (Ξ W).1 k

private lemma lift_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 5 → ℝ) × ℝ → E} (hf : ∀ t, IsPeriodic2Pi 5 (fun x => f (x, t)))
    {W₀ : Mat 30 5} (h : ∀ i, 0 < radSq W₀ i) (hs : ContDiffAt ℝ ∞ f (PiW W₀)) :
    ContDiffAt ℝ ∞ (fun W => f (PiW W)) W₀ := by
  obtain ⟨Ξ, h1, h2, h3⟩ := PiW_local W₀ h
  refine ContDiffAt.congr_of_eventuallyEq ?_ (lift_local hf h3)
  rw [← h2] at hs
  exact ContDiffAt.comp (g := f) (f := Ξ) W₀ hs h1

/-! ### Cutoffs on the matrix space -/

private lemma exists_cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (h : K ⊆ Ω) :
    ∃ (η : E → ℝ) (L : Set E), ContDiff ℝ ∞ η ∧ IsCompact L ∧ L ⊆ Ω ∧ (∀ x, x ∉ L → η x = 0) ∧
      ∀ x ∈ K, ∀ᶠ y in nhds x, η y = 1 := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨L₁, h1, h2, h3⟩ := exists_compact_between hK hΩ h
  obtain ⟨L₂, h4, h5, h6⟩ := exists_compact_between h1 hΩ h3
  obtain ⟨η, e1, _, e3, e4⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (isOpen_interior (s := L₂)) h1.isClosed h5
  refine ⟨η, L₂, e1, h4, h6, fun x hx => ?_, fun x hx => ?_⟩
  · by_contra h0
    have h7 : x ∈ Function.support η := h0
    rw [e3] at h7
    exact hx (interior_subset h7)
  · have h7 : ∀ᶠ y in nhds x, y ∈ interior L₁ := isOpen_interior.mem_nhds (h2 hx)
    exact h7.mono fun y hy => (e4 y).1 (interior_subset hy)

private lemma cut_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {η : E → ℝ} {L Ω : Set E} {f : E → F}
    (hη : ContDiff ℝ ∞ η) (hL : IsCompact L) (hLΩ : L ⊆ Ω) (h0 : ∀ x, x ∉ L → η x = 0)
    (hf : ∀ x ∈ Ω, ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ (fun x => η x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ L
  · exact hη.contDiffAt.smul (hf x (hLΩ hx))
  · have hev : (fun x => η x • f x) =ᶠ[nhds x] fun _ => (0 : F) := by
      have h1 : ∀ᶠ y in nhds x, y ∈ Lᶜ := hL.isClosed.isOpen_compl.mem_nhds hx
      refine h1.mono fun y hy => ?_
      show η y • f y = 0
      rw [h0 y hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma cut_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {η : E → ℝ} {L : Set E} {f : E → F}
    (hL : IsCompact L) (h0 : ∀ x, x ∉ L → η x = 0) : HasCompactSupport (fun x => η x • f x) := by
  refine HasCompactSupport.intro hL fun x hx => ?_
  show η x • f x = 0
  rw [h0 x hx, zero_smul]

/-! ### Integration over the cell -/

private lemma cell_meas : MeasurableSet (torusCell 5) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private lemma cell_subset : torusCell 5 ⊆ Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) :=
  fun _ hx => ⟨fun i => (hx i (Set.mem_univ i)).1.le, fun i => (hx i (Set.mem_univ i)).2⟩

private lemma cell_integrable {f : (Fin 5 → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusCell 5) volume :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set cell_subset

private lemma cell_volume_pos : 0 < ∫ _x in torusCell 5, (1 : ℝ) := by
  have hpi := Real.pi_pos
  have h1 : (volume (torusCell 5)).toReal = ∏ _i : Fin 5, (Real.pi - -Real.pi) :=
    Real.volume_pi_Ioc_toReal (a := fun _ : Fin 5 => -Real.pi) (b := fun _ => Real.pi)
      (fun _ => by linarith)
  have h2 : ∫ _x in torusCell 5, (1 : ℝ) = (volume (torusCell 5)).toReal :=
    (setIntegral_const (1 : ℝ)).trans ((smul_eq_mul _ _).trans (mul_one _))
  rw [h2, h1]
  exact Finset.prod_pos fun _ _ => by linarith

private lemma param_hasDerivAt {f : (Fin 5 → ℝ) × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in torusCell 5, f (x, s))
      (∫ x in torusCell 5, fderiv ℝ f (x, t) (0, 1)) t := by
  have hf' : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => fderiv ℝ f p (0, 1)) :=
    (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hsl : ∀ s : ℝ, Continuous (fun x : Fin 5 → ℝ => (x, s)) := fun s =>
    continuous_id.prodMk continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := fun _ : Fin 5 => -Real.pi)
    (b := fun _ => Real.pi)).prod (isCompact_closedBall t 1)).exists_bound_of_continuousOn
      hf'.continuous.continuousOn
  have hint : ∀ s, IntegrableOn (fun x => f (x, s)) (torusCell 5) volume := fun s =>
    cell_integrable (hf.continuous.comp (hsl s))
  have hint' : IntegrableOn (fun x => fderiv ℝ f (x, t) (0, 1)) (torusCell 5) volume :=
    cell_integrable (hf'.continuous.comp (hsl t))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => f (x, s)) (F' := fun s x => fderiv ℝ f (x, s) (0, 1))
    (bound := fun _ => C) (s := Metric.closedBall t 1) (Metric.closedBall_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s => (hint s).aestronglyMeasurable) (hint t)
    hint'.aestronglyMeasurable ?_ (cell_integrable continuous_const) ?_).2
  · exact ae_restrict_of_forall_mem cell_meas fun x hx s hs => hC (x, s) ⟨cell_subset hx, hs⟩
  · exact Filter.Eventually.of_forall fun x s _ =>
      time_slice (hf.contDiffAt.differentiableAt infty_ne_zero')

private lemma param_smooth_nat (n : ℕ) : ∀ f : (Fin 5 → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ f →
    ContDiff ℝ (n : WithTop ℕ∞) (fun s => ∫ x in torusCell 5, f (x, s)) := by
  induction n with
  | zero =>
    intro f hf
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun t => (param_hasDerivAt hf t).continuousAt
  | succ n ih =>
    intro f hf
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (param_hasDerivAt hf t).differentiableAt, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · have e : deriv (fun s => ∫ x in torusCell 5, f (x, s))
          = fun s => ∫ x in torusCell 5, (fun p => fderiv ℝ f p (0, 1)) (x, s) :=
        funext fun t => (param_hasDerivAt hf t).deriv
      rw [e]
      exact ih _ ((hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)

private lemma param_smooth {f : (Fin 5 → ℝ) × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun s => ∫ x in torusCell 5, f (x, s)) :=
  contDiff_infty.2 fun n => param_smooth_nat n f hf

/-! ### The corrector data (blueprint Step 1) -/

/-! ### Integration by parts and parity on the cell -/

private lemma partialX_smooth {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin n) :
    ContDiff ℝ ∞ (fun x => partialX f j x) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private lemma smooth_diffAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Fin n → ℝ) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt infty_ne_zero'

private lemma partialX_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    partialX (fun y => f y * g y) k x = partialX f k x * g x + f x * partialX g k x := by
  have h := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single k (1 : ℝ)))
    (fderiv_fun_mul hf hg)
  have h2 : partialX (fun y => f y * g y) k x
      = f x * partialX g k x + g x * partialX f k x := h
  rw [h2]
  ring

private lemma partialX_sum {m n : ℕ} {f : Fin m → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (f a) x) (k : Fin n) :
    partialX (fun y => ∑ a : Fin m, f a y) k x = ∑ a : Fin m, partialX (f a) k x := by
  have h : fderiv ℝ (fun y => ∑ a : Fin m, f a y) x = ∑ a : Fin m, fderiv ℝ (f a) x :=
    fderiv_fun_sum fun a _ => hf a
  refine (congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single k (1 : ℝ))) h).trans ?_
  show (∑ a : Fin m, fderiv ℝ (f a) x) (Pi.single k (1 : ℝ))
    = ∑ a : Fin m, fderiv ℝ (f a) x (Pi.single k (1 : ℝ))
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : Fin n → ℝ)) _ _

private lemma partialX_neg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin n)
    (y : Fin n → ℝ) : partialX (fun z => f (-z)) j y = -partialX f j (-y) := by
  have h1 : HasFDerivAt (fun z : Fin n → ℝ => -z)
      (-(ContinuousLinearMap.id ℝ (Fin n → ℝ))) y :=
    (-(ContinuousLinearMap.id ℝ (Fin n → ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun z => f (-z))
      ((fderiv ℝ f (-y)).comp (-(ContinuousLinearMap.id ℝ (Fin n → ℝ)))) y :=
    HasFDerivAt.comp (g := f) (f := fun z : Fin n → ℝ => -z) y
      (smooth_diffAt hf (-y)).hasFDerivAt h1
  have h3 : partialX (fun z => f (-z)) j y = fderiv ℝ f (-y) (-(Pi.single j (1 : ℝ))) :=
    congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j (1 : ℝ))) h2.fderiv
  exact h3.trans (map_neg (fderiv ℝ f (-y)) _)

private lemma partialX_symm {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin n)
    (x : Fin n → ℝ) :
    partialX (fun y => partialX f i y) j x = partialX (fun y => partialX f j y) i x := by
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := ∞) le_rfl).contDiffAt.differentiableAt infty_ne_zero').hasFDerivAt
  have key : ∀ u w : Fin n → ℝ,
      fderiv ℝ (fun y => fderiv ℝ f y u) x w = fderiv ℝ (fderiv ℝ f) x w u := by
    intro u w
    have h : HasFDerivAt (fun y => fderiv ℝ f y u)
        ((fderiv ℝ f x).comp (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
          + (fderiv ℝ (fderiv ℝ f) x).flip u) x :=
      hd.clm_apply (hasFDerivAt_const u x)
    rw [h.fderiv]
    simp
  have h2 : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) f x := (contDiff_infty.1 hf 2).contDiffAt
  have hs : IsSymmSndFDerivAt ℝ f x := h2.isSymmSndFDerivAt (by simp)
  exact (key _ _).trans ((hs _ _).trans (key _ _).symm)

private lemma cell_div {n : ℕ} (g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (hg : ∀ k, ContDiff ℝ ∞ (g k)) (hp : ∀ k, IsPeriodic2Pi (n + 1) (g k)) :
    ∫ x in torusCell (n + 1), ∑ k, partialX (g k) k x = 0 := by
  have hle : (fun _ : Fin (n + 1) => -Real.pi) ≤ (fun _ => Real.pi) := by
    intro _
    show -Real.pi ≤ Real.pi
    linarith [Real.pi_pos]
  have hc : Continuous (fun x => ∑ k, fderiv ℝ (g k) x (Pi.single k (1 : ℝ))) :=
    ContDiff.continuous (𝕜 := ℝ) (n := ∞) (ContDiff.sum fun k _ => partialX_smooth (hg k) k)
  have h := integral_divergence_of_hasFDerivAt_off_countable'
    (fun _ : Fin (n + 1) => -Real.pi) (fun _ => Real.pi) hle g (fun k x => fderiv ℝ (g k) x) ∅
    Set.countable_empty (fun k => (hg k).continuous.continuousOn)
    (fun x _ k => (smooth_diffAt (hg k) x).hasFDerivAt)
    (hc.continuousOn.integrableOn_compact isCompact_Icc)
  have hs : torusCell (n + 1) =ᵐ[volume]
      Set.Icc (fun _ : Fin (n + 1) => -Real.pi) (fun _ => Real.pi) := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc (f := fun _ : Fin (n + 1) => -Real.pi)
      (g := fun _ => Real.pi)
  have key : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
      g i (Fin.insertNth (α := fun _ => ℝ) i Real.pi y)
        = g i (Fin.insertNth (α := fun _ => ℝ) i (-Real.pi) y) := by
    intro i y
    have h1 := hp i (Fin.insertNth (α := fun _ => ℝ) i (-Real.pi) y)
      (Pi.single i 1 : Fin (n + 1) → ℤ)
    have h2 : (fun l => (Fin.insertNth (α := fun _ => ℝ) i (-Real.pi) y : Fin (n + 1) → ℝ) l
          + 2 * Real.pi * (((Pi.single i 1 : Fin (n + 1) → ℤ) l : ℤ) : ℝ))
        = Fin.insertNth (α := fun _ => ℝ) i Real.pi y := by
      funext l
      rcases Fin.eq_self_or_eq_succAbove i l with hl | ⟨m, hl⟩
      · rw [hl, Fin.insertNth_apply_same, Fin.insertNth_apply_same, Pi.single_eq_same,
          Int.cast_one]
        ring
      · rw [hl, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
          Pi.single_eq_of_ne (Fin.succAbove_ne i m), Int.cast_zero, mul_zero, add_zero]
    exact (congrArg (g i) h2).symm.trans h1
  refine (setIntegral_congr_set hs).trans (h.trans (Finset.sum_eq_zero fun i _ => ?_))
  exact sub_eq_zero.2 (integral_congr_ae (Filter.Eventually.of_forall fun y => key i y))

private lemma cell_odd {f : (Fin 5 → ℝ) → ℝ} (hf : ∀ x, f (-x) = -f x) :
    ∫ x in torusCell 5, f x = 0 := by
  have hs : torusCell 5 =ᵐ[volume]
      Set.Icc (fun _ : Fin 5 => -Real.pi) (fun _ => Real.pi) := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc (f := fun _ : Fin 5 => -Real.pi) (g := fun _ => Real.pi)
  have hpre : (Neg.neg : (Fin 5 → ℝ) → (Fin 5 → ℝ)) ⁻¹'
      Set.Icc (fun _ : Fin 5 => -Real.pi) (fun _ => Real.pi)
        = Set.Icc (fun _ : Fin 5 => -Real.pi) (fun _ => Real.pi) := by
    refine Set.ext fun x => ⟨fun h => ⟨fun i => ?_, fun i => ?_⟩,
      fun h => ⟨fun i => ?_, fun i => ?_⟩⟩
    · have h2 : -(x i) ≤ Real.pi := h.2 i
      show -Real.pi ≤ x i
      linarith
    · have h1 : -Real.pi ≤ -(x i) := h.1 i
      show x i ≤ Real.pi
      linarith
    · have h2 : x i ≤ Real.pi := h.2 i
      show -Real.pi ≤ -(x i)
      linarith
    · have h1 : -Real.pi ≤ x i := h.1 i
      show -(x i) ≤ Real.pi
      linarith
  have h1 := MeasurePreserving.setIntegral_preimage_emb
    (Measure.measurePreserving_neg (volume : Measure (Fin 5 → ℝ)))
    measurableEmbedding_neg f
    (Set.Icc (fun _ : Fin 5 => -Real.pi) (fun _ => Real.pi))
  rw [hpre] at h1
  have h2 : ∫ x in Set.Icc (fun _ : Fin 5 => -Real.pi) (fun _ => Real.pi), f (-x)
      = -∫ x in Set.Icc (fun _ : Fin 5 => -Real.pi) (fun _ => Real.pi), f x := by
    simp only [hf]
    exact integral_neg _
  have h3 := h2.symm.trans h1
  rw [setIntegral_congr_set hs]
  linarith

private lemma cell_three {f g h : (Fin 5 → ℝ) → ℝ} (cf : Continuous f) (cg : Continuous g)
    (ch : Continuous h) (hf : ∫ x in torusCell 5, f x = 0) (hg : ∫ x in torusCell 5, g x = 0)
    (hh : ∫ x in torusCell 5, h x = 0) :
    ∫ x in torusCell 5, (f x - g x - h x) = 0 := by
  have h1 : ∫ x in torusCell 5, (f x - g x - h x)
      = (∫ x in torusCell 5, (f x - g x)) - ∫ x in torusCell 5, h x :=
    integral_sub (cell_integrable (cf.sub cg)) (cell_integrable ch)
  have h2 : ∫ x in torusCell 5, (f x - g x)
      = (∫ x in torusCell 5, f x) - ∫ x in torusCell 5, g x :=
    integral_sub (cell_integrable cf) (cell_integrable cg)
  rw [h1, h2, hf, hg, hh]
  norm_num

/-- `∫ ∂ⱼΦ = 0` for smooth periodic `Φ`. -/
private lemma cell_partial {Φ : (Fin 5 → ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hp : IsPeriodic2Pi 5 Φ) (j : Fin 5) : ∫ x in torusCell 5, partialX Φ j x = 0 := by
  have h := cell_div (n := 4) (fun k : Fin 5 => if k = j then Φ else fun _ => 0)
    (fun k => by
      show ContDiff ℝ ∞ (if k = j then Φ else fun _ => 0)
      by_cases hk : k = j
      · rw [ite_eq_left hk]
        exact hΦ
      · rw [ite_eq_right hk]
        exact contDiff_const)
    (fun k => by
      show IsPeriodic2Pi 5 (if k = j then Φ else fun _ => 0)
      by_cases hk : k = j
      · rw [ite_eq_left hk]
        exact hp
      · rw [ite_eq_right hk]
        exact fun _ _ => rfl)
  have e : (fun x => partialX Φ j x)
      = fun x => ∑ k : Fin 5, partialX (if k = j then Φ else fun _ => 0) k x := by
    funext x
    symm
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro k _ hk
      rw [ite_eq_right hk]
      exact congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ => L (Pi.single k (1 : ℝ)))
        (hasFDerivAt_const (0 : ℝ) x).fderiv
    · intro h0
      exact absurd (Finset.mem_univ j) h0
  exact (congrArg (fun F : (Fin 5 → ℝ) → ℝ => ∫ x in torusCell 5, F x) e).trans h

private lemma orth_core {m : ℕ} (Bt : (Fin 5 → ℝ) → Mat m 5) (W : Fin m → (Fin 5 → ℝ) → ℝ)
    (Φ : (Fin 5 → ℝ) → ℝ) (j : Fin 5)
    (hB : ∀ a k, ContDiff ℝ ∞ (fun y => Bt y a k)) (hW : ∀ a, ContDiff ℝ ∞ (W a))
    (hΦ : ContDiff ℝ ∞ Φ) (hBp : IsPeriodic2Pi 5 Bt) (hWp : ∀ a, IsPeriodic2Pi 5 (W a))
    (hΦp : IsPeriodic2Pi 5 Φ)
    (hodd : ∀ y, ∑ a : Fin m, (∑ k : Fin 5, partialX (fun z => Bt z a k) k (-y)) * W a (-y)
      = -∑ a : Fin m, (∑ k : Fin 5, partialX (fun z => Bt z a k) k y) * W a y)
    (q : (Fin 5 → ℝ) → ℝ)
    (hq : ∀ x, q x = (∑ a : Fin m, ∑ k : Fin 5, Bt x a k * partialX (W a) k x)
      - partialX Φ j x) :
    ∫ x in torusCell 5, q x = 0 := by
  have hTs : ∀ k : Fin 5, ContDiff ℝ ∞ (fun y => ∑ a : Fin m, Bt y a k * W a y) := fun k =>
    ContDiff.sum fun a _ => (hB a k).mul (hW a)
  have hTp : ∀ k : Fin 5, IsPeriodic2Pi 5 (fun y => ∑ a : Fin m, Bt y a k * W a y) := by
    intro k x n
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := hBp x n
    have h2 := hWp a x n
    rw [h1, h2]
  have p : ∀ x, q x = (∑ k : Fin 5, partialX (fun y => ∑ a : Fin m, Bt y a k * W a y) k x)
      - (∑ a : Fin m, (∑ k : Fin 5, partialX (fun z => Bt z a k) k x) * W a x)
      - partialX Φ j x := by
    intro x
    have e1 : ∀ k : Fin 5, partialX (fun y => ∑ a : Fin m, Bt y a k * W a y) k x
        = ∑ a : Fin m, (partialX (fun z => Bt z a k) k x * W a x
            + Bt x a k * partialX (W a) k x) := by
      intro k
      rw [partialX_sum (f := fun a y => Bt y a k * W a y)
        (fun a => (smooth_diffAt (hB a k) x).mul (smooth_diffAt (hW a) x)) k]
      exact Finset.sum_congr rfl fun a _ =>
        partialX_mul (smooth_diffAt (hB a k) x) (smooth_diffAt (hW a) x) k
    have key : ∑ k : Fin 5, partialX (fun y => ∑ a : Fin m, Bt y a k * W a y) k x
        = (∑ a : Fin m, (∑ k : Fin 5, partialX (fun z => Bt z a k) k x) * W a x)
          + ∑ a : Fin m, ∑ k : Fin 5, Bt x a k * partialX (W a) k x := by
      rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    rw [hq, key]
    ring
  have c1 : Continuous (fun x => ∑ k : Fin 5,
      partialX (fun y => ∑ a : Fin m, Bt y a k * W a y) k x) :=
    ContDiff.continuous (𝕜 := ℝ) (n := ∞) (ContDiff.sum fun k _ => partialX_smooth (hTs k) k)
  have hS : ∀ a : Fin m, ContDiff ℝ ∞ (fun x => ∑ k : Fin 5, partialX (fun z => Bt z a k) k x) :=
    fun a => ContDiff.sum fun k _ => partialX_smooth (hB a k) k
  have c2 : Continuous (fun x =>
      ∑ a : Fin m, (∑ k : Fin 5, partialX (fun z => Bt z a k) k x) * W a x) :=
    ContDiff.continuous (𝕜 := ℝ) (n := ∞) (ContDiff.sum fun a _ => (hS a).mul (hW a))
  refine (congrArg (fun F : (Fin 5 → ℝ) → ℝ => ∫ x in torusCell 5, F x) (funext p)).trans ?_
  exact cell_three c1 c2 (partialX_smooth hΦ j).continuous
    (cell_div (n := 4) (fun (k : Fin 5) y => ∑ a : Fin m, Bt y a k * W a y) hTs hTp)
    (cell_odd hodd) (cell_partial hΦ hΦp j)

private lemma slice_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 5 → ℝ) → ℝ → E} {t : ℝ}
    (h : ∀ x, ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => f p.1 p.2) (x, t)) :
    ContDiff ℝ ∞ (fun y => f y t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h2 : ContDiffAt ℝ ∞ (fun y : Fin 5 → ℝ => (y, t)) x :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  exact ContDiffAt.comp (g := fun p : (Fin 5 → ℝ) × ℝ => f p.1 p.2)
    (f := fun y : Fin 5 → ℝ => (y, t)) x (h x) h2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- Orthogonality of `b = B - DF₀(Dv)` to the translations of `Dv`. Integration by parts
gives `∫ B : D ∂ⱼv = -∫ vₜ · ∂ⱼv = 0` by parity, and `∫ DF₀(Dv) : ∂ⱼDv = ∫ ∂ⱼ(F₀(Dv)) = 0`. -/
private lemma flux_orthogonality
    (F₀ : Mat 43 5 → ℝ) (hF₀ : ContDiff ℝ ∞ F₀)
    (v : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)) (B : (Fin 5 → ℝ) → ℝ → Mat 43 5)
    (hvper : ∀ t, IsPeriodic2Pi 5 (fun x => v x t))
    (hBper : ∀ t, IsPeriodic2Pi 5 (fun x => B x t))
    (hv : ∀ x t, 0 < norm5Sq (wrapPi x) - t →
      ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => v p.1 p.2) (x, t))
    (hB : ∀ x t, 0 < norm5Sq (wrapPi x) - t →
      ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => B p.1 p.2) (x, t))
    (hdiv : ∀ x t, t < 0 → spatialDivAt (fun y => B y t) x = deriv (fun s => v x s) t)
    (hpar : ∀ x t (a : Fin 43), v (-x) t a = if a.1 < 15 then -(v x t a) else v x t a)
    (t : ℝ) (ht : t < 0) (j : Fin 5) :
    ∫ x in torusCell 5, frobInner (B x t - fluxOf F₀ (spatialGradAt (fun y => v y t) x))
      (fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun y => v y p.2) p.1) (x, t)
        (Pi.single j (1 : ℝ), (0 : ℝ))) = 0 := by
  have hr : ∀ x, 0 < norm5Sq (wrapPi x) - t := fun x => by
    have := norm5Sq_nonneg (wrapPi x)
    linarith
  have hVs : ∀ a, ContDiff ℝ ∞ (fun y => v y t a) := fun a =>
    contDiff_pi.1 (slice_smooth (f := v) fun x => hv x t (hr x)) a
  have hBs : ∀ a k, ContDiff ℝ ∞ (fun y => B y t a k) := fun a k =>
    contDiff_pi.1 (contDiff_pi.1 (slice_smooth (f := B) fun x => hB x t (hr x)) a) k
  have hA : ∀ x, ContDiffAt ℝ ∞
      (fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun y => v y p.2) p.1) (x, t) := fun x =>
    grad_contDiffAt (hv x t (hr x))
  have hAs : ContDiff ℝ ∞ (fun y => spatialGradAt (fun z => v z t) y) :=
    slice_smooth (f := fun y s => spatialGradAt (fun z => v z s) y) hA
  have hAp : IsPeriodic2Pi 5 (fun y => spatialGradAt (fun z => v z t) y) :=
    grad_periodic (hvper t)
  have hsign : ∀ a : Fin 43, ∃ c : ℝ, c * c = 1 ∧ ∀ y s, v (-y) s a = c * v y s a := by
    intro a
    by_cases h : a.1 < 15
    · refine ⟨-1, by norm_num, fun y s => ?_⟩
      rw [hpar, ite_eq_left h]
      ring
    · refine ⟨1, by norm_num, fun y s => ?_⟩
      rw [hpar, ite_eq_right h, one_mul]
  have hvt : ∀ y a, ∑ k : Fin 5, partialX (fun z => B z t a k) k y
      = deriv (fun s => v y s a) t := by
    intro y a
    have h1 : ∑ k : Fin 5, partialX (fun z => B z t a k) k y = deriv (fun s => v y s) t a :=
      congrFun (hdiv y t ht) a
    have h2 : deriv (fun s => v y s a) t = deriv (fun s => v y s) t a :=
      (hasDerivAt_pi.1 (differentiableAt_time (hv y t (hr y))).hasDerivAt a).deriv
    exact h1.trans h2.symm
  have hodd : ∀ y, ∑ a : Fin 43, (∑ k : Fin 5, partialX (fun z => B z t a k) k (-y))
        * partialX (fun z => v z t a) j (-y)
      = -∑ a : Fin 43, (∑ k : Fin 5, partialX (fun z => B z t a k) k y)
        * partialX (fun z => v z t a) j y := by
    intro y
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨c, hc1, hc2⟩ := hsign a
    have e1 : deriv (fun s => v (-y) s a) t = c * deriv (fun s => v y s a) t := by
      have e : (fun s => v (-y) s a) = fun s => c * v y s a := funext fun s => hc2 y s
      rw [e]
      exact deriv_const_mul_field c
    have e2 : partialX (fun z => v z t a) j (-y) = -(c * partialX (fun z => v z t a) j y) := by
      have h1 : partialX (fun z => v (-z) t a) j y = -partialX (fun z => v z t a) j (-y) :=
        partialX_neg (hVs a) j y
      have e : (fun z => v (-z) t a) = fun z => c * v z t a := funext fun z => hc2 z t
      rw [e, partialX_const_mul] at h1
      linarith
    rw [hvt (-y) a, hvt y a, e1, e2]
    linear_combination
      (-(deriv (fun s => v y s a) t * partialX (fun z => v z t a) j y)) * hc1
  refine orth_core (fun y => B y t) (fun a y => partialX (fun z => v z t a) j y)
    (fun y => F₀ (spatialGradAt (fun z => v z t) y)) j hBs
    (fun a => partialX_smooth (hVs a) j) (hF₀.comp hAs) (hBper t)
    (fun a x k => congrFun (congrFun (hAp x k) a) j) (fun x k => congrArg F₀ (hAp x k)) hodd _
    fun x => ?_
  have hAd : DifferentiableAt ℝ
      (fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun y => v y p.2) p.1) (x, t) :=
    (hA x).differentiableAt infty_ne_zero'
  have hD : ∀ (a : Fin 43) (k : Fin 5),
      fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun y => v y p.2) p.1) (x, t)
        (Pi.single j (1 : ℝ), (0 : ℝ)) a k
      = partialX (fun y => partialX (fun z => v z t a) j y) k x := by
    intro a k
    have hd : DifferentiableAt ℝ
        (fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun y => v y p.2) p.1 a k) (x, t) :=
      (contDiffAt_pi.1 (contDiffAt_pi.1 (hA x) a) k).differentiableAt infty_ne_zero'
    have s1 := partialX_slice (f := fun y s => spatialGradAt (fun z => v z s) y a k)
      (x := x) (t := t) hd j
    have s2 := entry_fderiv hAd a k (Pi.single j (1 : ℝ), (0 : ℝ))
    have s3 : partialX (fun y => spatialGradAt (fun z => v z t) y a k) j x
        = partialX (fun y => partialX (fun z => v z t a) j y) k x :=
      partialX_symm (hVs a) k j x
    exact (s1.trans s2).symm.trans s3
  have hF : partialX (fun y => F₀ (spatialGradAt (fun z => v z t) y)) j x
      = frobInner (fluxOf F₀ (spatialGradAt (fun y => v y t) x))
        (fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun y => v y p.2) p.1) (x, t)
          (Pi.single j (1 : ℝ), (0 : ℝ))) := by
    have hFd : HasFDerivAt F₀ (fderiv ℝ F₀ (spatialGradAt (fun y => v y t) x))
        (spatialGradAt (fun y => v y t) x) :=
      (hF₀.contDiffAt.differentiableAt infty_ne_zero').hasFDerivAt
    have d : HasFDerivAt
        (fun p : (Fin 5 → ℝ) × ℝ => F₀ (spatialGradAt (fun y => v y p.2) p.1))
        ((fderiv ℝ F₀ (spatialGradAt (fun y => v y t) x)).comp
          (fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun y => v y p.2) p.1) (x, t)))
        (x, t) :=
      HasFDerivAt.comp (g := F₀)
        (f := fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun y => v y p.2) p.1) (x, t)
        hFd hAd.hasFDerivAt
    have s1 := partialX_slice (f := fun y s => F₀ (spatialGradAt (fun z => v z s) y))
      (x := x) (t := t) d.differentiableAt j
    have s2 := congrArg (fun T : (Fin 5 → ℝ) × ℝ →L[ℝ] ℝ =>
      T (Pi.single j (1 : ℝ), (0 : ℝ))) d.fderiv
    exact s1.trans (s2.trans (lin_expand (fderiv ℝ F₀ (spatialGradAt (fun y => v y t) x))
      (fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun y => v y p.2) p.1) (x, t)
        (Pi.single j (1 : ℝ), (0 : ℝ)))))
  refine (frob_sub_left _ _ _).trans ?_
  refine congrArg₂ (fun r s : ℝ => r - s) ?_ hF.symm
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
    congrArg (fun r : ℝ => B x t a k * r) (hD a k)

private lemma flux_smooth {F₀ : Mat 43 5 → ℝ} (hF₀ : ContDiff ℝ ∞ F₀) :
    ContDiff ℝ ∞ (fluxOf F₀) :=
  contDiff_pi.2 fun _ => contDiff_pi.2 fun _ =>
    (hF₀.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private lemma wrap_near {x₀ : Fin 5 → ℝ} (h : norm5Sq (wrapPi x₀) < 1 / 4) :
    ∀ᶠ y in nhds x₀, norm5Sq (wrapPi y) < 1 / 4 := by
  obtain ⟨k, hk⟩ := exists_wrap x₀
  have hc : Continuous (fun y : Fin 5 → ℝ => norm5Sq (y - (x₀ - wrapPi x₀))) :=
    norm5Sq_smooth.continuous.comp (continuous_id.sub continuous_const)
  have h0 : norm5Sq (x₀ - (x₀ - wrapPi x₀)) < 1 / 4 := by
    rw [sub_sub_cancel]
    exact h
  have h1 : ∀ᶠ y in nhds x₀, norm5Sq (y - (x₀ - wrapPi x₀)) < 1 / 4 :=
    (isOpen_lt hc continuous_const).mem_nhds h0
  refine h1.mono fun y hy => ?_
  have e1 : y = fun i => (y - (x₀ - wrapPi x₀)) i + 2 * Real.pi * (k i : ℝ) := by
    funext i
    show y i = y i - (x₀ i - wrapPi x₀ i) + 2 * Real.pi * (k i : ℝ)
    linarith [hk i]
  have e2 : wrapPi y = y - (x₀ - wrapPi x₀) :=
    (congrArg wrapPi e1).trans ((wrapPi_shift _ k).trans (wrapPi_ball hy.le))
  rw [e2]
  exact hy

/-- Periodic spatial cutoff: `0` for `|x| ≤ 1/2`, `1` for `|x|² ≥ 1/3`. -/
private lemma exists_space_cut : ∃ ζ : (Fin 5 → ℝ) → ℝ,
    ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => ζ p.1) ∧ IsPeriodic2Pi 5 ζ ∧
    (∀ x, norm5Sq (wrapPi x) ≤ 1 / 4 → ζ x = 0) ∧
    ∀ x, 1 / 3 ≤ norm5Sq (wrapPi x) → ζ x = 1 := by
  have h0 : ∀ (x : Fin 5 → ℝ) (t : ℝ), 3 / 4 ≤ norm5 x →
      (fun (x : Fin 5 → ℝ) (_ : ℝ) => Real.smoothTransition (4 - 12 * norm5Sq x)) x t = 0 := by
    intro x t hx
    have h1 : (3 / 4 : ℝ) ^ 2 ≤ norm5Sq x := (Real.le_sqrt' (by norm_num)).1 hx
    have h2 : (3 / 4 : ℝ) ^ 2 = 9 / 16 := by norm_num
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hs : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ =>
      Real.smoothTransition (4 - 12 * norm5Sq p.1)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_const.sub (contDiff_const.mul (norm5Sq_smooth.comp contDiff_fst)))
  refine ⟨fun x => 1 - Real.smoothTransition (4 - 12 * norm5Sq (wrapPi x)), ?_, ?_, ?_, ?_⟩
  · refine contDiff_const.sub (contDiff_iff_contDiffAt.2 fun p => ?_)
    exact perExt_contDiffAt h0 p.1 p.2 hs.contDiffAt
  · intro x k
    exact congrArg (fun z => 1 - Real.smoothTransition (4 - 12 * norm5Sq z)) (wrapPi_shift x k)
  · intro x hx
    show 1 - Real.smoothTransition (4 - 12 * norm5Sq (wrapPi x)) = 0
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · intro x hx
    show 1 - Real.smoothTransition (4 - 12 * norm5Sq (wrapPi x)) = 1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- Blueprint Step 1: the globally smooth periodic `b`, the scalar `φ = h - b : A` and the
divergence free `H`, with the compatibility identity `H : ∂Z = ∂φ + ∂b : A` on `[-1, 0)`. -/
private lemma exists_corrector_data
    (F₀ : Mat 43 5 → ℝ) (hF₀ : ContDiff ℝ ∞ F₀)
    (h_aux : ∀ (g : Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ),
      (∀ μ : Fin 6, ContDiff ℝ ∞ (g μ)) →
      (∀ (μ : Fin 6) (t : ℝ), IsPeriodic2Pi 5 (fun x => g μ (x, t))) →
      (∀ (μ : Fin 6) (t : ℝ), ∫ x in torusCell 5, g μ (x, t) = 0) →
      ∃ H : (Fin 5 → ℝ) × ℝ → Mat 30 5,
        ContDiff ℝ ∞ H ∧
        (∀ t : ℝ, IsPeriodic2Pi 5 (fun x => H (x, t))) ∧
        (∀ (x : Fin 5 → ℝ) (t : ℝ), spatialDivAt (fun y => H (y, t)) x = 0) ∧
        (∀ (x : Fin 5 → ℝ) (t : ℝ),
          (∀ j : Fin 5,
            frobInner (H (x, t)) (fun α i => partialX (fun y => heatGradZ y t α i) j x) =
              g ⟨j.1, by omega⟩ (x, t)) ∧
          frobInner (H (x, t)) (fun α i => deriv (fun s => heatGradZ x s α i) t) =
            g ⟨5, by omega⟩ (x, t)))
    (v : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)) (B : (Fin 5 → ℝ) → ℝ → Mat 43 5)
    (hvper : ∀ t, IsPeriodic2Pi 5 (fun x => v x t))
    (hBper : ∀ t, IsPeriodic2Pi 5 (fun x => B x t))
    (hv : ∀ x t, 0 < norm5Sq (wrapPi x) - t →
      ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => v p.1 p.2) (x, t))
    (hB : ∀ x t, 0 < norm5Sq (wrapPi x) - t →
      ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => B p.1 p.2) (x, t))
    (hflux : ∀ x t, -1 ≤ t → t < 0 →
      (norm5Sq (wrapPi x) ≤ 1 / 3 ∨ 9 / 16 ≤ norm5Sq (wrapPi x)) →
      B x t = fluxOf F₀ (spatialGradAt (fun y => v y t) x))
    (hdiv : ∀ x t, t < 0 → spatialDivAt (fun y => B y t) x = deriv (fun s => v x s) t)
    (hpar : ∀ x t (a : Fin 43), v (-x) t a = if a.1 < 15 then -(v x t a) else v x t a) :
    ∃ (b : (Fin 5 → ℝ) × ℝ → Mat 43 5) (φ : (Fin 5 → ℝ) × ℝ → ℝ)
      (H : (Fin 5 → ℝ) × ℝ → Mat 30 5),
      ContDiff ℝ ∞ b ∧ (∀ t, IsPeriodic2Pi 5 (fun x => b (x, t))) ∧
      (∀ x t, norm5Sq (wrapPi x) ≤ 1 / 4 → b (x, t) = 0) ∧
      ContDiff ℝ ∞ φ ∧ (∀ t, IsPeriodic2Pi 5 (fun x => φ (x, t))) ∧
      ContDiff ℝ ∞ H ∧ (∀ t, IsPeriodic2Pi 5 (fun x => H (x, t))) ∧
      (∀ x t, spatialDivAt (fun y => H (y, t)) x = 0) ∧
      ∀ x t, -1 ≤ t → t < 0 →
        b (x, t) = B x t - fluxOf F₀ (spatialGradAt (fun y => v y t) x) ∧
        ∀ w, frobInner (H (x, t))
            (fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => heatGradZ p.1 p.2) (x, t) w)
          = fderiv ℝ φ (x, t) w
            + frobInner (fderiv ℝ b (x, t) w) (spatialGradAt (fun y => v y t) x) := by
  obtain ⟨ζ, hζs, hζp, hζ0, hζ1⟩ := exists_space_cut
  obtain ⟨A, hA⟩ : ∃ A : (Fin 5 → ℝ) × ℝ → Mat 43 5,
      ∀ p, A p = spatialGradAt (fun y => v y p.2) p.1 := ⟨_, fun _ => rfl⟩
  have hAf : A = fun p => spatialGradAt (fun y => v y p.2) p.1 := funext hA
  have hA2 : ∀ x t, A (x, t) = spatialGradAt (fun y => v y t) x := fun x t => hA (x, t)
  have hAs : ∀ p : (Fin 5 → ℝ) × ℝ, 0 < norm5Sq (wrapPi p.1) - p.2 → ContDiffAt ℝ ∞ A p := by
    intro p hp
    rw [hAf]
    exact grad_contDiffAt (hv p.1 p.2 hp)
  have hAp : ∀ t, IsPeriodic2Pi 5 (fun x => A (x, t)) := by
    intro t
    rw [hAf]
    exact grad_periodic (hvper t)
  obtain ⟨τ, hτs, hτ1, hτ0⟩ : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, t ≤ 0 → τ t = 1) ∧
      ∀ t, 1 / 8 ≤ t → τ t = 0 := by
    have h0 : ContDiff ℝ ∞ (fun t : ℝ => 1 - 8 * t) :=
      contDiff_const.sub (contDiff_const.mul contDiff_id)
    exact ⟨fun t => Real.smoothTransition (1 - 8 * t),
      (Real.smoothTransition.contDiff (n := ⊤)).comp h0,
      fun t ht => Real.smoothTransition.one_of_one_le (by linarith),
      fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  obtain ⟨b, hb⟩ : ∃ b : (Fin 5 → ℝ) × ℝ → Mat 43 5,
      ∀ p, b p = (τ p.2 * ζ p.1) • (B p.1 p.2 - fluxOf F₀ (A p)) := ⟨_, fun _ => rfl⟩
  have hbf : b = fun p => (τ p.2 * ζ p.1) • (B p.1 p.2 - fluxOf F₀ (A p)) := funext hb
  have hb2 : ∀ x t, b (x, t) = (τ t * ζ x) • (B x t - fluxOf F₀ (A (x, t))) :=
    fun x t => hb (x, t)
  have hbz : ∀ x t, norm5Sq (wrapPi x) ≤ 1 / 4 → b (x, t) = 0 := by
    intro x t hx
    rw [hb2, hζ0 x hx, mul_zero, zero_smul]
  -- either `b` vanishes near the point or the point is regular
  have hcases : ∀ p : (Fin 5 → ℝ) × ℝ,
      (∀ᶠ q in nhds p, b q = 0) ∨ 0 < norm5Sq (wrapPi p.1) - p.2 := by
    intro p
    by_cases h1 : p.2 < 1 / 4
    · by_cases h2 : norm5Sq (wrapPi p.1) < 1 / 4
      · left
        have h3 : Filter.Tendsto (fun q : (Fin 5 → ℝ) × ℝ => q.1) (nhds p) (nhds p.1) :=
          continuous_fst.tendsto p
        exact (h3.eventually (wrap_near h2)).mono fun q hq => hbz q.1 q.2 hq.le
      · right
        have := not_lt.1 h2
        linarith
    · left
      have h3 : ∀ᶠ q in nhds p, 1 / 8 < q.2 :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds
          (show (1 / 8 : ℝ) < p.2 by linarith [not_lt.1 h1])
      refine h3.mono fun q hq => ?_
      rw [hb, hτ0 q.2 hq.le, zero_mul, zero_smul]
  have hbs : ContDiff ℝ ∞ b := by
    rw [contDiff_iff_contDiffAt]
    intro p
    rcases hcases p with h | h
    · have hev : b =ᶠ[nhds p] fun _ => (0 : Mat 43 5) := h
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · rw [hbf]
      have h1 : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => τ p.2 * ζ p.1) p :=
        ((hτs.comp contDiff_snd).mul hζs).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => fluxOf F₀ (A p)) p :=
        ContDiffAt.comp (g := fluxOf F₀) (f := A) p (flux_smooth hF₀).contDiffAt (hAs p h)
      exact h1.smul ((hB p.1 p.2 h).sub h2)
  have hbp : ∀ t, IsPeriodic2Pi 5 (fun x => b (x, t)) := by
    intro t x k
    have h1 : ζ (fun i => x i + 2 * Real.pi * (k i : ℝ)) = ζ x := hζp x k
    have h2 : B (fun i => x i + 2 * Real.pi * (k i : ℝ)) t = B x t := hBper t x k
    have h3 : A (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = A (x, t) := hAp t x k
    show b (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = b (x, t)
    rw [hb2, hb2, h1, h2, h3]
  have hbval : ∀ x t, -1 ≤ t → t < 0 → b (x, t) = B x t - fluxOf F₀ (A (x, t)) := by
    intro x t h1 h2
    rw [hb2]
    by_cases h3 : norm5Sq (wrapPi x) ≤ 1 / 3
    · have h4 : B x t = fluxOf F₀ (A (x, t)) := by
        rw [hA2]
        exact hflux x t h1 h2 (Or.inl h3)
      rw [h4, sub_self, smul_zero]
    · rw [hτ1 t h2.le, hζ1 x (not_le.1 h3).le, one_mul, one_smul]
  -- products with `b` are globally smooth
  have hprod : ∀ X : (Fin 5 → ℝ) × ℝ → Mat 43 5,
      (∀ p : (Fin 5 → ℝ) × ℝ, 0 < norm5Sq (wrapPi p.1) - p.2 → ContDiffAt ℝ ∞ X p) →
      ContDiff ℝ ∞ (fun p => frobInner (b p) (X p)) := by
    intro X hX
    rw [contDiff_iff_contDiffAt]
    intro p
    rcases hcases p with h | h
    · have hev : (fun p => frobInner (b p) (X p)) =ᶠ[nhds p] fun _ => (0 : ℝ) :=
        h.mono fun q hq => by
          show frobInner (b q) (X q) = 0
          rw [hq, frob_zero_left]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact frob_contDiffAt hbs.contDiffAt (hX p h)
  obtain ⟨q, hq⟩ : ∃ q : (Fin 5 → ℝ) × ℝ → (Fin 5 → ℝ) × ℝ → ℝ,
      ∀ w p, q w p = frobInner (b p) (fderiv ℝ A p w) := ⟨_, fun _ _ => rfl⟩
  have hqs : ∀ w, ContDiff ℝ ∞ (q w) := by
    intro w
    have e : q w = fun p => frobInner (b p) (fderiv ℝ A p w) := funext (hq w)
    rw [e]
    exact hprod _ fun p hp =>
      ((hAs p hp).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  have hqp : ∀ w t, IsPeriodic2Pi 5 (fun x => q w (x, t)) := by
    intro w t x k
    have h1 : b (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = b (x, t) := hbp t x k
    have h2 : fderiv ℝ A (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = fderiv ℝ A (x, t) :=
      fderiv_periodic hAp t x k
    show q w (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = q w (x, t)
    rw [hq, hq, h1, h2]
  have hvol := cell_volume_pos
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ * (∫ _x in torusCell 5, (1 : ℝ)) = 1 :=
    ⟨(∫ _x in torusCell 5, (1 : ℝ))⁻¹, inv_mul_cancel₀ hvol.ne'⟩
  obtain ⟨M, hM⟩ : ∃ M : (Fin 5 → ℝ) × ℝ → ℝ → ℝ,
      ∀ w t, M w t = κ * ∫ x in torusCell 5, q w (x, t) := ⟨_, fun _ _ => rfl⟩
  have hMs : ∀ w, ContDiff ℝ ∞ (M w) := by
    intro w
    have e : M w = fun t => κ * ∫ x in torusCell 5, q w (x, t) := funext (hM w)
    rw [e]
    exact contDiff_const.mul (param_smooth (hqs w))
  obtain ⟨dir, hdir5, hdirj⟩ : ∃ dir : Fin 6 → (Fin 5 → ℝ) × ℝ,
      dir ⟨5, by omega⟩ = (0, 1) ∧
      ∀ j : Fin 5, dir ⟨j.1, by omega⟩ = (Pi.single j (1 : ℝ), 0) := by
    refine ⟨fun μ => if h : μ.1 < 5 then (Pi.single (⟨μ.1, h⟩ : Fin 5) (1 : ℝ), 0) else (0, 1),
      dite_eq_right (by norm_num), fun j => ?_⟩
    exact dite_eq_left (show (⟨j.1, by omega⟩ : Fin 6).1 < 5 from j.2)
  obtain ⟨H, hHs, hHp, hHd, hHg⟩ := h_aux (fun μ p => M (dir μ) p.2 - q (dir μ) p)
    (fun μ => ((hMs (dir μ)).comp contDiff_snd).sub (hqs (dir μ)))
    (fun μ t x k => by
      have h1 : q (dir μ) (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = q (dir μ) (x, t) :=
        hqp (dir μ) t x k
      exact congrArg (fun r => M (dir μ) t - r) h1)
    (fun μ t => by
      show ∫ x in torusCell 5, (M (dir μ) t - q (dir μ) (x, t)) = 0
      have i1 : IntegrableOn (fun _ : Fin 5 → ℝ => M (dir μ) t) (torusCell 5) volume :=
        cell_integrable continuous_const
      have i2 : IntegrableOn (fun x : Fin 5 → ℝ => q (dir μ) (x, t)) (torusCell 5) volume :=
        cell_integrable ((hqs (dir μ)).continuous.comp (continuous_id.prodMk continuous_const))
      have h0 : ∫ x in torusCell 5, (M (dir μ) t - q (dir μ) (x, t))
          = (∫ _x in torusCell 5, M (dir μ) t) - ∫ x in torusCell 5, q (dir μ) (x, t) :=
        integral_sub i1 i2
      have h1 : (∫ _x in torusCell 5, M (dir μ) t)
          = M (dir μ) t * ∫ _x in torusCell 5, (1 : ℝ) := by
        rw [← integral_const_mul]
        simp only [mul_one]
      rw [h0, h1, hM]
      linear_combination (∫ x in torusCell 5, q (dir μ) (x, t)) * hκ)
  -- the scalar potential
  obtain ⟨h, hhs, hhd⟩ : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ t, HasDerivAt h (M (0, 1) t) t := by
    have h1 : ∀ t, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, M (0, 1) s) (M (0, 1) t) t := fun t =>
      ((hMs (0, 1)).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
    refine ⟨fun u => ∫ s in (0 : ℝ)..u, M (0, 1) s, contDiff_infty_iff_deriv.2 ⟨fun t =>
      (h1 t).differentiableAt, ?_⟩, h1⟩
    have e : deriv (fun u => ∫ s in (0 : ℝ)..u, M (0, 1) s) = M (0, 1) :=
      funext fun t => (h1 t).deriv
    rw [e]
    exact hMs (0, 1)
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin 5 → ℝ) × ℝ → ℝ,
      ∀ p, φ p = h p.2 - frobInner (b p) (A p) := ⟨_, fun _ => rfl⟩
  have hφf : φ = fun p => h p.2 - frobInner (b p) (A p) := funext hφ
  have hφs : ContDiff ℝ ∞ φ := by
    rw [hφf]
    exact (hhs.comp contDiff_snd).sub (hprod A hAs)
  have hφp : ∀ t, IsPeriodic2Pi 5 (fun x => φ (x, t)) := by
    intro t x k
    have h1 : b (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = b (x, t) := hbp t x k
    have h3 : A (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = A (x, t) := hAp t x k
    show φ (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = φ (x, t)
    rw [hφ, hφ, h1, h3]
  refine ⟨b, φ, H, hbs, hbp, hbz, hφs, hφp, hHs, hHp, hHd, fun x t ht1 ht0 => ⟨?_, ?_⟩⟩
  · have h9 := hbval x t ht1 ht0
    rw [hA2] at h9
    exact h9
  · intro w
    have hreg : 0 < norm5Sq (wrapPi x) - t := by
      have := norm5Sq_nonneg (wrapPi x)
      linarith
    have hAd : DifferentiableAt ℝ A (x, t) :=
      (hAs (x, t) hreg).differentiableAt infty_ne_zero'
    have hbd : DifferentiableAt ℝ b (x, t) := hbs.contDiffAt.differentiableAt infty_ne_zero'
    have hZd : DifferentiableAt ℝ (fun p : (Fin 5 → ℝ) × ℝ => heatGradZ p.1 p.2) (x, t) :=
      heatGradZ_smooth.contDiffAt.differentiableAt infty_ne_zero'
    have hZe : ∀ (α : Fin 30) (i : Fin 5), DifferentiableAt ℝ
        (fun p : (Fin 5 → ℝ) × ℝ => heatGradZ p.1 p.2 α i) (x, t) := fun α i =>
      (contDiff_pi.1 (contDiff_pi.1 heatGradZ_smooth α) i).contDiffAt.differentiableAt
        infty_ne_zero'
    -- the right hand side
    have hR : ∀ w, fderiv ℝ φ (x, t) w + frobInner (fderiv ℝ b (x, t) w) (A (x, t))
        = w.2 * M (0, 1) t - q w (x, t) := by
      intro w
      obtain ⟨D, hD, hDw⟩ := frob_hasFDerivAt hbd.hasFDerivAt hAd.hasFDerivAt
      have d1 : HasFDerivAt (fun p : (Fin 5 → ℝ) × ℝ => h p.2)
          ((ContinuousLinearMap.toSpanSingleton ℝ (M (0, 1) t)).comp
            (ContinuousLinearMap.snd ℝ (Fin 5 → ℝ) ℝ)) (x, t) :=
        HasFDerivAt.comp (g := h) (f := fun p : (Fin 5 → ℝ) × ℝ => p.2) (x, t)
          (hhd t).hasFDerivAt hasFDerivAt_snd
      have d2 : HasFDerivAt φ ((ContinuousLinearMap.toSpanSingleton ℝ (M (0, 1) t)).comp
            (ContinuousLinearMap.snd ℝ (Fin 5 → ℝ) ℝ) - D) (x, t) := by
        rw [hφf]
        exact d1.sub hD
      have h1 : fderiv ℝ φ (x, t) w = w.2 * M (0, 1) t - D w :=
        congrArg (fun T : (Fin 5 → ℝ) × ℝ →L[ℝ] ℝ => T w) d2.fderiv
      have h2 : D w = frobInner (b (x, t)) (fderiv ℝ A (x, t) w)
          + frobInner (fderiv ℝ b (x, t) w) (A (x, t)) := hDw w
      rw [h1, h2, hq]
      ring
    have hZ1 : ∀ j : Fin 5, (fun α i => partialX (fun y => heatGradZ y t α i) j x)
        = fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => heatGradZ p.1 p.2) (x, t)
            (Pi.single j (1 : ℝ), 0) := by
      intro j
      funext α i
      exact (partialX_slice (f := fun y s => heatGradZ y s α i) (hZe α i) j).trans
        (entry_fderiv hZd α i _)
    have hZ2 : (fun α i => deriv (fun s => heatGradZ x s α i) t)
        = fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => heatGradZ p.1 p.2) (x, t) (0, 1) := by
      funext α i
      exact (time_slice (hZe α i)).deriv.trans (entry_fderiv hZd α i _)
    obtain ⟨hg1, hg2⟩ := hHg x t
    rw [← hA2 x t]
    have hL : ∀ w, frobInner (H (x, t))
          (fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => heatGradZ p.1 p.2) (x, t) w)
        = ((frobB (H (x, t))).comp
          (fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => heatGradZ p.1 p.2) (x, t))) w :=
      fun w => (frobB_comp _ _ _).symm
    have hR' : ∀ w, fderiv ℝ φ (x, t) w + frobInner (fderiv ℝ b (x, t) w) (A (x, t))
        = (fderiv ℝ φ (x, t) + (frobB (A (x, t))).comp (fderiv ℝ b (x, t))) w := fun w =>
      add_frobB_comp _ _ _ w
    refine (hL w).trans (Eq.trans ?_ (hR' w).symm)
    refine clm_ext_dirs (fun j => ?_) ?_ w
    · refine (hL _).symm.trans (Eq.trans ?_ (hR' _))
      rw [hR, ← hZ1 j, hg1 j]
      show M (dir ⟨j.1, by omega⟩) t - q (dir ⟨j.1, by omega⟩) (x, t)
        = (0 : ℝ) * M (0, 1) t - q (Pi.single j (1 : ℝ), 0) (x, t)
      rw [hdirj j]
      have h0 : M (Pi.single j (1 : ℝ), 0) t = 0 := by
        have h1 := flux_orthogonality F₀ hF₀ v B hvper hBper hv hB hdiv hpar t ht0 j
        have h2 : (fun y : Fin 5 → ℝ => q (Pi.single j (1 : ℝ), 0) (y, t))
            = fun y => frobInner (B y t - fluxOf F₀ (spatialGradAt (fun z => v z t) y))
              (fderiv ℝ (fun p : (Fin 5 → ℝ) × ℝ => spatialGradAt (fun z => v z p.2) p.1) (y, t)
                (Pi.single j (1 : ℝ), (0 : ℝ))) := by
          funext y
          rw [hq, hbval y t ht1 ht0]
          simp only [hAf]
        rw [hM, h2, h1, mul_zero]
      rw [h0, zero_mul]
    · refine (hL _).symm.trans (Eq.trans ?_ (hR' _))
      rw [hR, ← hZ2, hg2]
      show M (dir ⟨5, by omega⟩) t - q (dir ⟨5, by omega⟩) (x, t)
        = (1 : ℝ) * M (0, 1) t - q (0, 1) (x, t)
      rw [hdir5, one_mul]

/-- Derivative of the scalar corrector in local coordinates. -/
private lemma corrector_deriv {Ξ : Mat 30 5 → (Fin 5 → ℝ) × ℝ} {φ : (Fin 5 → ℝ) × ℝ → ℝ}
    {G Z : (Fin 5 → ℝ) × ℝ → Mat 30 5} {W₀ : Mat 30 5} {p : (Fin 5 → ℝ) × ℝ}
    (hp : Ξ W₀ = p) (hΞ : DifferentiableAt ℝ Ξ W₀) (hφ : DifferentiableAt ℝ φ p)
    (hG : DifferentiableAt ℝ G p) (hZ : DifferentiableAt ℝ Z p) (hZ0 : Z p = W₀)
    (hcomp : ∀ w, frobInner (G p) (fderiv ℝ Z p w) = fderiv ℝ φ p w) (V : Mat 30 5) :
    fderiv ℝ (fun W => φ (Ξ W) + frobInner (G (Ξ W)) (W - Z (Ξ W))) W₀ V
      = frobInner (G p) V := by
  subst hp
  have d1 : HasFDerivAt (fun W => φ (Ξ W)) ((fderiv ℝ φ (Ξ W₀)).comp (fderiv ℝ Ξ W₀)) W₀ :=
    HasFDerivAt.comp (g := φ) (f := Ξ) W₀ hφ.hasFDerivAt hΞ.hasFDerivAt
  have d2 : HasFDerivAt (fun W => G (Ξ W)) ((fderiv ℝ G (Ξ W₀)).comp (fderiv ℝ Ξ W₀)) W₀ :=
    HasFDerivAt.comp (g := G) (f := Ξ) W₀ hG.hasFDerivAt hΞ.hasFDerivAt
  have d3 : HasFDerivAt (fun W => Z (Ξ W)) ((fderiv ℝ Z (Ξ W₀)).comp (fderiv ℝ Ξ W₀)) W₀ :=
    HasFDerivAt.comp (g := Z) (f := Ξ) W₀ hZ.hasFDerivAt hΞ.hasFDerivAt
  have d4 : HasFDerivAt (fun W : Mat 30 5 => W - Z (Ξ W))
      (ContinuousLinearMap.id ℝ (Mat 30 5)
        - (fderiv ℝ Z (Ξ W₀)).comp (fderiv ℝ Ξ W₀)) W₀ :=
    (hasFDerivAt_id W₀).fun_sub d3
  obtain ⟨D, hD, hDw⟩ := frob_hasFDerivAt d2 d4
  have hval : D V = frobInner (G (Ξ W₀)) (V - fderiv ℝ Z (Ξ W₀) (fderiv ℝ Ξ W₀ V))
      + frobInner (fderiv ℝ G (Ξ W₀) (fderiv ℝ Ξ W₀ V)) (W₀ - Z (Ξ W₀)) := hDw V
  have hs : fderiv ℝ (fun W => φ (Ξ W) + frobInner (G (Ξ W)) (W - Z (Ξ W))) W₀ V
      = fderiv ℝ φ (Ξ W₀) (fderiv ℝ Ξ W₀ V) + D V :=
    congrArg (fun T : Mat 30 5 →L[ℝ] ℝ => T V) (d1.fun_add hD).fderiv
  rw [hs, hval, hZ0, sub_self, frob_zero_right, frob_sub_right, hcomp]
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- Blueprint Steps 1 and 2: smooth compactly supported extensions of
`b = B - DF₀(Dv)` and of the scalar corrector through the heat gradient embedding `Z`. -/
private lemma exists_heat_extensions
    (F₀ : Mat 43 5 → ℝ) (hF₀ : ContDiff ℝ ∞ F₀)
    (h_aux : ∀ (g : Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ),
      (∀ μ : Fin 6, ContDiff ℝ ∞ (g μ)) →
      (∀ (μ : Fin 6) (t : ℝ), IsPeriodic2Pi 5 (fun x => g μ (x, t))) →
      (∀ (μ : Fin 6) (t : ℝ), ∫ x in torusCell 5, g μ (x, t) = 0) →
      ∃ H : (Fin 5 → ℝ) × ℝ → Mat 30 5,
        ContDiff ℝ ∞ H ∧
        (∀ t : ℝ, IsPeriodic2Pi 5 (fun x => H (x, t))) ∧
        (∀ (x : Fin 5 → ℝ) (t : ℝ), spatialDivAt (fun y => H (y, t)) x = 0) ∧
        (∀ (x : Fin 5 → ℝ) (t : ℝ),
          (∀ j : Fin 5,
            frobInner (H (x, t)) (fun α i => partialX (fun y => heatGradZ y t α i) j x) =
              g ⟨j.1, by omega⟩ (x, t)) ∧
          frobInner (H (x, t)) (fun α i => deriv (fun s => heatGradZ x s α i) t) =
            g ⟨5, by omega⟩ (x, t)))
    (v : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ)) (B : (Fin 5 → ℝ) → ℝ → Mat 43 5)
    (hvper : ∀ t, IsPeriodic2Pi 5 (fun x => v x t))
    (hBper : ∀ t, IsPeriodic2Pi 5 (fun x => B x t))
    (hv : ∀ x t, 0 < norm5Sq (wrapPi x) - t →
      ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => v p.1 p.2) (x, t))
    (hB : ∀ x t, 0 < norm5Sq (wrapPi x) - t →
      ContDiffAt ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => B p.1 p.2) (x, t))
    (hflux : ∀ x t, -1 ≤ t → t < 0 →
      (norm5Sq (wrapPi x) ≤ 1 / 3 ∨ 9 / 16 ≤ norm5Sq (wrapPi x)) →
      B x t = fluxOf F₀ (spatialGradAt (fun y => v y t) x))
    (hdiv : ∀ x t, t < 0 → spatialDivAt (fun y => B y t) x = deriv (fun s => v x s) t)
    (hpar : ∀ x t (a : Fin 43), v (-x) t a = if a.1 < 15 then -(v x t a) else v x t a)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ torusCell 5, ∀ t ∈ Set.Icc (-1 : ℝ) 0, 1 / 4 ≤ norm5Sq x →
      (∀ a, |v x t a| ≤ C) ∧ ∀ a j, |spatialGradAt (fun y => v y t) x a j| ≤ C) :
    ∃ (b₀ : Mat 30 5 → Mat 43 5) (c₀ : Mat 30 5 → ℝ) (H : (Fin 5 → ℝ) × ℝ → Mat 30 5) (R₀ : ℝ),
      ContDiff ℝ ∞ b₀ ∧ HasCompactSupport b₀ ∧ ContDiff ℝ ∞ c₀ ∧ HasCompactSupport c₀ ∧
      ContDiff ℝ ∞ H ∧
      (∀ x t, spatialDivAt (fun y => H (y, t)) x = 0) ∧
      ∀ x t, -1 ≤ t → t < 0 →
        b₀ (heatGradZ x t) = B x t - fluxOf F₀ (spatialGradAt (fun y => v y t) x) ∧
        (∀ α i, frobInner (fderiv ℝ b₀ (heatGradZ x t) (Pi.single α (Pi.single i (1 : ℝ))))
            (spatialGradAt (fun y => v y t) x) + fluxOf c₀ (heatGradZ x t) α i
          = H (x, t) α i) ∧
        (frobNormSq (spatialGradAt (fun y => v y t) x) ≤ R₀ ^ 2 ∨
          (b₀ (heatGradZ x t) = 0 ∧ fderiv ℝ b₀ (heatGradZ x t) = 0)) := by
  obtain ⟨b, φ, H, hbs, hbp, hbz, hφs, hφp, hHs, hHp, hHd, hdat⟩ :=
    exists_corrector_data F₀ hF₀ h_aux v B hvper hBper hv hB hflux hdiv hpar
  obtain ⟨Z, hZ⟩ : ∃ Z : (Fin 5 → ℝ) × ℝ → Mat 30 5, ∀ p, Z p = heatGradZ p.1 p.2 :=
    ⟨_, fun _ => rfl⟩
  have hZf : Z = fun p => heatGradZ p.1 p.2 := funext hZ
  have hZs : ContDiff ℝ ∞ Z := by
    rw [hZf]
    exact heatGradZ_smooth
  have hZp : ∀ t, IsPeriodic2Pi 5 (fun x => Z (x, t)) := by
    intro t
    rw [hZf]
    exact heatGradZ_periodic t
  have hPZ : ∀ p : (Fin 5 → ℝ) × ℝ, PiW (Z p) = (wrapPi p.1, p.2) := fun p => by
    rw [hZ]
    exact PiW_Z p.1 p.2
  have hZw : ∀ x t, Z (wrapPi x, t) = Z (x, t) := fun x t => per_wrap (hZp t) x
  obtain ⟨A, hA⟩ : ∃ A : (Fin 5 → ℝ) × ℝ → Mat 43 5,
      ∀ p, A p = spatialGradAt (fun y => v y p.2) p.1 := ⟨_, fun _ => rfl⟩
  have hAf : A = fun p => spatialGradAt (fun y => v y p.2) p.1 := funext hA
  have hAp : ∀ t, IsPeriodic2Pi 5 (fun x => A (x, t)) := by
    intro t
    rw [hAf]
    exact grad_periodic (hvper t)
  -- the open set and the cutoff
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set (Mat 30 5),
      ∀ W, W ∈ Ω ↔ (∀ i, 0 < radSq W i) ∧ Real.exp (-(1 / 4)) < radSq W 0 :=
    ⟨{W | (∀ i, 0 < radSq W i) ∧ Real.exp (-(1 / 4)) < radSq W 0}, fun _ => Iff.rfl⟩
  have hrc : ∀ i, Continuous (fun W : Mat 30 5 => radSq W i) := fun i =>
    (((entry_smooth (rC i) i).pow 2).add ((entry_smooth (rS i) i).pow 2)).continuous
  have hΩo : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    intro W hW
    have hW' := (hΩ W).1 hW
    have h1 : ∀ᶠ V in nhds W, ∀ i, 0 < radSq V i :=
      Filter.eventually_all.2 fun i =>
        (isOpen_lt continuous_const (hrc i)).mem_nhds (hW'.1 i)
    have h2 : ∀ᶠ V in nhds W, Real.exp (-(1 / 4)) < radSq V 0 :=
      (isOpen_lt continuous_const (hrc 0)).mem_nhds hW'.2
    exact (h1.and h2).mono fun V hV => (hΩ V).2 hV
  have hΩt : ∀ W ∈ Ω, (PiW W).2 < 1 / 8 := by
    intro W hW
    have hW' := (hΩ W).1 hW
    have h1 := (Real.lt_log_iff_exp_lt (hW'.1 0)).2 hW'.2
    show -(1 / 2) * Real.log (radSq W 0) < 1 / 8
    linarith
  have hZΩ : ∀ x t, t < 1 / 8 → Z (x, t) ∈ Ω := by
    intro x t ht
    have hr : ∀ i, radSq (Z (x, t)) i = Real.exp (-t) ^ 2 := fun i => by
      rw [hZ]
      exact radSq_Z x t i
    rw [hΩ]
    constructor
    · intro i
      rw [hr]
      exact pow_pos (Real.exp_pos _) 2
    · rw [hr, ← Real.exp_natCast_mul]
      apply Real.exp_lt_exp.2
      push_cast
      linarith
  have hKc : IsCompact (Z '' (Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) ×ˢ
      Set.Icc (-1 : ℝ) 0)) :=
    (isCompact_Icc.prod isCompact_Icc).image hZs.continuous
  obtain ⟨η, L, hηs, hLc, hLΩ, hη0, hη1'⟩ := exists_cut hKc hΩo (by
    rintro W ⟨p, hp, rfl⟩
    have h1 : p.2 ≤ 0 := hp.2.2
    exact hZΩ p.1 p.2 (by linarith))
  have hη1 : ∀ x t, -1 ≤ t → t ≤ 0 → ∀ᶠ W in nhds (Z (x, t)), η W = 1 := by
    intro x t h1 h2
    exact hη1' _ ⟨(wrapPi x, t), ⟨⟨fun i => (wrapPi_bounds x i).1.le,
      fun i => (wrapPi_bounds x i).2⟩, h1, h2⟩, hZw x t⟩
  -- the extension of `b`
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Mat 30 5 → Mat 43 5, ∀ W, b₀ W = η W • b (PiW W) :=
    ⟨_, fun _ => rfl⟩
  have hb₀f : b₀ = fun W => η W • b (PiW W) := funext hb₀
  have hb₀s : ContDiff ℝ ∞ b₀ := by
    rw [hb₀f]
    exact cut_smooth (f := fun W => b (PiW W)) hηs hLc hLΩ hη0 fun W hW =>
      lift_contDiffAt hbp ((hΩ W).1 hW).1 hbs.contDiffAt
  have hb₀c : HasCompactSupport b₀ := by
    rw [hb₀f]
    exact cut_compact (f := fun W => b (PiW W)) hLc hη0
  have hb₀Z : ∀ x t, -1 ≤ t → t ≤ 0 → ∀ᶠ p in nhds (x, t), b₀ (Z p) = b p := by
    intro x t h1 h2
    have h3 : Filter.Tendsto Z (nhds (x, t)) (nhds (Z (x, t))) := hZs.continuous.tendsto (x, t)
    refine (h3.eventually (hη1 x t h1 h2)).mono fun p hp => ?_
    rw [hb₀, hp, one_smul, hPZ]
    exact per_wrap (hbp p.2) p.1
  have hzero : ∀ x t, t < 1 / 8 → norm5Sq (wrapPi x) < 1 / 4 →
      ∀ᶠ W in nhds (Z (x, t)), b₀ W = 0 := by
    intro x t ht hx
    obtain ⟨Ξ, h1, h2, h3⟩ := PiW_local (Z (x, t)) ((hΩ _).1 (hZΩ x t ht)).1
    have h4 := lift_local hbp h3
    have h5 : ∀ᶠ p in nhds (Ξ (Z (x, t))), norm5Sq p.1 < 1 / 4 := by
      rw [h2, hPZ]
      exact (isOpen_lt (norm5Sq_smooth.continuous.comp continuous_fst)
        continuous_const).mem_nhds hx
    have h6 : ∀ᶠ W in nhds (Z (x, t)), norm5Sq (Ξ W).1 < 1 / 4 :=
      h1.continuousAt.tendsto.eventually h5
    filter_upwards [h4, h6] with W hW1 hW2
    have hW3 : b (PiW W) = b (Ξ W) := hW1
    have hW4 : b (Ξ W) = 0 := by
      refine hbz (Ξ W).1 (Ξ W).2 ?_
      rw [wrapPi_ball hW2.le]
      exact hW2.le
    rw [hb₀, hW3, hW4, smul_zero]
  -- the prescribed gradient of `c₀`
  obtain ⟨G, hG⟩ : ∃ G : (Fin 5 → ℝ) × ℝ → Mat 30 5, ∀ p, G p = H p - fun α i =>
      frobInner (fderiv ℝ b₀ (Z p) (Pi.single α (Pi.single i (1 : ℝ)))) (A p) :=
    ⟨_, fun _ => rfl⟩
  have hGf : G = fun p => H p - fun α i =>
      frobInner (fderiv ℝ b₀ (Z p) (Pi.single α (Pi.single i (1 : ℝ)))) (A p) := funext hG
  have hGs : ∀ p : (Fin 5 → ℝ) × ℝ, p.2 < 1 / 8 → ContDiffAt ℝ ∞ G p := by
    intro p hp
    by_cases hx : norm5Sq (wrapPi p.1) < 1 / 4
    · have h1 : ∀ᶠ W in nhds (Z p), fderiv ℝ b₀ W = 0 := by
        refine (hzero p.1 p.2 hp hx).eventually_nhds.mono fun W hW => ?_
        have h2 : b₀ =ᶠ[nhds W] fun _ => (0 : Mat 43 5) := hW
        exact h2.fderiv_eq.trans (hasFDerivAt_const (0 : Mat 43 5) W).fderiv
      have h3 : Filter.Tendsto Z (nhds p) (nhds (Z p)) := hZs.continuous.tendsto p
      have h4 : G =ᶠ[nhds p] H := by
        refine (h3.eventually h1).mono fun q hq => ?_
        rw [hG]
        funext α i
        show H q α i - frobInner (fderiv ℝ b₀ (Z q) (Pi.single α (Pi.single i (1 : ℝ)))) (A q)
          = H q α i
        have h5 : fderiv ℝ b₀ (Z q) (Pi.single α (Pi.single i (1 : ℝ))) = 0 := by simp [hq]
        rw [h5, frob_zero_left, sub_zero]
      exact hHs.contDiffAt.congr_of_eventuallyEq h4
    · rw [hGf]
      have hreg : 0 < norm5Sq (wrapPi p.1) - p.2 := by
        have := not_lt.1 hx
        linarith
      have hAs : ContDiffAt ℝ ∞ A p := by
        rw [hAf]
        exact grad_contDiffAt (hv p.1 p.2 hreg)
      have h1 : ContDiffAt ℝ ∞ (fun p => fderiv ℝ b₀ (Z p)) p :=
        ((hb₀s.fderiv_right (m := ∞) le_rfl).comp hZs).contDiffAt
      refine hHs.contDiffAt.sub (contDiffAt_pi.2 fun α => contDiffAt_pi.2 fun i => ?_)
      exact frob_contDiffAt (h1.clm_apply contDiffAt_const) hAs
  have hGp : ∀ t, IsPeriodic2Pi 5 (fun x => G (x, t)) := by
    intro t x k
    have h1 : H (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = H (x, t) := hHp t x k
    have h2 : Z (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = Z (x, t) := hZp t x k
    have h3 : A (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = A (x, t) := hAp t x k
    show G (fun i => x i + 2 * Real.pi * (k i : ℝ), t) = G (x, t)
    rw [hG, hG, h1, h2, h3]
  -- the scalar corrector
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Mat 30 5 → ℝ, ∀ W, c₀ W
      = η W • (φ (PiW W) + frobInner (G (PiW W)) (W - Z (PiW W))) := ⟨_, fun _ => rfl⟩
  have hc₀f : c₀ = fun W => η W • (φ (PiW W) + frobInner (G (PiW W)) (W - Z (PiW W))) :=
    funext hc₀
  have hc₀s : ContDiff ℝ ∞ c₀ := by
    rw [hc₀f]
    refine cut_smooth (f := fun W => φ (PiW W) + frobInner (G (PiW W)) (W - Z (PiW W)))
      hηs hLc hLΩ hη0 fun W hW => ?_
    have hr := ((hΩ W).1 hW).1
    exact (lift_contDiffAt hφp hr hφs.contDiffAt).add
      (frob_contDiffAt (lift_contDiffAt hGp hr (hGs _ (hΩt W hW)))
        (contDiffAt_id.sub (lift_contDiffAt hZp hr hZs.contDiffAt)))
  have hc₀c : HasCompactSupport c₀ := by
    rw [hc₀f]
    exact cut_compact (f := fun W => φ (PiW W) + frobInner (G (PiW W)) (W - Z (PiW W))) hLc hη0
  -- compatibility: `G : DZ w = Dφ w`
  have hcomp : ∀ x t, -1 ≤ t → t < 0 → ∀ w,
      frobInner (G (x, t)) (fderiv ℝ Z (x, t) w) = fderiv ℝ φ (x, t) w := by
    intro x t h1 h2 w
    obtain ⟨_, hw⟩ := hdat x t h1 h2
    have hw' : frobInner (H (x, t)) (fderiv ℝ Z (x, t) w)
        = fderiv ℝ φ (x, t) w + frobInner (fderiv ℝ b (x, t) w) (A (x, t)) := by
      rw [hZf, hA]
      exact hw w
    have hchain : fderiv ℝ b₀ (Z (x, t)) (fderiv ℝ Z (x, t) w) = fderiv ℝ b (x, t) w := by
      have d1 : HasFDerivAt (fun p => b₀ (Z p))
          ((fderiv ℝ b₀ (Z (x, t))).comp (fderiv ℝ Z (x, t))) (x, t) :=
        HasFDerivAt.comp (g := b₀) (f := Z) (x, t)
          (hb₀s.contDiffAt.differentiableAt infty_ne_zero').hasFDerivAt
          (hZs.contDiffAt.differentiableAt infty_ne_zero').hasFDerivAt
      have d2 : (fun p => b₀ (Z p)) =ᶠ[nhds (x, t)] b := hb₀Z x t h1 h2.le
      have d3 : fderiv ℝ b (x, t) = (fderiv ℝ b₀ (Z (x, t))).comp (fderiv ℝ Z (x, t)) :=
        d2.fderiv_eq.symm.trans d1.fderiv
      exact (congrArg (fun T : (Fin 5 → ℝ) × ℝ →L[ℝ] Mat 43 5 => T w) d3).symm
    have hexp : frobInner (fun α i =>
          frobInner (fderiv ℝ b₀ (Z (x, t)) (Pi.single α (Pi.single i (1 : ℝ)))) (A (x, t)))
          (fderiv ℝ Z (x, t) w)
        = frobInner (fderiv ℝ b₀ (Z (x, t)) (fderiv ℝ Z (x, t) w)) (A (x, t)) := by
      have h3 : ∀ V : Mat 30 5, ((frobB (A (x, t))).comp (fderiv ℝ b₀ (Z (x, t)))) V
          = frobInner (fderiv ℝ b₀ (Z (x, t)) V) (A (x, t)) := fun V =>
        (frobB_comp _ _ _).trans (frobInner_comm _ _)
      refine Eq.trans ?_ (h3 (fderiv ℝ Z (x, t) w))
      refine Eq.trans ?_ (lin_expand ((frobB (A (x, t))).comp (fderiv ℝ b₀ (Z (x, t))))
        (fderiv ℝ Z (x, t) w)).symm
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (fun r : ℝ => r * fderiv ℝ Z (x, t) w α i) (h3 _).symm
    rw [hG, frob_sub_left, hexp, hchain, hw']
    ring
  obtain ⟨C, hC0, hC⟩ := hbound
  obtain ⟨R₀, hR₀, hR₀'⟩ := exists_frobNorm_bound 43 5 C
  refine ⟨b₀, c₀, H, R₀, hb₀s, hb₀c, hc₀s, hc₀c, hHs, hHd, fun x t ht1 ht0 => ?_⟩
  have hZe : heatGradZ x t = Z (x, t) := (hZ (x, t)).symm
  have hAe : spatialGradAt (fun y => v y t) x = A (x, t) := (hA (x, t)).symm
  have hAw : A (wrapPi x, t) = A (x, t) := per_wrap (hAp t) x
  refine ⟨?_, ?_, ?_⟩
  · have h1 : b₀ (Z (x, t)) = b (x, t) := (hb₀Z x t ht1 ht0.le).self_of_nhds
    rw [hZe, h1]
    exact (hdat x t ht1 ht0).1
  · intro α i
    rw [hZe, hAe]
    -- derivative of `c₀` on the image of `Z`
    have hder : ∀ V, fderiv ℝ c₀ (Z (x, t)) V = frobInner (G (x, t)) V := by
      intro V
      obtain ⟨Ξ, h1, h2, h3⟩ := PiW_local (Z (x, t)) ((hΩ _).1 (hZΩ x t (by linarith))).1
      have hΞ0 : Ξ (Z (x, t)) = (wrapPi x, t) := h2.trans (hPZ (x, t))
      have hGw : G (wrapPi x, t) = G (x, t) := per_wrap (hGp t) x
      have hev : c₀ =ᶠ[nhds (Z (x, t))]
          fun W => φ (Ξ W) + frobInner (G (Ξ W)) (W - Z (Ξ W)) := by
        filter_upwards [hη1 x t ht1 ht0.le, lift_local hφp h3, lift_local hGp h3,
          lift_local hZp h3] with W e1 e2 e3 e4
        have e2' : φ (PiW W) = φ (Ξ W) := e2
        have e3' : G (PiW W) = G (Ξ W) := e3
        have e4' : Z (PiW W) = Z (Ξ W) := e4
        rw [hc₀, e1, one_smul, e2', e3', e4']
      have ht8 : t < 1 / 8 := by linarith
      have he : fderiv ℝ c₀ (Z (x, t))
          = fderiv ℝ (fun W => φ (Ξ W) + frobInner (G (Ξ W)) (W - Z (Ξ W))) (Z (x, t)) :=
        hev.fderiv_eq
      have hs := corrector_deriv hΞ0 (h1.differentiableAt infty_ne_zero')
        (hφs.contDiffAt.differentiableAt infty_ne_zero')
        ((hGs (wrapPi x, t) ht8).differentiableAt infty_ne_zero')
        (hZs.contDiffAt.differentiableAt infty_ne_zero') (hZw x t)
        (hcomp (wrapPi x) t ht1 ht0) V
      rw [he, hs, hGw]
    have h4 : fluxOf c₀ (Z (x, t)) α i = G (x, t) α i :=
      (hder _).trans (frob_single _ _ _)
    have h5 : G (x, t) α i = H (x, t) α i
        - frobInner (fderiv ℝ b₀ (Z (x, t)) (Pi.single α (Pi.single i (1 : ℝ)))) (A (x, t)) :=
      congrFun (congrFun (hG (x, t)) α) i
    rw [h4, h5]
    ring
  · by_cases hx : norm5Sq (wrapPi x) < 1 / 4
    · right
      have h1 := hzero x t (by linarith) hx
      rw [hZe]
      refine ⟨h1.self_of_nhds, ?_⟩
      have h2 : b₀ =ᶠ[nhds (Z (x, t))] fun _ => (0 : Mat 43 5) := h1
      exact h2.fderiv_eq.trans (hasFDerivAt_const (0 : Mat 43 5) (Z (x, t))).fderiv
    · left
      have hcell : wrapPi x ∈ torusCell 5 := fun i _ => wrapPi_bounds x i
      have h1 := (hC (wrapPi x) hcell t ⟨ht1, ht0.le⟩ (not_lt.1 hx)).2
      have h2 := hR₀' _ h1
      have h3 : spatialGradAt (fun y => v y t) (wrapPi x) = A (x, t) :=
        (hA (wrapPi x, t)).symm.trans hAw
      rw [h3] at h2
      rw [hAe]
      have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt (frobNormSq_nonneg _)] at h4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- Blueprint Step 3: truncation `L_R`, one common scale `R = K`, Hessian bounds and
flux of `F₀(P) + |S|²/2 + b₀(S/K) : L_R(P) + c₀(S/K)`. -/
private lemma exists_enlarged_density
    (lam₀ Lam₀ : ℝ) (F₀ : Mat 43 5 → ℝ) (hF₀ : IsUniformlyConvexDensity 43 5 F₀ lam₀ Lam₀)
    (b₀ : Mat 30 5 → Mat 43 5) (c₀ : Mat 30 5 → ℝ) (R₀ : ℝ)
    (hb : ContDiff ℝ ∞ b₀) (hbs : HasCompactSupport b₀)
    (hc : ContDiff ℝ ∞ c₀) (hcs : HasCompactSupport c₀) :
    ∃ (lam Lam K : ℝ) (Ftilde : Mat 73 5 → ℝ), 0 < K ∧
      IsUniformlyConvexDensity 73 5 Ftilde lam Lam ∧
      ∀ (P : Mat 43 5) (S : Mat 30 5),
        (frobNormSq P ≤ R₀ ^ 2 ∨ (b₀ S = 0 ∧ fderiv ℝ b₀ S = 0)) →
        fluxOf Ftilde (blk P (K • S)) =
          blk (fluxOf F₀ P + b₀ S)
            (K • S + K⁻¹ • (fun α i =>
              frobInner (fderiv ℝ b₀ S (Pi.single α (Pi.single i (1 : ℝ)))) P
                + fluxOf c₀ S α i)) := by
  obtain ⟨hl, hlL, hFs, hH⟩ := hF₀
  -- the truncated coupling on the product space
  obtain ⟨θ, hθs, hθ1, hθ0⟩ : ∃ θ : Mat 43 5 → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ P, ‖P‖ ≤ 1 → θ P = 1) ∧ ∀ P, 2 ≤ ‖P‖ → θ P = 0 := by
    let f : ContDiffBump (0 : Mat 43 5) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    refine ⟨f, f.contDiff, fun P hP => f.one_of_mem_closedBall ?_,
      fun P hP => f.zero_of_le_dist ?_⟩
    · exact mem_closedBall_zero_iff.2 hP
    · rw [dist_zero_right]
      exact hP
  obtain ⟨Φ, hΦe⟩ : ∃ Φ : Mat 43 5 × Mat 30 5 → ℝ,
      ∀ q, Φ q = frobInner (b₀ q.2) (θ q.1 • q.1) := ⟨_, fun _ => rfl⟩
  have hΦf : Φ = fun q => frobInner (b₀ q.2) (θ q.1 • q.1) := funext hΦe
  have hΦ : ContDiff ℝ ∞ Φ := by
    rw [hΦf]
    exact contDiff_iff_contDiffAt.2 fun q =>
      frob_contDiffAt (hb.comp contDiff_snd).contDiffAt
        ((hθs.comp contDiff_fst).smul contDiff_fst).contDiffAt
  have hΦs : HasCompactSupport Φ := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : Mat 43 5) 2).prod
        (show IsCompact (tsupport b₀) from hbs)) fun q hq => ?_
    rw [hΦe]
    by_cases h1 : ‖q.1‖ ≤ 2
    · have h2 : q.2 ∉ tsupport b₀ := fun h => hq ⟨mem_closedBall_zero_iff.2 h1, h⟩
      rw [image_eq_zero_of_notMem_tsupport h2, frob_zero_left]
    · rw [hθ0 q.1 (not_le.1 h1).le, zero_smul, frob_zero_right]
  obtain ⟨C1, hC1, hB1⟩ := hess_bound hΦ hΦs
  obtain ⟨C2, hC2, hB2⟩ := hess_bound hc hcs
  -- the constants
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ lam₀ ∧ 2 * ε ≤ 1 := by
    refine ⟨min lam₀ 1 / 2, half_pos (lt_min hl one_pos), ?_, ?_⟩
    · linarith [min_le_left lam₀ 1]
    · linarith [min_le_right lam₀ 1]
  obtain ⟨R, hR1, hR0, hRC⟩ : ∃ R : ℝ, 1 ≤ R ∧ |R₀| < R ∧ C1 + C2 ≤ ε * R := by
    have h0 := abs_nonneg R₀
    have h1 : 0 ≤ (C1 + C2) / ε := div_nonneg (add_nonneg hC1 hC2) hε.le
    refine ⟨1 + |R₀| + (C1 + C2) / ε, by linarith, by linarith, ?_⟩
    have h2 : ε * ((C1 + C2) / ε) = C1 + C2 := by field_simp
    have h3 : 0 ≤ ε * (1 + |R₀|) := mul_nonneg hε.le (by linarith)
    rw [mul_add, h2]
    linarith
  have hRp : 0 < R := by linarith
  have hRi : 0 < R⁻¹ := inv_pos.2 hRp
  have hRR : R * R⁻¹ = 1 := mul_inv_cancel₀ hRp.ne'
  have hRi1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
  obtain ⟨T, hT⟩ : ∃ T : Mat 73 5 →L[ℝ] Mat 43 5 × Mat 30 5,
      ∀ M, T M = (R⁻¹ • topL M, R⁻¹ • botL M) := ⟨R⁻¹ • (topL.prod botL), fun _ => rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2 : Mat 73 5 →L[ℝ] Mat 30 5, ∀ M, T2 M = R⁻¹ • botL M :=
    ⟨R⁻¹ • botL, fun _ => rfl⟩
  have s1 : ContDiff ℝ ∞ (fun M : Mat 73 5 => F₀ (topL M)) := hFs.comp topL.contDiff
  have s2 : ContDiff ℝ ∞ (fun M : Mat 73 5 => 1 / 2 * frobNormSq (botL M)) :=
    quad_contDiff.comp botL.contDiff
  have s3' : ContDiff ℝ ∞ (fun M : Mat 73 5 => Φ (T M)) := hΦ.comp T.contDiff
  have s3 : ContDiff ℝ ∞ (fun M : Mat 73 5 => R * Φ (T M)) := contDiff_const.mul s3'
  have s4 : ContDiff ℝ ∞ (fun M : Mat 73 5 => c₀ (T2 M)) := hc.comp T2.contDiff
  have s12 : ContDiff ℝ ∞ (fun M : Mat 73 5 => F₀ (topL M) + 1 / 2 * frobNormSq (botL M)) :=
    s1.add s2
  have s34 : ContDiff ℝ ∞ (fun M : Mat 73 5 => R * Φ (T M) + c₀ (T2 M)) := s3.add s4
  refine ⟨ε, max Lam₀ 1 + ε, R,
    fun M => (F₀ (topL M) + 1 / 2 * frobNormSq (botL M)) + (R * Φ (T M) + c₀ (T2 M)),
    hRp, ⟨hε, ?_, s12.add s34, ?_⟩, ?_⟩
  · linarith [le_max_right Lam₀ 1]
  · -- Hessian bounds
    intro M V
    have e1 : iteratedFDeriv ℝ 2
        (fun M => (F₀ (topL M) + 1 / 2 * frobNormSq (botL M)) + (R * Φ (T M) + c₀ (T2 M)))
          M ![V, V]
        = iteratedFDeriv ℝ 2 (fun M => F₀ (topL M) + 1 / 2 * frobNormSq (botL M)) M ![V, V]
          + iteratedFDeriv ℝ 2 (fun M => R * Φ (T M) + c₀ (T2 M)) M ![V, V] :=
      hess_add s12 s34 M V
    have e2 : iteratedFDeriv ℝ 2 (fun M => F₀ (topL M) + 1 / 2 * frobNormSq (botL M)) M ![V, V]
        = iteratedFDeriv ℝ 2 (fun M => F₀ (topL M)) M ![V, V]
          + iteratedFDeriv ℝ 2 (fun M => 1 / 2 * frobNormSq (botL M)) M ![V, V] :=
      hess_add s1 s2 M V
    have e3 : iteratedFDeriv ℝ 2 (fun M => R * Φ (T M) + c₀ (T2 M)) M ![V, V]
        = iteratedFDeriv ℝ 2 (fun M => R * Φ (T M)) M ![V, V]
          + iteratedFDeriv ℝ 2 (fun M => c₀ (T2 M)) M ![V, V] :=
      hess_add s3 s4 M V
    have e4 : iteratedFDeriv ℝ 2 (fun M => R * Φ (T M)) M ![V, V]
        = R * iteratedFDeriv ℝ 2 (fun M => Φ (T M)) M ![V, V] :=
      hess_const_mul s3' R M V
    have e5 : iteratedFDeriv ℝ 2 (fun M => 1 / 2 * frobNormSq (botL M)) M ![V, V]
        = frobNormSq (botL V) :=
      (hess_comp botL (g := fun S : Mat 30 5 => 1 / 2 * frobNormSq S) quad_contDiff M V).trans
        (hess_quad (botL M) (botL V))
    rw [e1, e2, e3, e4, e5, hess_comp topL hFs M V, hess_comp T hΦ M V, hess_comp T2 hc M V]
    have hN := norm_mul_self_le_frob V
    have hN0 := frobNormSq_nonneg V
    have hsp := frob_split V
    have ha := frobNormSq_nonneg (topL V)
    have hb' := frobNormSq_nonneg (botL V)
    obtain ⟨hlo, hhi⟩ := hH (topL M) (topL V)
    have hnn : 0 ≤ R⁻¹ * ‖V‖ := mul_nonneg hRi.le (norm_nonneg V)
    have n2 : ‖T2 V‖ ≤ R⁻¹ * ‖V‖ := by
      rw [hT2, norm_smul, Real.norm_of_nonneg hRi.le]
      exact mul_le_mul_of_nonneg_left (botL_norm_le V) hRi.le
    have n1 : ‖T V‖ ≤ R⁻¹ * ‖V‖ := by
      rw [hT, Prod.norm_def]
      refine max_le ?_ ?_
      · show ‖R⁻¹ • topL V‖ ≤ R⁻¹ * ‖V‖
        rw [norm_smul, Real.norm_of_nonneg hRi.le]
        exact mul_le_mul_of_nonneg_left (topL_norm_le V) hRi.le
      · show ‖R⁻¹ • botL V‖ ≤ R⁻¹ * ‖V‖
        rw [norm_smul, Real.norm_of_nonneg hRi.le]
        exact mul_le_mul_of_nonneg_left (botL_norm_le V) hRi.le
    have hsq : (R⁻¹ * ‖V‖) * (R⁻¹ * ‖V‖) ≤ R⁻¹ * (R⁻¹ * frobNormSq V) := by
      have h1 : R⁻¹ * (R⁻¹ * (‖V‖ * ‖V‖)) ≤ R⁻¹ * (R⁻¹ * frobNormSq V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN hRi.le) hRi.le
      linarith [h1, show (R⁻¹ * ‖V‖) * (R⁻¹ * ‖V‖) = R⁻¹ * (R⁻¹ * (‖V‖ * ‖V‖)) by ring]
    have q1 : ‖T V‖ * ‖T V‖ ≤ R⁻¹ * (R⁻¹ * frobNormSq V) :=
      (mul_le_mul n1 n1 (norm_nonneg _) hnn).trans hsq
    have q2 : ‖T2 V‖ * ‖T2 V‖ ≤ R⁻¹ * (R⁻¹ * frobNormSq V) :=
      (mul_le_mul n2 n2 (norm_nonneg _) hnn).trans hsq
    have hRN : 0 ≤ R⁻¹ * frobNormSq V := mul_nonneg hRi.le hN0
    have q3 : R⁻¹ * (R⁻¹ * frobNormSq V) ≤ R⁻¹ * frobNormSq V := by
      have := mul_le_mul_of_nonneg_right hRi1 hRN
      linarith
    have p1 : |iteratedFDeriv ℝ 2 Φ (T M) ![T V, T V]| ≤ C1 * (R⁻¹ * (R⁻¹ * frobNormSq V)) :=
      (hB1 _ _).trans (mul_le_mul_of_nonneg_left q1 hC1)
    have p2 : |iteratedFDeriv ℝ 2 c₀ (T2 M) ![T2 V, T2 V]| ≤ C2 * (R⁻¹ * frobNormSq V) :=
      (hB2 _ _).trans (mul_le_mul_of_nonneg_left (q2.trans q3) hC2)
    have p1' : |R * iteratedFDeriv ℝ 2 Φ (T M) ![T V, T V]| ≤ C1 * (R⁻¹ * frobNormSq V) := by
      rw [abs_mul, abs_of_pos hRp]
      refine (mul_le_mul_of_nonneg_left p1 hRp.le).trans (le_of_eq ?_)
      linear_combination (C1 * (R⁻¹ * frobNormSq V)) * hRR
    have p3 : C1 * (R⁻¹ * frobNormSq V) + C2 * (R⁻¹ * frobNormSq V) ≤ ε * frobNormSq V := by
      have h1 := mul_le_mul_of_nonneg_right hRC hRN
      have h2 : ε * R * (R⁻¹ * frobNormSq V) = ε * frobNormSq V := by
        linear_combination (ε * frobNormSq V) * hRR
      have h3 : (C1 + C2) * (R⁻¹ * frobNormSq V)
          = C1 * (R⁻¹ * frobNormSq V) + C2 * (R⁻¹ * frobNormSq V) := by ring
      linarith
    have r1a := (abs_le.1 p1').1
    have r1b := (abs_le.1 p1').2
    have r2a := (abs_le.1 p2).1
    have r2b := (abs_le.1 p2).2
    constructor
    · have t1 := mul_le_mul_of_nonneg_right hε1 ha
      have t2 := mul_le_mul_of_nonneg_right hε2 hb'
      have t3 : ε * frobNormSq V = ε * frobNormSq (topL V) + ε * frobNormSq (botL V) := by
        rw [hsp]; ring
      linarith
    · have t1 := mul_le_mul_of_nonneg_right (le_max_left Lam₀ 1) ha
      have t2 := mul_le_mul_of_nonneg_right (le_max_right Lam₀ 1) hb'
      have t3 : (max Lam₀ 1 + ε) * frobNormSq V = max Lam₀ 1 * frobNormSq (topL V)
          + max Lam₀ 1 * frobNormSq (botL V) + ε * frobNormSq V := by
        rw [add_mul]
        congr 1
        rw [hsp]
        ring
      linarith
  · -- flux
    intro P S hcase
    have hbd : HasFDerivAt b₀ (fderiv ℝ b₀ S) S :=
      (hb.contDiffAt.differentiableAt infty_ne_zero').hasFDerivAt
    have hbq : HasFDerivAt (fun q : Mat 43 5 × Mat 30 5 => b₀ q.2)
        ((fderiv ℝ b₀ S).comp (ContinuousLinearMap.snd ℝ (Mat 43 5) (Mat 30 5)))
        (R⁻¹ • P, S) :=
      HasFDerivAt.comp (g := b₀) (f := fun q : Mat 43 5 × Mat 30 5 => q.2) (R⁻¹ • P, S)
        hbd hasFDerivAt_snd
    have key : ∀ (u : Mat 43 5) (w : Mat 30 5), fderiv ℝ Φ (R⁻¹ • P, S) (u, w)
        = frobInner (b₀ S) u + frobInner (fderiv ℝ b₀ S w) (R⁻¹ • P) := by
      intro u w
      rcases hcase with hP | ⟨hz, hdz⟩
      · have h1 : ‖P‖ ≤ |R₀| := by
          refine (norm_le_sqrt_frob P).trans ?_
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hP
        have h2 : ‖R⁻¹ • P‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg hRi.le]
          have := mul_lt_mul_of_pos_left (h1.trans_lt hR0) hRi
          linarith [mul_comm R R⁻¹]
        have h3 : ∀ᶠ q in nhds ((R⁻¹ • P, S) : Mat 43 5 × Mat 30 5), ‖q.1‖ < 1 :=
          (isOpen_lt continuous_fst.norm continuous_const).mem_nhds h2
        have hev : Φ =ᶠ[nhds ((R⁻¹ • P, S) : Mat 43 5 × Mat 30 5)]
            fun q => frobInner (b₀ q.2) q.1 := by
          filter_upwards [h3] with q hq
          rw [hΦe, hθ1 q.1 hq.le, one_smul]
        obtain ⟨D, hD, hDw⟩ := frob_hasFDerivAt hbq
          (hasFDerivAt_fst : HasFDerivAt (fun q : Mat 43 5 × Mat 30 5 => q.1)
            (ContinuousLinearMap.fst ℝ (Mat 43 5) (Mat 30 5)) (R⁻¹ • P, S))
        have h4 : fderiv ℝ Φ (R⁻¹ • P, S) = D := hev.fderiv_eq.trans hD.fderiv
        rw [h4]
        exact hDw (u, w)
      · have hL : ContDiff ℝ ∞ (fun q : Mat 43 5 × Mat 30 5 => θ q.1 • q.1) :=
          (hθs.comp contDiff_fst).smul contDiff_fst
        obtain ⟨D, hD, hDw⟩ := frob_hasFDerivAt hbq
          (hL.contDiffAt.differentiableAt infty_ne_zero').hasFDerivAt
        have h4 : fderiv ℝ Φ (R⁻¹ • P, S) = D := by
          rw [hΦf]
          exact hD.fderiv
        have hw : D (u, w) = frobInner (b₀ S)
              (fderiv ℝ (fun q : Mat 43 5 × Mat 30 5 => θ q.1 • q.1) (R⁻¹ • P, S) (u, w))
            + frobInner (fderiv ℝ b₀ S w) (θ (R⁻¹ • P) • (R⁻¹ • P)) := hDw (u, w)
        have e2 : fderiv ℝ b₀ S w = 0 := by simp [hdz]
        rw [h4, hw, hz, e2]
        simp only [frob_zero_left]
    have hsc : R⁻¹ • (R • S) = S := by
      rw [smul_smul, mul_comm, hRR, one_smul]
    have hTM : T (blk P (R • S)) = (R⁻¹ • P, S) := by
      rw [hT, topL_blk, botL_blk, hsc]
    have hT2M : T2 (blk P (R • S)) = S := by
      rw [hT2, botL_blk, hsc]
    have p1 : HasFDerivAt (fun M : Mat 73 5 => F₀ (topL M)) ((fderiv ℝ F₀ P).comp topL)
        (blk P (R • S)) := by
      refine HasFDerivAt.comp (g := F₀) (f := topL) (blk P (R • S)) ?_ topL.hasFDerivAt
      rw [topL_blk]
      exact (hFs.contDiffAt.differentiableAt infty_ne_zero').hasFDerivAt
    have p2 : HasFDerivAt (fun M : Mat 73 5 => 1 / 2 * frobNormSq (botL M))
        ((frobB (R • S)).comp botL) (blk P (R • S)) := by
      refine HasFDerivAt.comp (g := fun S : Mat 30 5 => 1 / 2 * frobNormSq S) (f := botL)
        (blk P (R • S)) ?_ botL.hasFDerivAt
      rw [botL_blk]
      exact quad_hasFDerivAt (R • S)
    have p3 : HasFDerivAt (fun M : Mat 73 5 => Φ (T M))
        ((fderiv ℝ Φ (R⁻¹ • P, S)).comp T) (blk P (R • S)) := by
      refine HasFDerivAt.comp (g := Φ) (f := T) (blk P (R • S)) ?_ T.hasFDerivAt
      rw [hTM]
      exact (hΦ.contDiffAt.differentiableAt infty_ne_zero').hasFDerivAt
    have p4 : HasFDerivAt (fun M : Mat 73 5 => c₀ (T2 M)) ((fderiv ℝ c₀ S).comp T2)
        (blk P (R • S)) := by
      refine HasFDerivAt.comp (g := c₀) (f := T2) (blk P (R • S)) ?_ T2.hasFDerivAt
      rw [hT2M]
      exact (hc.contDiffAt.differentiableAt infty_ne_zero').hasFDerivAt
    have hsum : HasFDerivAt
        (fun M => (F₀ (topL M) + 1 / 2 * frobNormSq (botL M)) + (R * Φ (T M) + c₀ (T2 M)))
        (((fderiv ℝ F₀ P).comp topL + (frobB (R • S)).comp botL)
          + (R • (fderiv ℝ Φ (R⁻¹ • P, S)).comp T + (fderiv ℝ c₀ S).comp T2))
        (blk P (R • S)) := sum4_hasFDerivAt R p1 p2 p3 p4
    have val : ∀ E : Mat 73 5, fderiv ℝ
        (fun M => (F₀ (topL M) + 1 / 2 * frobNormSq (botL M)) + (R * Φ (T M) + c₀ (T2 M)))
        (blk P (R • S)) E
        = fderiv ℝ F₀ P (topL E) + frobInner (b₀ S) (topL E)
          + (frobInner (R • S) (botL E)
            + R⁻¹ * (frobInner (fderiv ℝ b₀ S (botL E)) P + fderiv ℝ c₀ S (botL E))) := by
      intro E
      rw [hsum.fderiv]
      have h1 : (((fderiv ℝ F₀ P).comp topL + (frobB (R • S)).comp botL)
          + (R • (fderiv ℝ Φ (R⁻¹ • P, S)).comp T + (fderiv ℝ c₀ S).comp T2)) E
          = (fderiv ℝ F₀ P (topL E) + frobB (R • S) (botL E))
            + (R * fderiv ℝ Φ (R⁻¹ • P, S) (T E) + fderiv ℝ c₀ S (T2 E)) :=
        sum4_apply _ _ _ _ R E
      have g1 : frobInner (b₀ S) (R⁻¹ • topL E) = R⁻¹ * frobInner (b₀ S) (topL E) :=
        frob_smul_right _ _ _
      have g2 : frobInner (fderiv ℝ b₀ S (R⁻¹ • botL E)) (R⁻¹ • P)
          = R⁻¹ * (R⁻¹ * frobInner (fderiv ℝ b₀ S (botL E)) P) := by
        rw [(fderiv ℝ b₀ S).map_smul, frob_smul_left, frob_smul_right]
      have g3 : fderiv ℝ c₀ S (R⁻¹ • botL E) = R⁻¹ * fderiv ℝ c₀ S (botL E) := by
        rw [(fderiv ℝ c₀ S).map_smul, smul_eq_mul]
      rw [h1, hT, hT2, key, frobB_apply, g1, g2, g3]
      linear_combination (frobInner (b₀ S) (topL E)
        + R⁻¹ * frobInner (fderiv ℝ b₀ S (botL E)) P) * hRR
    funext a j
    show fderiv ℝ
      (fun M => (F₀ (topL M) + 1 / 2 * frobNormSq (botL M)) + (R * Φ (T M) + c₀ (T2 M)))
      (blk P (R • S)) (Pi.single a (Pi.single j (1 : ℝ))) = _
    rw [val]
    by_cases h : a.1 < 43
    · rw [topL_single_lt a h, botL_single_lt a h, frob_single, map_zero, map_zero,
        frob_zero_left, frob_zero_right, add_zero, mul_zero, add_zero, add_zero]
      simp [blk, h, fluxOf]
    · rw [topL_single_ge a h, botL_single_ge a h, frob_single, map_zero, frob_zero_right,
        add_zero, zero_add]
      simp [blk, h, fluxOf]

/-! ### Regular set of the periodic solution -/

private lemma reg_of_not_sing {x : Fin 5 → ℝ} {t : ℝ} (ht : t ≤ 0)
    (h : ¬(distToSingSet (le_refl 5) x = 0 ∧ t = 0)) : 0 < norm5Sq (wrapPi x) - t := by
  have hnn := norm5Sq_nonneg (wrapPi x)
  rcases ht.lt_or_eq with hlt | h0
  · linarith
  · rcases hnn.lt_or_eq with hpos | hzero
    · linarith
    · exfalso
      refine h ⟨?_, h0⟩
      have hw : wrapPi x = 0 := eq_zero_of_norm5Sq hzero.ge
      obtain ⟨k, hk⟩ := exists_wrap x
      have hx : ∀ i : Fin 5, ((x i : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
        intro i
        refine (AddCircle.coe_eq_zero_iff (2 * Real.pi)).2 ⟨k i, ?_⟩
        have h1 := hk i
        rw [hw] at h1
        have h2 : (0 : ℝ) + 2 * Real.pi * (k i : ℝ) = x i := h1
        rw [zsmul_eq_mul]
        linarith
      have hs : ∑ i : Fin 5,
          ‖((x ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_refl 5)⟩ : ℝ) : AddCircle (2 * Real.pi))‖ ^ 2
            = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hx ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_refl 5)⟩, norm_zero]
        exact zero_pow two_ne_zero
      unfold distToSingSet
      rw [hs, Real.sqrt_zero]

/-- Construction of the periodic enlarged uniformly convex density $\widetilde F$ on
$\mathbb{R}^{73 \times 5}$ and the solution $u = (v, K z)$ on $\mathbb{T}^5 \times [-1, 0]$
(Section 2). -/
theorem exists_periodic_localization_5d
    (U : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ))
    (P G : (Fin 5 → ℝ) → Mat 43 5)
    (Tcorr : (Fin 5 → ℝ) → ℝ → Mat 43 5)
    (hU_smooth : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => U p.1 p.2)
      {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 - p.2})
    (_hP_smooth : ContDiff ℝ ∞ P)
    (hG_smooth : ContDiff ℝ ∞ G)
    (hT_smooth : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => Tcorr p.1 p.2)
      {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 ∧ 0 < norm5Sq p.1 - p.2})
    (_hDU : ∀ x t, 0 < norm5Sq x - t →
      spatialGradAt (fun y => U y t) x = rhoVal x t • P (simVec x t))
    (hdivG : ∀ x t, 0 < norm5Sq x - t →
      spatialDivAt (fun y => rhoVal y t • G (simVec y t)) x =
        (2 : ℝ) • deriv (fun τ => U x τ) t)
    (hTcorr : ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ →
      ∀ x t, 0 < norm5Sq x → 0 < norm5Sq x - t →
        spatialDivAt (fun y =>
          (χ (norm5 y) * rhoVal y t / 2) • G (simVec y t) +
          (deriv χ (norm5 y)) • Tcorr y t) x =
        χ (norm5 x) • deriv (fun τ => U x τ) t)
    (hparity : ∀ x t (a : Fin 43),
      U (-x) t a = if a.1 < 15 then -(U x t a) else U x t a)
    (lam₀ Lam₀ : ℝ) (F₀ : Mat 43 5 → ℝ)
    (hF₀ : IsUniformlyConvexDensity 43 5 F₀ lam₀ Lam₀)
    (hF₀_zero : fluxOf F₀ 0 = 0)
    (hF₀_realize : ∀ x t, norm5Sq x ≤ 1 → -1 ≤ t → t < 0 →
      fluxOf F₀ (spatialGradAt (fun y => U y t) x) = (rhoVal x t / 2) • G (simVec x t))
    (h_aux : ∀ (g : Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ),
      (∀ μ : Fin 6, ContDiff ℝ ∞ (g μ)) →
      (∀ (μ : Fin 6) (t : ℝ), IsPeriodic2Pi 5 (fun x => g μ (x, t))) →
      (∀ (μ : Fin 6) (t : ℝ), ∫ x in torusCell 5, g μ (x, t) = 0) →
      ∃ H : (Fin 5 → ℝ) × ℝ → Mat 30 5,
        ContDiff ℝ ∞ H ∧
        (∀ t : ℝ, IsPeriodic2Pi 5 (fun x => H (x, t))) ∧
        (∀ (x : Fin 5 → ℝ) (t : ℝ), spatialDivAt (fun y => H (y, t)) x = 0) ∧
        (∀ (x : Fin 5 → ℝ) (t : ℝ),
          (∀ j : Fin 5,
            frobInner (H (x, t)) (fun α i => partialX (fun y => heatGradZ y t α i) j x) =
              g ⟨j.1, by omega⟩ (x, t)) ∧
          frobInner (H (x, t)) (fun α i => deriv (fun s => heatGradZ x s α i) t) =
            g ⟨5, by omega⟩ (x, t))) :
    ∃ (lam Lam K : ℝ) (Ftilde : Mat 73 5 → ℝ)
      (u₀ : (Fin 5 → ℝ) → (Fin 73 → ℝ))
      (u : (Fin 5 → ℝ) → ℝ → (Fin 73 → ℝ)),
      0 < K ∧
      IsUniformlyConvexDensity 73 5 Ftilde lam Lam ∧
      ContDiff ℝ ∞ u₀ ∧
      IsPeriodic2Pi 5 u₀ ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic2Pi 5 (fun x => u x t)) ∧
      ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => u p.1 p.2)
        {p : (Fin 5 → ℝ) × ℝ |
          p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(distToSingSet (le_refl 5) p.1 = 0 ∧ p.2 = 0)} ∧
      (∀ x : Fin 5 → ℝ, u x (-1) = u₀ x) ∧
      -- Classical PDE away from t = 0
      (∀ x : Fin 5 → ℝ, ∀ t ∈ Set.Ico (-1 : ℝ) 0,
        deriv (fun s => u x s) t =
          spatialDivAt (fun y => fluxOf Ftilde (spatialGradAt (fun z => u z t) y)) x) ∧
      -- Exact block structure on torusCell 5
      (∀ x : Fin 5 → ℝ, norm5Sq x ≤ 1 / 4 → ∀ t ∈ Set.Icc (-1 : ℝ) 0, ¬(x = 0 ∧ t = 0) →
        ∀ a : Fin 43, u x t ⟨a.1, by omega⟩ = U x t a) ∧
      (∀ x : Fin 5 → ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ a : Fin 30,
        u x t ⟨43 + a.1, by omega⟩ = K * heatMode a x t) ∧
      -- Uniform bounds away from r < 1/2 and on the 30 heat components
      (∃ M : ℝ, 0 < M ∧
        (∀ x ∈ torusCell 5, ∀ t ∈ Set.Icc (-1 : ℝ) 0, 1 / 4 ≤ norm5Sq x →
          vecNorm (u x t) ≤ M ∧
          Real.sqrt (frobNormSq (spatialGradAt (fun y => u y t) x)) ≤ M) ∧
        (∀ x : Fin 5 → ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 0,
          vecNorm (fun a : Fin 30 => u x t ⟨43 + a.1, by omega⟩) ≤ M) ∧
        (∀ x ∈ torusCell 5, ∀ t ∈ Set.Icc (-1 : ℝ) 0, ¬(x = 0 ∧ t = 0) →
          ∀ a : Fin 43, |u x t ⟨a.1, by omega⟩| ≤ |U x t a| ∨ 1 / 4 ≤ norm5Sq x)) := by
  obtain ⟨v, B, hvper, hBper, hv, hB, hflux, hdiv, hpar, hvin, hvcell, Cv, hCv0, hCv⟩ :=
    exists_localized_field U G Tcorr hU_smooth hG_smooth hT_smooth hdivG hTcorr hparity F₀
      hF₀_zero hF₀_realize
  obtain ⟨b₀, c₀, H, R₀, hb, hbs, hc, hcs, hH, hHdiv, hext⟩ :=
    exists_heat_extensions F₀ hF₀.2.2.1 h_aux v B hvper hBper hv hB hflux hdiv hpar
      ⟨Cv, hCv0, hCv⟩
  obtain ⟨lam, Lam, K, Ftilde, hK, hconv, hFt⟩ :=
    exists_enlarged_density lam₀ Lam₀ F₀ hF₀ b₀ c₀ R₀ hb hbs hc hcs
  have hreg : ∀ x t, t < 0 → 0 < norm5Sq (wrapPi x) - t := fun x t ht => by
    have := norm5Sq_nonneg (wrapPi x)
    linarith
  have hfluxt : ∀ x t, -1 ≤ t → t < 0 →
      fluxOf Ftilde (spatialGradAt (fun z => uSol v K z t) x)
        = blk (B x t) (K • heatGradZ x t + K⁻¹ • H (x, t)) := by
    intro x t ht1 ht0
    obtain ⟨h1, h2, h3⟩ := hext x t ht1 ht0
    rw [uSol_grad, hFt _ _ h3, h1, add_sub_cancel]
    have e : (fun α i =>
        frobInner (fderiv ℝ b₀ (heatGradZ x t) (Pi.single α (Pi.single i (1 : ℝ))))
          (spatialGradAt (fun y => v y t) x) + fluxOf c₀ (heatGradZ x t) α i) = H (x, t) :=
      funext fun α => funext fun i => h2 α i
    rw [e]
  obtain ⟨Ch, hCh0, hCh⟩ := heat_bounds
  have hKC : 0 ≤ K * Ch := mul_nonneg hK.le hCh0
  have hcomp : ∀ (w z : ℝ), |z| ≤ Ch → w = K * z → |w| ≤ Cv + K * Ch := by
    intro w z hz hw
    rw [hw, abs_mul, abs_of_pos hK]
    have := mul_le_mul_of_nonneg_left hz hK.le
    linarith
  obtain ⟨S1, hS1, hS1'⟩ := exists_vecNorm_bound 73 (Cv + K * Ch)
  obtain ⟨S2, hS2, hS2'⟩ := exists_frobNorm_bound 73 5 (Cv + K * Ch)
  obtain ⟨S3, hS3, hS3'⟩ := exists_vecNorm_bound 30 (Cv + K * Ch)
  refine ⟨lam, Lam, K, Ftilde, fun x => uSol v K x (-1), uSol v K, hK, hconv, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, S1 + S2 + S3 + 1, by linarith, ?_, ?_, ?_⟩
  · -- smooth initial datum
    rw [contDiff_iff_contDiffAt]
    intro x
    have h1 := uSol_contDiffAt K (x, (-1 : ℝ)) (hv x (-1) (hreg x (-1) (by norm_num)))
    have h2 : ContDiffAt ℝ ∞ (fun y : Fin 5 → ℝ => (y, (-1 : ℝ))) x :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact ContDiffAt.comp (g := fun p : (Fin 5 → ℝ) × ℝ => uSol v K p.1 p.2)
      (f := fun y : Fin 5 → ℝ => (y, (-1 : ℝ))) x h1 h2
  · exact uSol_periodic K (-1) (hvper (-1))
  · exact fun t _ => uSol_periodic K t (hvper t)
  · intro p hp
    exact (uSol_contDiffAt K p
      (hv p.1 p.2 (reg_of_not_sing hp.1.2 hp.2))).contDiffWithinAt
  · exact fun x => rfl
  · intro x t ht
    have e : (fun y => fluxOf Ftilde (spatialGradAt (fun z => uSol v K z t) y))
        = fun y => blk (B y t) (K • heatGradZ y t + K⁻¹ • H (y, t)) :=
      funext fun y => hfluxt y t ht.1 ht.2
    rw [e]
    exact uSol_pde K x t (differentiableAt_time (hv x t (hreg x t ht.2))) (hdiv x t ht.2)
      hH (hHdiv x t)
  · intro x hx t _ _ a
    rw [uSol_inl, hvin x t hx]
  · intro x t _ a
    exact uSol_inr v K x t a _
  · intro x hx t ht h4
    obtain ⟨hv1, hv2⟩ := hCv x hx t ht h4
    constructor
    · refine (hS1' _ fun a => ?_).trans (by linarith)
      by_cases h : a.1 < 43
      · have e : uSol v K x t a = v x t ⟨a.1, h⟩ := dite_eq_left h
        rw [e]
        linarith [hv1 ⟨a.1, h⟩]
      · have e : uSol v K x t a = K * heatMode ⟨a.1 - 43, by omega⟩ x t := dite_eq_right h
        exact hcomp _ _ (hCh _ x t ht.1).1 e
    · refine (hS2' _ fun a j => ?_).trans (by linarith)
      rw [uSol_grad]
      by_cases h : a.1 < 43
      · have e : blk (spatialGradAt (fun y => v y t) x) (K • heatGradZ x t) a j
            = spatialGradAt (fun y => v y t) x ⟨a.1, h⟩ j := dite_eq_left h
        rw [e]
        linarith [hv2 ⟨a.1, h⟩ j]
      · have e : blk (spatialGradAt (fun y => v y t) x) (K • heatGradZ x t) a j
            = K * heatGradZ x t ⟨a.1 - 43, by omega⟩ j := dite_eq_right h
        exact hcomp _ _ ((hCh _ x t ht.1).2 j) e
  · intro x t ht
    refine (hS3' _ fun a => ?_).trans (by linarith)
    exact hcomp _ _ (hCh a x t ht.1).1 (uSol_inr v K x t a _)
  · intro x hx t _ _ a
    left
    rw [uSol_inl]
    exact hvcell x hx t a

end GradientFlowBlowup5D
