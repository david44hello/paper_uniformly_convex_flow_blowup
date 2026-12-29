-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib

/-!
# Proof of Lemma 2.2: Divergence-Free Auxiliary Flux via 30 Heat Modes (§2.1)

Constructs a smooth $(2\pi\mathbb{Z})^5$-periodic $30 \times 5$ matrix field $H$ with
$\operatorname{div} H = 0$ and $H : \partial_\mu Z = g_\mu$ for all space-time indices $\mu$,
given smooth periodic zero-mean scalar fields $g_\mu$.

The construction is completely elementary:
1. Smooth $2\pi$-periodic divergence right inverse via 5-fold coordinate slice averaging and
   1D periodic antiderivatives (`sliceAvg`, `sliceAntideriv`).
2. Trace-free adjustment via pairwise 2D curl blocks $D^{(a,b)}(\phi)$ whose trace is $\partial_b\phi$.
3. Explicit closed-form skew-symmetric potential $Q^\alpha_{ij}$ built from the first 18 heat modes
   ($k \in \{e_0,\dots,e_4, e_0+e_1,\dots,e_0+e_4\}$), using $\cos^2 + \sin^2 = 1$ orthogonality
   to decouple spatial and time contractions with zero matrix inversion.
4. $H^\alpha_i = \sum_j \partial_j Q^\alpha_{ij}$, giving $\operatorname{div} H = 0$ and
   $H : \partial_\mu Z = g_\mu$ by skew-symmetry and symmetry of mixed partials.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

namespace GradientFlowBlowup5D

/-! ### 1. Parametric smoothness of fixed-endpoint interval integrals -/

private lemma contDiff_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ => x k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).contDiff

private lemma clm_sum_apply {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (L : ι → E →L[ℝ] F) (v : E) :
    (∑ i ∈ s, L i) v = ∑ i ∈ s, L i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (L a v + ·) ih

private lemma contDiff_intervalIntegral_nat {H E : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) :
    ∀ (n : ℕ) (F : H → ℝ → E),
      ContDiff ℝ ∞ (Function.uncurry F) →
      ContDiff ℝ n (fun x => ∫ t in a..b, F x t)
  | 0, F, hF => by
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF.continuous a b
  | n + 1, F, hF => by
    let F' : H → ℝ → (H →L[ℝ] E) := fun x t =>
      (fderiv ℝ (Function.uncurry F) (x, t)).comp (ContinuousLinearMap.inl ℝ H ℝ)
    have hF'_smooth : ContDiff ℝ ∞ (Function.uncurry F') := by
      have h1 : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry F)) :=
        hF.fderiv_right (m := ∞) (by simp)
      have hcomp : ContDiff ℝ ∞ (fun L : (H × ℝ →L[ℝ] E) =>
          L.comp (ContinuousLinearMap.inl ℝ H ℝ)) :=
        ((ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip
          (ContinuousLinearMap.inl ℝ H ℝ)).contDiff
      exact hcomp.comp h1
    have hhas : ∀ x₀ : H,
        HasFDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
      intro x₀
      have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.uIcc a b) :=
        (isCompact_closedBall x₀ 1).prod isCompact_uIcc
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_smooth.continuous.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (s := Metric.closedBall x₀ 1) (bound := fun _ => M)
        (Metric.closedBall_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · refine Filter.Eventually.of_forall fun x => ?_
        exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
      · exact (hF'_smooth.continuous.comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t ht x hx => ?_
        exact hM (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩
      · refine Filter.Eventually.of_forall fun t _ x _ => ?_
        have hd : DifferentiableAt ℝ (Function.uncurry F) (x, t) :=
          (hF.differentiable (by simp)) (x, t)
        exact hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
    have hdiff : Differentiable ℝ (fun x => ∫ t in a..b, F x t) :=
      fun x => (hhas x).differentiableAt
    have hfderiv : fderiv ℝ (fun x => ∫ t in a..b, F x t) = fun x => ∫ t in a..b, F' x t := by
      funext x
      exact (hhas x).fderiv
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨hdiff, ⟨fun h => absurd h (by simp), ?_⟩⟩
    rw [hfderiv]
    exact contDiff_intervalIntegral_nat a b n F' hF'_smooth

private lemma contDiff_intervalIntegral {H E : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (F : H → ℝ → E) (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, F x t) :=
  contDiff_infty.2 fun n => contDiff_intervalIntegral_nat a b n F hF

/-! ### 2. Basic `partialX` calculus and Clairaut symmetry -/

private lemma partialX_eq_deriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    partialX f j x = deriv (fun s : ℝ => f (x + s • Pi.single j (1 : ℝ))) 0 := by
  unfold partialX
  have hγ : HasDerivAt (fun s : ℝ => x + s • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
  have h0 : x + (0 : ℝ) • Pi.single j (1 : ℝ) = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
    rw [h0]; exact hf.hasFDerivAt
  have hcomp := hf'.comp_hasDerivAt 0 hγ
  exact hcomp.deriv.symm

private lemma partialX_const {n : ℕ} (c : ℝ) (j : Fin n) (x : Fin n → ℝ) :
    partialX (fun _ : Fin n → ℝ => c) j x = 0 := by
  unfold partialX
  simp

private lemma partialX_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    partialX (fun y => f y - g y) j x = partialX f j x - partialX g j x := by
  unfold partialX
  rw [fderiv_fun_sub hf hg]
  rfl

private lemma partialX_neg {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) :
    partialX (fun y => -f y) j x = -partialX f j x := by
  unfold partialX
  rw [fderiv_fun_neg]
  rfl

private lemma partialX_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    partialX (fun y => f y * g y) j x =
      partialX f j x * g x + f x * partialX g j x := by
  unfold partialX
  have h : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [h]
  change f x * fderiv ℝ g x (Pi.single j (1 : ℝ)) + g x * fderiv ℝ f x (Pi.single j (1 : ℝ)) = _
  ring

private lemma partialX_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin n) :
    partialX (fun y => ∑ i ∈ s, f i y) j x = ∑ i ∈ s, partialX (f i) j x := by
  unfold partialX
  rw [fderiv_fun_sum hf]
  exact clm_sum_apply s (fun i => fderiv ℝ (f i) x) (Pi.single j (1 : ℝ))

private lemma contDiff_partialX {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : Fin n) :
    ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => partialX (fun y => f (y, p.2)) j p.1) := by
  have heq : (fun p : (Fin n → ℝ) × ℝ => partialX (fun y => f (y, p.2)) j p.1) =
      fun p => fderiv ℝ f p (Pi.single j (1 : ℝ), (0 : ℝ)) := by
    funext ⟨x, t⟩
    have hd : DifferentiableAt ℝ f (x, t) := (hf.differentiable (by simp)) (x, t)
    have hcomp : HasFDerivAt (fun y : Fin n → ℝ => f (y, t))
        ((fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) x :=
      hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
    unfold partialX
    rw [hcomp.fderiv]
    rfl
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ), (0 : ℝ))).contDiff).comp
    (hf.fderiv_right (m := ∞) (by simp))

private lemma isPeriodic2Pi_partialX {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hper : IsPeriodic2Pi n f) (j : Fin n) :
    IsPeriodic2Pi n (fun x => partialX f j x) := by
  intro x k
  let a : Fin n → ℝ := fun i => 2 * Real.pi * (k i : ℝ)
  have hcomp : (fun y => f (y + a)) = f := by
    funext y
    exact hper y k
  have h : fderiv ℝ (fun y => f (y + a)) x = fderiv ℝ f (x + a) :=
    fderiv_comp_add_right a
  rw [hcomp] at h
  change fderiv ℝ f (x + a) (Pi.single j (1 : ℝ)) = fderiv ℝ f x (Pi.single j (1 : ℝ))
  rw [← h]

private lemma partialX_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin n) (x : Fin n → ℝ) :
    partialX (fun y => partialX f i y) j x = partialX (fun y => partialX f j y) i x := by
  have h1 : ∀ a b : Fin n,
      partialX (fun y => partialX f a y) b x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single b (1 : ℝ)) (Pi.single a (1 : ℝ)) := by
    intro a b
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
    have hcomp : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single a (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).hasFDerivAt.comp x hfd.hasFDerivAt
    unfold partialX
    rw [hcomp.fderiv]
    rfl
  rw [h1 i j, h1 j i]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))

/-! ### 3. Elementary 5D periodic divergence right inverse (zero Fourier) -/

private noncomputable def sliceAvg (k : Fin 5) (h : (Fin 5 → ℝ) × ℝ → ℝ) :
    (Fin 5 → ℝ) × ℝ → ℝ :=
  fun p => (2 * Real.pi)⁻¹ * ∫ y in (-Real.pi)..Real.pi, h (Function.update p.1 k y, p.2)

private noncomputable def sliceAntideriv (k : Fin 5) (h : (Fin 5 → ℝ) × ℝ → ℝ) :
    (Fin 5 → ℝ) × ℝ → ℝ :=
  fun p => ∫ y in (0 : ℝ)..(p.1 k), h (Function.update p.1 k y, p.2)

private lemma continuous_update_slice (x : Fin 5 → ℝ) (k : Fin 5) :
    Continuous (fun y : ℝ => Function.update x k y) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = k
  · subst hi
    have : (fun y : ℝ => Function.update x i y i) = id := funext fun y => Function.update_self i y x
    rw [this]
    exact continuous_id
  · have : (fun y : ℝ => Function.update x k y i) = fun _ => x i :=
      funext fun y => Function.update_of_ne hi y x
    rw [this]
    exact continuous_const

private lemma contDiff_update_coord (k : Fin 5) :
    ContDiff ℝ ∞ (fun q : ((Fin 5 → ℝ) × ℝ) × ℝ => Function.update q.1.1 k q.2) := by
  refine contDiff_pi.2 fun i => ?_
  by_cases hi : i = k
  · subst hi
    have : (fun q : ((Fin 5 → ℝ) × ℝ) × ℝ => Function.update q.1.1 i q.2 i) = fun q => q.2 :=
      funext fun q => Function.update_self i q.2 q.1.1
    rw [this]
    exact contDiff_snd
  · have : (fun q : ((Fin 5 → ℝ) × ℝ) × ℝ => Function.update q.1.1 k q.2 i) =
        fun q => q.1.1 i := funext fun q => Function.update_of_ne hi q.2 q.1.1
    rw [this]
    exact (contDiff_coord i).comp (contDiff_fst.comp contDiff_fst)

private lemma contDiff_sliceAvg (k : Fin 5) {h : (Fin 5 → ℝ) × ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (sliceAvg k h) := by
  unfold sliceAvg
  refine contDiff_const.mul ?_
  refine contDiff_intervalIntegral (-Real.pi) Real.pi
    (fun (p : (Fin 5 → ℝ) × ℝ) (y : ℝ) => h (Function.update p.1 k y, p.2)) ?_
  exact hh.comp ((contDiff_update_coord k).prodMk (contDiff_snd.comp contDiff_fst))

private lemma sliceAvg_idem (k : Fin 5) (h : (Fin 5 → ℝ) × ℝ → ℝ) :
    sliceAvg k (sliceAvg k h) = sliceAvg k h := by
  funext ⟨x, t⟩
  unfold sliceAvg
  dsimp only
  simp_rw [Function.update_idem]
  rw [intervalIntegral.integral_const (a := -Real.pi) (b := Real.pi), smul_eq_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

private lemma isPeriodic2Pi_sliceAvg (k : Fin 5) {h : (Fin 5 → ℝ) × ℝ → ℝ}
    (hper : ∀ t, IsPeriodic2Pi 5 (fun x => h (x, t))) (t : ℝ) :
    IsPeriodic2Pi 5 (fun x => sliceAvg k h (x, t)) := by
  intro x m
  show (2 * Real.pi)⁻¹ * ∫ y in (-Real.pi)..Real.pi,
      h (Function.update (fun i => x i + 2 * Real.pi * (m i : ℝ)) k y, t) =
    (2 * Real.pi)⁻¹ * ∫ y in (-Real.pi)..Real.pi, h (Function.update x k y, t)
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hup : Function.update (fun i => x i + 2 * Real.pi * (m i : ℝ)) k y =
      fun i => Function.update x k y i + 2 * Real.pi * (Function.update m k 0 i : ℝ) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [hup]
  exact hper t (Function.update x k y) (Function.update m k 0)

private lemma contDiff_sliceAntideriv (k : Fin 5) {h : (Fin 5 → ℝ) × ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (sliceAntideriv k h) := by
  have heq : sliceAntideriv k h = fun p =>
      p.1 k * ∫ u in (0 : ℝ)..1, h (Function.update p.1 k (u * p.1 k), p.2) := by
    funext ⟨x, t⟩
    unfold sliceAntideriv
    by_cases hc : x k = 0
    · simp [hc]
    · have hsub := intervalIntegral.integral_comp_mul_right
        (fun y => h (Function.update x k y, t)) hc (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at hsub
      rw [hsub, mul_inv_cancel_left₀ hc]
  rw [heq]
  have hcoord : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => p.1 k) :=
    (contDiff_coord k).comp contDiff_fst
  refine hcoord.mul ?_
  refine contDiff_intervalIntegral (0 : ℝ) 1
    (fun (p : (Fin 5 → ℝ) × ℝ) (u : ℝ) => h (Function.update p.1 k (u * p.1 k), p.2)) ?_
  have harg : ContDiff ℝ ∞ (fun q : ((Fin 5 → ℝ) × ℝ) × ℝ =>
      Function.update q.1.1 k (q.2 * q.1.1 k)) := by
    refine contDiff_pi.2 fun i => ?_
    by_cases hi : i = k
    · subst hi
      have : (fun q : ((Fin 5 → ℝ) × ℝ) × ℝ => Function.update q.1.1 i (q.2 * q.1.1 i) i) =
          fun q => q.2 * q.1.1 i := funext fun q => Function.update_self i _ q.1.1
      rw [this]
      exact contDiff_snd.mul ((contDiff_coord i).comp (contDiff_fst.comp contDiff_fst))
    · have : (fun q : ((Fin 5 → ℝ) × ℝ) × ℝ =>
          Function.update q.1.1 k (q.2 * q.1.1 k) i) = fun q => q.1.1 i :=
        funext fun q => Function.update_of_ne hi _ q.1.1
      rw [this]
      exact (contDiff_coord i).comp (contDiff_fst.comp contDiff_fst)
  exact hh.comp (harg.prodMk (contDiff_snd.comp contDiff_fst))

private lemma partialX_sliceAntideriv (k : Fin 5) {h : (Fin 5 → ℝ) × ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (x : Fin 5 → ℝ) (t : ℝ) :
    partialX (fun y => sliceAntideriv k h (y, t)) k x = h (x, t) := by
  have hd : DifferentiableAt ℝ (fun y => sliceAntideriv k h (y, t)) x :=
    ((contDiff_sliceAntideriv k hh).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) x
  rw [partialX_eq_deriv hd k]
  have hfun : (fun s : ℝ => sliceAntideriv k h (x + s • Pi.single k (1 : ℝ), t)) =
      fun s => ∫ y in (0 : ℝ)..(x k + s), h (Function.update x k y, t) := by
    funext s
    unfold sliceAntideriv
    dsimp only
    have h1 : (x + s • (Pi.single k (1 : ℝ) : Fin 5 → ℝ)) k = x k + s := by simp
    have h2 : ∀ y, Function.update (x + s • (Pi.single k (1 : ℝ) : Fin 5 → ℝ)) k y =
        Function.update x k y := by
      intro y
      funext i
      by_cases hi : i = k
      · subst hi; simp
      · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    rw [h1]
    simp_rw [h2]
  rw [hfun]
  have hcont : Continuous (fun y : ℝ => h (Function.update x k y, t)) :=
    hh.continuous.comp ((continuous_update_slice x k).prodMk continuous_const)
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable (0 : ℝ) (x k))
    (hcont.stronglyMeasurableAtFilter volume (nhds (x k)))
    hcont.continuousAt
  have hadd0 : x k + (0 : ℝ) = x k := add_zero (x k)
  rw [← hadd0] at hint
  have hcomp : HasDerivAt (fun s : ℝ => ∫ y in (0 : ℝ)..(x k + s), h (Function.update x k y, t))
      (h (Function.update x k (x k + 0), t) * 1) 0 :=
    hint.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x k))
  simpa [Function.update_eq_self] using hcomp.deriv

private lemma intervalIntegral_add_two_pi_int {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Function.Periodic f (2 * Real.pi))
    (hzero : ∫ y in (-Real.pi)..Real.pi, f y = 0) (a : ℝ) (n : ℤ) :
    ∫ y in (0 : ℝ)..(a + 2 * Real.pi * (n : ℝ)), f y = ∫ y in (0 : ℝ)..a, f y := by
  have hstep : ∀ c : ℝ, ∫ y in c..(c + 2 * Real.pi), f y = 0 := by
    intro c
    have h1 := hper.intervalIntegral_add_eq c (-Real.pi)
    have h2 : (-Real.pi : ℝ) + 2 * Real.pi = Real.pi := by ring
    rw [h2, hzero] at h1
    exact h1
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    have hadd : a + 2 * Real.pi * ((k : ℝ) + 1) = (a + 2 * Real.pi * (k : ℝ)) + 2 * Real.pi := by
      ring
    rw [hadd]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := a + 2 * Real.pi * (k : ℝ))
      (c := (a + 2 * Real.pi * (k : ℝ)) + 2 * Real.pi)
      (hf.intervalIntegrable (μ := volume) _ _) (hf.intervalIntegrable (μ := volume) _ _)
    rw [← hsplit, hstep, add_zero, ih]
  | pred k ih =>
    push_cast at ih ⊢
    have hsub : a + 2 * Real.pi * (-(k : ℝ) - 1) + 2 * Real.pi = a + 2 * Real.pi * (-(k : ℝ)) := by
      ring
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := a + 2 * Real.pi * (-(k : ℝ) - 1))
      (c := a + 2 * Real.pi * (-(k : ℝ) - 1) + 2 * Real.pi)
      (hf.intervalIntegrable (μ := volume) _ _) (hf.intervalIntegrable (μ := volume) _ _)
    rw [hstep, add_zero, hsub] at h1
    rw [h1]
    exact ih

private lemma isPeriodic2Pi_sliceAntideriv (k : Fin 5) {h : (Fin 5 → ℝ) × ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hper : ∀ t, IsPeriodic2Pi 5 (fun x => h (x, t)))
    (havg : ∀ x t, sliceAvg k h (x, t) = 0) (t : ℝ) :
    IsPeriodic2Pi 5 (fun x => sliceAntideriv k h (x, t)) := by
  intro x m
  unfold sliceAntideriv
  have hup : ∀ y, Function.update (fun i => x i + 2 * Real.pi * (m i : ℝ)) k y =
      fun i => Function.update x k y i + 2 * Real.pi * (Function.update m k 0 i : ℝ) := by
    intro y
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have hcongr : ∀ y, h (Function.update (fun i => x i + 2 * Real.pi * (m i : ℝ)) k y, t) =
      h (Function.update x k y, t) := fun y => by
    rw [hup y]
    exact hper t (Function.update x k y) (Function.update m k 0)
  simp_rw [hcongr]
  let f : ℝ → ℝ := fun y => h (Function.update x k y, t)
  have hf_cont : Continuous f :=
    hh.continuous.comp ((continuous_update_slice x k).prodMk continuous_const)
  have hf_per : Function.Periodic f (2 * Real.pi) := by
    intro y
    show h (Function.update x k (y + 2 * Real.pi), t) = h (Function.update x k y, t)
    let e : Fin 5 → ℤ := Pi.single k 1
    have hshift : Function.update x k (y + 2 * Real.pi) =
        fun i => Function.update x k y i + 2 * Real.pi * (e i : ℝ) := by
      funext i
      by_cases hi : i = k
      · subst hi; simp [e]
      · simp [e, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    rw [hshift]
    exact hper t (Function.update x k y) e
  have hf_zero : ∫ y in (-Real.pi)..Real.pi, f y = 0 := by
    have h0 := havg x t
    unfold sliceAvg at h0
    have hpi : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact (mul_eq_zero.mp h0).resolve_left hpi
  exact intervalIntegral_add_two_pi_int hf_cont hf_per hf_zero (x k) (m k)

private lemma integral_torusCell_eq_iterated {f : (Fin 5 → ℝ) → ℝ} (hf : Continuous f) :
    ∫ x in torusCell 5, f x =
      ∫ x₄ in (-Real.pi)..Real.pi,
      ∫ x₃ in (-Real.pi)..Real.pi,
      ∫ x₂ in (-Real.pi)..Real.pi,
      ∫ x₁ in (-Real.pi)..Real.pi,
      ∫ x₀ in (-Real.pi)..Real.pi,
        f ![x₀, x₁, x₂, x₃, x₄] := by
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  simp_rw [intervalIntegral.integral_of_le hle]
  let s : Set ℝ := Set.Ioc (-Real.pi) Real.pi
  have hs : MeasurableSet s := measurableSet_Ioc
  have hstep : ∀ {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ), Continuous g →
      ∫ x in Set.pi Set.univ (fun _ : Fin (n + 1) => s), g x =
        ∫ y in Set.pi Set.univ (fun _ : Fin n => s),
          ∫ x₀ in s, g (Fin.cons x₀ y) := by
    intro n g hg
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hpre : e ⁻¹' (s ×ˢ Set.pi Set.univ (fun _ : Fin n => s)) =
        Set.pi Set.univ (fun _ : Fin (n + 1) => s) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨h0, hrest⟩ i
        refine Fin.cases h0 (fun j => hrest j) i
      · intro hx
        exact ⟨hx 0, fun j => hx j.succ⟩
    rw [← hpre]
    have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2))
      (s ×ˢ Set.pi Set.univ (fun _ : Fin n => s))
    have hcomp : ∀ x : Fin (n + 1) → ℝ, g (Fin.cons (e x).1 (e x).2) = g x := by
      intro x
      congr 1
      ext i
      refine Fin.cases rfl (fun j => rfl) i
    simp_rw [hcomp] at h1
    rw [h1, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm]
    have hcompact : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ
        Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi)) :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hsub : s ×ˢ Set.pi Set.univ (fun _ : Fin n => s) ⊆
        Set.Icc (-Real.pi) Real.pi ×ˢ
          Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
      Set.prod_mono Set.Ioc_subset_Icc_self (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
    have hg_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2)) :=
      hg.comp (continuous_pi fun i => Fin.cases continuous_fst
        (fun j => (continuous_apply j).comp continuous_snd) i)
    rw [Measure.prod_restrict]
    exact (hg_cont.continuousOn.integrableOn_compact hcompact).mono_set hsub
  unfold torusCell
  rw [hstep f hf]
  have h1 : ∀ y : Fin 4 → ℝ,
      ∫ x₀ in s, f (Fin.cons x₀ y) = ∫ x₀ in s, f ![x₀, y 0, y 1, y 2, y 3] := by
    intro y
    refine setIntegral_congr_fun hs fun x₀ _ => ?_
    congr 1; ext i; fin_cases i <;> rfl
  simp_rw [h1]
  have hcont_i : ∀ {m : ℕ} (F : (Fin m → ℝ) → ℝ → ℝ), Continuous (Function.uncurry F) →
      Continuous (fun y : Fin m → ℝ => ∫ x in s, F y x) := by
    intro m F hF
    have : (fun y : Fin m → ℝ => ∫ x in s, F y x) = fun y => ∫ x in (-Real.pi)..Real.pi, F y x :=
      funext fun y => (intervalIntegral.integral_of_le hle).symm
    rw [this]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF (-Real.pi) Real.pi
  have hc4 : Continuous (fun y : Fin 4 → ℝ => ∫ x₀ in s, f ![x₀, y 0, y 1, y 2, y 3]) := by
    refine hcont_i (fun y x₀ => f ![x₀, y 0, y 1, y 2, y 3]) ?_
    exact hf.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_snd
      · exact (continuous_apply 0).comp continuous_fst
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
      · exact (continuous_apply 3).comp continuous_fst)
  rw [hstep _ hc4]
  have h2 : ∀ y : Fin 3 → ℝ,
      ∫ x₁ in s, ∫ x₀ in s,
        f ![x₀, (Fin.cons x₁ y : Fin 4 → ℝ) 0, (Fin.cons x₁ y : Fin 4 → ℝ) 1,
            (Fin.cons x₁ y : Fin 4 → ℝ) 2, (Fin.cons x₁ y : Fin 4 → ℝ) 3] =
      ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, y 0, y 1, y 2] := fun y =>
    setIntegral_congr_fun hs fun x₁ _ => setIntegral_congr_fun hs fun x₀ _ => rfl
  simp_rw [h2]
  have hc3 : Continuous (fun y : Fin 3 → ℝ =>
      ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, y 0, y 1, y 2]) := by
    refine hcont_i (fun y x₁ => ∫ x₀ in s, f ![x₀, x₁, y 0, y 1, y 2]) ?_
    change Continuous (fun p : (Fin 3 → ℝ) × ℝ => ∫ x₀ in s, f ![x₀, p.2, p.1 0, p.1 1, p.1 2])
    have heq3 : (fun p : (Fin 3 → ℝ) × ℝ => ∫ x₀ in s, f ![x₀, p.2, p.1 0, p.1 1, p.1 2]) =
        fun p => ∫ x₀ in (-Real.pi)..Real.pi, f ![x₀, p.2, p.1 0, p.1 1, p.1 2] :=
      funext fun p => (intervalIntegral.integral_of_le hle).symm
    rw [heq3]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-Real.pi) Real.pi
    exact hf.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_snd
      · exact continuous_snd.comp continuous_fst
      · exact (continuous_apply 0).comp (continuous_fst.comp continuous_fst)
      · exact (continuous_apply 1).comp (continuous_fst.comp continuous_fst)
      · exact (continuous_apply 2).comp (continuous_fst.comp continuous_fst))
  rw [hstep _ hc3]
  have h3 : ∀ y : Fin 2 → ℝ,
      ∫ x₂ in s, ∫ x₁ in s, ∫ x₀ in s,
        f ![x₀, x₁, (Fin.cons x₂ y : Fin 3 → ℝ) 0, (Fin.cons x₂ y : Fin 3 → ℝ) 1,
            (Fin.cons x₂ y : Fin 3 → ℝ) 2] =
      ∫ x₂ in s, ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, x₂, y 0, y 1] := fun y =>
    setIntegral_congr_fun hs fun x₂ _ => setIntegral_congr_fun hs fun x₁ _ =>
      setIntegral_congr_fun hs fun x₀ _ => rfl
  simp_rw [h3]
  have hc2 : Continuous (fun y : Fin 2 → ℝ =>
      ∫ x₂ in s, ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, x₂, y 0, y 1]) := by
    refine hcont_i (fun y x₂ => ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, x₂, y 0, y 1]) ?_
    change Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
      ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, p.2, p.1 0, p.1 1])
    have heq2 : (fun p : (Fin 2 → ℝ) × ℝ => ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, p.2, p.1 0, p.1 1]) =
        fun p => ∫ x₁ in (-Real.pi)..Real.pi,
          ∫ x₀ in (-Real.pi)..Real.pi, f ![x₀, x₁, p.2, p.1 0, p.1 1] := by
      funext p
      simp_rw [intervalIntegral.integral_of_le hle]
      rfl
    rw [heq2]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-Real.pi) Real.pi
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-Real.pi) Real.pi
    exact hf.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_snd
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
      · exact (continuous_apply 0).comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
      · exact (continuous_apply 1).comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))
  rw [hstep _ hc2]
  have h4 : ∀ y : Fin 1 → ℝ,
      ∫ x₃ in s, ∫ x₂ in s, ∫ x₁ in s, ∫ x₀ in s,
        f ![x₀, x₁, x₂, (Fin.cons x₃ y : Fin 2 → ℝ) 0, (Fin.cons x₃ y : Fin 2 → ℝ) 1] =
      ∫ x₃ in s, ∫ x₂ in s, ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, x₂, x₃, y 0] := fun y =>
    setIntegral_congr_fun hs fun x₃ _ => setIntegral_congr_fun hs fun x₂ _ =>
      setIntegral_congr_fun hs fun x₁ _ => setIntegral_congr_fun hs fun x₀ _ => rfl
  simp_rw [h4]
  have hc1 : Continuous (fun y : Fin 1 → ℝ =>
      ∫ x₃ in s, ∫ x₂ in s, ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, x₂, x₃, y 0]) := by
    refine hcont_i (fun y x₃ => ∫ x₂ in s, ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, x₂, x₃, y 0]) ?_
    change Continuous (fun p : (Fin 1 → ℝ) × ℝ =>
      ∫ x₂ in s, ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, x₂, p.2, p.1 0])
    have heq1 : (fun p : (Fin 1 → ℝ) × ℝ =>
        ∫ x₂ in s, ∫ x₁ in s, ∫ x₀ in s, f ![x₀, x₁, x₂, p.2, p.1 0]) =
        fun p => ∫ x₂ in (-Real.pi)..Real.pi,
          ∫ x₁ in (-Real.pi)..Real.pi,
            ∫ x₀ in (-Real.pi)..Real.pi, f ![x₀, x₁, x₂, p.2, p.1 0] := by
      funext p
      simp_rw [intervalIntegral.integral_of_le hle]
      rfl
    rw [heq1]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-Real.pi) Real.pi
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-Real.pi) Real.pi
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-Real.pi) Real.pi
    exact hf.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_snd
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
      · exact (continuous_apply 0).comp
          (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))))
  rw [hstep _ hc1]
  have hfin0 : Set.pi Set.univ (fun _ : Fin 0 => s) = Set.univ := by ext y; simp
  rw [hfin0, Measure.restrict_univ, integral_unique]
  have hv0 : volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
    have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ : Fin 0 => Set.univ) := by
      ext y; simp
    rw [Measure.real_def, hu, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp
  rw [hv0, one_smul]
  rfl

private lemma five_sliceAvg_eq_mean {f : (Fin 5 → ℝ) × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Fin 5 → ℝ) (t : ℝ) :
    sliceAvg 4 (sliceAvg 3 (sliceAvg 2 (sliceAvg 1 (sliceAvg 0 f)))) (x, t) =
      ((2 * Real.pi)⁻¹ ^ 5) * ∫ y in torusCell 5, f (y, t) := by
  have hcont : Continuous (fun y => f (y, t)) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  rw [integral_torusCell_eq_iterated hcont]
  unfold sliceAvg
  simp only [intervalIntegral.integral_const_mul]
  have hvec : ∀ x₄ x₃ x₂ x₁ x₀ : ℝ,
      Function.update (Function.update (Function.update (Function.update (Function.update x 4 x₄)
        3 x₃) 2 x₂) 1 x₁) 0 x₀ = ![x₀, x₁, x₂, x₃, x₄] := by
    intro x₄ x₃ x₂ x₁ x₀
    ext i
    fin_cases i <;> rfl
  simp_rw [hvec]
  ring

private lemma exists_div_right_inv
    (f : (Fin 5 → ℝ) × ℝ → ℝ)
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_per : ∀ t, IsPeriodic2Pi 5 (fun x => f (x, t)))
    (hf_mean : ∀ t, ∫ x in torusCell 5, f (x, t) = 0) :
    ∃ v : Fin 5 → (Fin 5 → ℝ) × ℝ → ℝ,
      (∀ k, ContDiff ℝ ∞ (v k)) ∧
      (∀ k t, IsPeriodic2Pi 5 (fun x => v k (x, t))) ∧
      (∀ x t, ∑ k : Fin 5, partialX (fun y => v k (y, t)) k x = f (x, t)) := by
  let f₀ := f
  let f₁ := sliceAvg 0 f₀
  let f₂ := sliceAvg 1 f₁
  let f₃ := sliceAvg 2 f₂
  let f₄ := sliceAvg 3 f₃
  let f₅ := sliceAvg 4 f₄
  have hf₀_sm : ContDiff ℝ ∞ f₀ := hf_smooth
  have hf₁_sm : ContDiff ℝ ∞ f₁ := contDiff_sliceAvg 0 hf₀_sm
  have hf₂_sm : ContDiff ℝ ∞ f₂ := contDiff_sliceAvg 1 hf₁_sm
  have hf₃_sm : ContDiff ℝ ∞ f₃ := contDiff_sliceAvg 2 hf₂_sm
  have hf₄_sm : ContDiff ℝ ∞ f₄ := contDiff_sliceAvg 3 hf₃_sm
  have hf₅_sm : ContDiff ℝ ∞ f₅ := contDiff_sliceAvg 4 hf₄_sm
  have hf₅_zero : ∀ p, f₅ p = 0 := fun ⟨x, t⟩ => by
    show sliceAvg 4 (sliceAvg 3 (sliceAvg 2 (sliceAvg 1 (sliceAvg 0 f)))) (x, t) = 0
    rw [five_sliceAvg_eq_mean hf_smooth, hf_mean t, mul_zero]
  have hf₀_per : ∀ t, IsPeriodic2Pi 5 (fun x => f₀ (x, t)) := hf_per
  have hf₁_per : ∀ t, IsPeriodic2Pi 5 (fun x => f₁ (x, t)) := isPeriodic2Pi_sliceAvg 0 hf₀_per
  have hf₂_per : ∀ t, IsPeriodic2Pi 5 (fun x => f₂ (x, t)) := isPeriodic2Pi_sliceAvg 1 hf₁_per
  have hf₃_per : ∀ t, IsPeriodic2Pi 5 (fun x => f₃ (x, t)) := isPeriodic2Pi_sliceAvg 2 hf₂_per
  have hf₄_per : ∀ t, IsPeriodic2Pi 5 (fun x => f₄ (x, t)) := isPeriodic2Pi_sliceAvg 3 hf₃_per
  have hf₅_per : ∀ t, IsPeriodic2Pi 5 (fun x => f₅ (x, t)) := isPeriodic2Pi_sliceAvg 4 hf₄_per
  have havg_sub : ∀ (k : Fin 5) (h : (Fin 5 → ℝ) × ℝ → ℝ), ContDiff ℝ ∞ h →
      ∀ x t, sliceAvg k (fun p => h p - sliceAvg k h p) (x, t) = 0 := by
    intro k h hh x t
    have hcont1 : Continuous (fun y => h (Function.update x k y, t)) :=
      hh.continuous.comp ((continuous_update_slice x k).prodMk continuous_const)
    have hcont2 : Continuous (fun y => sliceAvg k h (Function.update x k y, t)) :=
      (contDiff_sliceAvg k hh).continuous.comp ((continuous_update_slice x k).prodMk continuous_const)
    change (2 * Real.pi)⁻¹ *
      ∫ y in (-Real.pi)..Real.pi, (h (Function.update x k y, t) - sliceAvg k h (Function.update x k y, t)) = 0
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    rw [mul_sub]
    have h2 : (2 * Real.pi)⁻¹ * ∫ y in (-Real.pi)..Real.pi,
        sliceAvg k h (Function.update x k y, t) = sliceAvg k (sliceAvg k h) (x, t) := rfl
    rw [h2, sliceAvg_idem]
    exact sub_self _
  let v : Fin 5 → (Fin 5 → ℝ) × ℝ → ℝ :=
    ![ sliceAntideriv 0 (fun p => f₀ p - f₁ p),
       sliceAntideriv 1 (fun p => f₁ p - f₂ p),
       sliceAntideriv 2 (fun p => f₂ p - f₃ p),
       sliceAntideriv 3 (fun p => f₃ p - f₄ p),
       sliceAntideriv 4 (fun p => f₄ p - f₅ p) ]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · exact contDiff_sliceAntideriv 0 (hf₀_sm.sub hf₁_sm)
    · exact contDiff_sliceAntideriv 1 (hf₁_sm.sub hf₂_sm)
    · exact contDiff_sliceAntideriv 2 (hf₂_sm.sub hf₃_sm)
    · exact contDiff_sliceAntideriv 3 (hf₃_sm.sub hf₄_sm)
    · exact contDiff_sliceAntideriv 4 (hf₄_sm.sub hf₅_sm)
  · intro k t; fin_cases k
    · exact isPeriodic2Pi_sliceAntideriv 0 (hf₀_sm.sub hf₁_sm)
        (fun s x m => congrArg₂ (· - ·) (hf₀_per s x m) (hf₁_per s x m)) (havg_sub 0 f₀ hf₀_sm) t
    · exact isPeriodic2Pi_sliceAntideriv 1 (hf₁_sm.sub hf₂_sm)
        (fun s x m => congrArg₂ (· - ·) (hf₁_per s x m) (hf₂_per s x m)) (havg_sub 1 f₁ hf₁_sm) t
    · exact isPeriodic2Pi_sliceAntideriv 2 (hf₂_sm.sub hf₃_sm)
        (fun s x m => congrArg₂ (· - ·) (hf₂_per s x m) (hf₃_per s x m)) (havg_sub 2 f₂ hf₂_sm) t
    · exact isPeriodic2Pi_sliceAntideriv 3 (hf₃_sm.sub hf₄_sm)
        (fun s x m => congrArg₂ (· - ·) (hf₃_per s x m) (hf₄_per s x m)) (havg_sub 3 f₃ hf₃_sm) t
    · exact isPeriodic2Pi_sliceAntideriv 4 (hf₄_sm.sub hf₅_sm)
        (fun s x m => congrArg₂ (· - ·) (hf₄_per s x m) (hf₅_per s x m)) (havg_sub 4 f₄ hf₄_sm) t
  · intro x t
    rw [Fin.sum_univ_five]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [partialX_sliceAntideriv 0 (hf₀_sm.sub hf₁_sm),
        partialX_sliceAntideriv 1 (hf₁_sm.sub hf₂_sm),
        partialX_sliceAntideriv 2 (hf₂_sm.sub hf₃_sm),
        partialX_sliceAntideriv 3 (hf₃_sm.sub hf₄_sm),
        partialX_sliceAntideriv 4 (hf₄_sm.sub hf₅_sm),
        hf₅_zero (x, t)]
    ring

private lemma exists_trace_free_div_right_inv
    (g : Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (hg_smooth : ∀ μ : Fin 6, ContDiff ℝ ∞ (g μ))
    (hg_per : ∀ (μ : Fin 6) (t : ℝ), IsPeriodic2Pi 5 (fun x => g μ (x, t)))
    (hg_mean : ∀ (μ : Fin 6) (t : ℝ), ∫ x in torusCell 5, g μ (x, t) = 0) :
    ∃ V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ,
      (∀ j μ, ContDiff ℝ ∞ (V j μ)) ∧
      (∀ j μ t, IsPeriodic2Pi 5 (fun x => V j μ (x, t))) ∧
      (∀ μ x t, ∑ j : Fin 5, partialX (fun y => V j μ (y, t)) j x = g μ (x, t)) ∧
      (∀ x t, ∑ j : Fin 5, V j ⟨j.1, by omega⟩ (x, t) = 0) := by
  have hraw : ∀ μ : Fin 6, ∃ v : Fin 5 → (Fin 5 → ℝ) × ℝ → ℝ,
      (∀ k, ContDiff ℝ ∞ (v k)) ∧
      (∀ k t, IsPeriodic2Pi 5 (fun x => v k (x, t))) ∧
      (∀ x t, ∑ k : Fin 5, partialX (fun y => v k (y, t)) k x = g μ (x, t)) :=
    fun μ => exists_div_right_inv (g μ) (hg_smooth μ) (hg_per μ) (hg_mean μ)
  choose W hW_sm hW_per hW_div using hraw
  let T₀ : (Fin 5 → ℝ) × ℝ → ℝ := fun p => ∑ j : Fin 5, W ⟨j.1, by omega⟩ j p
  have hT₀_sm : ContDiff ℝ ∞ T₀ :=
    ContDiff.sum fun j _ => hW_sm ⟨j.1, by omega⟩ j
  have hT₀_per : ∀ t, IsPeriodic2Pi 5 (fun x => T₀ (x, t)) := fun t x m => by
    dsimp [T₀]
    exact Finset.sum_congr rfl fun j _ => hW_per ⟨j.1, by omega⟩ j t x m
  let Tbar : (Fin 5 → ℝ) × ℝ → ℝ :=
    sliceAvg 4 (sliceAvg 3 (sliceAvg 2 (sliceAvg 1 (sliceAvg 0 T₀))))
  have hTbar_sm : ContDiff ℝ ∞ Tbar :=
    contDiff_sliceAvg 4 (contDiff_sliceAvg 3 (contDiff_sliceAvg 2
      (contDiff_sliceAvg 1 (contDiff_sliceAvg 0 hT₀_sm))))
  have hTbar_indep : ∀ x y t, Tbar (x, t) = Tbar (y, t) := by
    intro x y t
    show sliceAvg 4 (sliceAvg 3 (sliceAvg 2 (sliceAvg 1 (sliceAvg 0 T₀)))) (x, t) =
      sliceAvg 4 (sliceAvg 3 (sliceAvg 2 (sliceAvg 1 (sliceAvg 0 T₀)))) (y, t)
    rw [five_sliceAvg_eq_mean hT₀_sm x t, five_sliceAvg_eq_mean hT₀_sm y t]
  let T : (Fin 5 → ℝ) × ℝ → ℝ := fun p => T₀ p - Tbar p
  have hT_sm : ContDiff ℝ ∞ T := hT₀_sm.sub hTbar_sm
  have hT_per : ∀ t, IsPeriodic2Pi 5 (fun x => T (x, t)) := fun t x m =>
    congrArg₂ (· - ·) (hT₀_per t x m) (hTbar_indep _ x t)
  have hT_mean : ∀ t, ∫ x in torusCell 5, T (x, t) = 0 := by
    intro t
    have hcont : Continuous (fun x => T₀ (x, t)) :=
      hT₀_sm.continuous.comp (continuous_id.prodMk continuous_const)
    have hcompact : IsCompact (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-Real.pi) Real.pi) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : torusCell 5 ⊆ Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-Real.pi) Real.pi :=
      Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self
    have hintT₀ : IntegrableOn (fun x => T₀ (x, t)) (torusCell 5) volume :=
      (hcont.continuousOn.integrableOn_compact hcompact).mono_set hsub
    have hconst : ∀ x, Tbar (x, t) = ((2 * Real.pi)⁻¹ ^ 5) * ∫ y in torusCell 5, T₀ (y, t) :=
      fun x => five_sliceAvg_eq_mean hT₀_sm x t
    have hvol_eq : volume (torusCell 5) = ENNReal.ofReal (2 * Real.pi) ^ 5 := by
      unfold torusCell
      rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
      simp [Real.volume_Ioc, sub_neg_eq_add, two_mul]
    have hvol_ne_top : volume (torusCell 5) ≠ ⊤ := by
      rw [hvol_eq]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hvol : (volume (torusCell 5)).toReal = (2 * Real.pi) ^ 5 := by
      rw [hvol_eq, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    have hintC : IntegrableOn (fun x => Tbar (x, t)) (torusCell 5) volume := by
      simp_rw [hconst]
      exact integrableOn_const (hs := hvol_ne_top)
    change ∫ x in torusCell 5, (T₀ (x, t) - Tbar (x, t)) = 0
    rw [integral_sub hintT₀ hintC]
    simp_rw [hconst]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
    ring
  obtain ⟨φ, hφ_sm, hφ_per, hφ_div⟩ := exists_div_right_inv T hT_sm hT_per hT_mean
  let next5 : Fin 5 → Fin 5 := fun k => ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
  let prev5 : Fin 5 → Fin 5 := fun μ => ⟨(μ.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
  have hnp : ∀ k : Fin 5, prev5 (next5 k) = k := fun k => by fin_cases k <;> decide
  have hpn : ∀ μ : Fin 5, next5 (prev5 μ) = μ := fun μ => by fin_cases μ <;> decide
  have hne : ∀ μ : Fin 5, prev5 μ ≠ μ := fun μ => by fin_cases μ <;> decide
  let D : Fin 5 → Fin 5 → (Fin 5 → ℝ) × ℝ → ℝ := fun j μ p =>
    (if j = μ then partialX (fun y => φ (prev5 μ) (y, p.2)) (prev5 μ) p.1 else 0) -
    (if j = prev5 μ then partialX (fun y => φ (prev5 μ) (y, p.2)) μ p.1 else 0)
  let V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ := fun j μ p =>
    W μ j p -
    (if j = 0 ∧ μ = 0 then Tbar p else 0) -
    (if hμ : μ.1 < 5 then D j ⟨μ.1, hμ⟩ p else 0)
  have hD_sm : ∀ j μ, ContDiff ℝ ∞ (D j μ) := by
    intro j μ
    dsimp [D]
    refine ContDiff.sub ?_ ?_
    · split_ifs
      · exact contDiff_partialX (hφ_sm (prev5 μ)) (prev5 μ)
      · exact contDiff_const
    · split_ifs
      · exact contDiff_partialX (hφ_sm (prev5 μ)) μ
      · exact contDiff_const
  have hD_per : ∀ j μ t, IsPeriodic2Pi 5 (fun x => D j μ (x, t)) := by
    intro j μ t x m
    dsimp [D]
    congr 1
    · split_ifs
      · exact isPeriodic2Pi_partialX (hφ_per (prev5 μ) t) (prev5 μ) x m
      · rfl
    · split_ifs
      · exact isPeriodic2Pi_partialX (hφ_per (prev5 μ) t) μ x m
      · rfl
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro j μ
    dsimp [V]
    refine ContDiff.sub (ContDiff.sub (hW_sm μ j) ?_) ?_
    · split_ifs
      · exact hTbar_sm
      · exact contDiff_const
    · split_ifs with hμ
      · exact hD_sm j ⟨μ.1, hμ⟩
      · exact contDiff_const
  · intro j μ t x m
    dsimp [V]
    congr 1
    · congr 1
      · exact hW_per μ j t x m
      · split_ifs
        · exact hTbar_indep _ x t
        · rfl
    · split_ifs with hμ
      · exact hD_per j ⟨μ.1, hμ⟩ t x m
      · rfl
  · intro μ x t
    have hV_diff : ∀ j : Fin 5,
        partialX (fun y => V j μ (y, t)) j x =
          partialX (fun y => W μ j (y, t)) j x -
          (if hμ : μ.1 < 5 then partialX (fun y => D j ⟨μ.1, hμ⟩ (y, t)) j x else 0) := by
      intro j
      have h1 : DifferentiableAt ℝ (fun y => W μ j (y, t)) x :=
        ((hW_sm μ j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
      have h2 : DifferentiableAt ℝ (fun y => if j = 0 ∧ μ = 0 then Tbar (y, t) else 0) x := by
        split_ifs
        · exact (hTbar_sm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
        · exact differentiableAt_const 0
      have h3 : DifferentiableAt ℝ (fun y => if hμ : μ.1 < 5 then D j ⟨μ.1, hμ⟩ (y, t) else 0) x := by
        split_ifs with hμ
        · exact ((hD_sm j ⟨μ.1, hμ⟩).comp (contDiff_id.prodMk contDiff_const)).differentiable
            (by simp) x
        · exact differentiableAt_const 0
      have h12 : DifferentiableAt ℝ (fun y =>
          W μ j (y, t) - (if j = 0 ∧ μ = 0 then Tbar (y, t) else 0)) x := h1.sub h2
      dsimp [V]
      rw [partialX_sub h12 h3, partialX_sub h1 h2]
      have hTbar_dx : partialX (fun y => if j = 0 ∧ μ = 0 then Tbar (y, t) else 0) j x = 0 := by
        split_ifs
        · have : (fun y => Tbar (y, t)) = fun _ => Tbar (x, t) :=
            funext fun y => hTbar_indep y x t
          rw [this, partialX_const]
        · exact partialX_const 0 j x
      rw [hTbar_dx, sub_zero]
      split_ifs with hμ
      · rfl
      · rw [partialX_const]
    simp_rw [hV_diff, Finset.sum_sub_distrib, hW_div μ x t]
    have hD_div : (∑ j : Fin 5, if hμ : μ.1 < 5 then
        partialX (fun y => D j ⟨μ.1, hμ⟩ (y, t)) j x else 0) = 0 := by
      by_cases hμ : μ.1 < 5
      · simp only [dite_eq_left hμ]
        let μ' : Fin 5 := ⟨μ.1, hμ⟩
        have hterm : ∀ j : Fin 5, partialX (fun y => D j μ' (y, t)) j x =
            (if j = μ' then partialX (fun y => partialX (fun z => φ (prev5 μ') (z, t))
              (prev5 μ') y) μ' x else 0) -
            (if j = prev5 μ' then partialX (fun y => partialX (fun z => φ (prev5 μ') (z, t))
              μ' y) (prev5 μ') x else 0) := by
          intro j
          dsimp [D]
          have ha : DifferentiableAt ℝ (fun y => if j = μ' then
              partialX (fun z => φ (prev5 μ') (z, t)) (prev5 μ') y else 0) x := by
            split_ifs
            · exact ((contDiff_partialX (hφ_sm (prev5 μ')) (prev5 μ')).comp
                (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
            · exact differentiableAt_const 0
          have hb : DifferentiableAt ℝ (fun y => if j = prev5 μ' then
              partialX (fun z => φ (prev5 μ') (z, t)) μ' y else 0) x := by
            split_ifs
            · exact ((contDiff_partialX (hφ_sm (prev5 μ')) μ').comp
                (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
            · exact differentiableAt_const 0
          rw [partialX_sub ha hb]
          congr 1
          · split_ifs with hj
            · subst hj; rfl
            · exact partialX_const 0 j x
          · split_ifs with hj
            · subst hj; rfl
            · exact partialX_const 0 j x
        rw [Finset.sum_congr rfl fun j _ => hterm j]
        rw [Finset.sum_sub_distrib]
        have hs1 : (∑ j : Fin 5, if j = μ' then
            partialX (fun y => partialX (fun z => φ (prev5 μ') (z, t)) (prev5 μ') y) μ' x else 0) =
            partialX (fun y => partialX (fun z => φ (prev5 μ') (z, t)) (prev5 μ') y) μ' x := by
          rw [Finset.sum_eq_single μ']
          · simp
          · intro j _ hj; simp [hj]
          · simp
        have hs2 : (∑ j : Fin 5, if j = prev5 μ' then
            partialX (fun y => partialX (fun z => φ (prev5 μ') (z, t)) μ' y) (prev5 μ') x else 0) =
            partialX (fun y => partialX (fun z => φ (prev5 μ') (z, t)) μ' y) (prev5 μ') x := by
          rw [Finset.sum_eq_single (prev5 μ')]
          · simp
          · intro j _ hj; simp [hj]
          · simp
        rw [hs1, hs2]
        have hsm' : ContDiff ℝ ∞ (fun z => φ (prev5 μ') (z, t)) :=
          (hφ_sm (prev5 μ')).comp (contDiff_id.prodMk contDiff_const)
        rw [partialX_comm hsm' (prev5 μ') μ' x, sub_self]
      · refine Finset.sum_eq_zero fun j _ => ?_
        exact dite_eq_right hμ
    rw [hD_div, sub_zero]
  · intro x t
    have hD_diag : ∀ j : Fin 5, D j j (x, t) =
        partialX (fun y => φ (prev5 j) (y, t)) (prev5 j) x := by
      intro j
      dsimp [D]
      simp [Ne.symm (hne j)]
    have hV_diag : ∀ j : Fin 5, V j ⟨j.1, by omega⟩ (x, t) =
        W ⟨j.1, by omega⟩ j (x, t) - (if j = 0 then Tbar (x, t) else 0) -
        partialX (fun y => φ (prev5 j) (y, t)) (prev5 j) x := by
      intro j
      dsimp [V]
      simp only [j.2, ↓reduceIte, hD_diag j]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    simp_rw [hV_diag]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hs0 : (∑ j : Fin 5, if j = 0 then Tbar (x, t) else 0) = Tbar (x, t) := by
      rw [Finset.sum_eq_single (0 : Fin 5)]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [hs0]
    have hbij : ∑ j : Fin 5, partialX (fun y => φ (prev5 j) (y, t)) (prev5 j) x =
        ∑ k : Fin 5, partialX (fun y => φ k (y, t)) k x := by
      refine Fintype.sum_equiv
        { toFun := prev5, invFun := next5, left_inv := hpn, right_inv := hnp } _ _ fun _ => rfl
    rw [hbij, hφ_div x t]
    dsimp [T, T₀]
    ring

/-! ### 4. Exact derivatives of the 30 heat modes `heatGradZ` -/

private lemma hasFDerivAt_heatPhase (k : Fin 5 → ℤ) (x : Fin 5 → ℝ) :
    HasFDerivAt (fun y : Fin 5 → ℝ => ∑ m : Fin 5, (k m : ℝ) * y m)
      (∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m) x := by
  let L : (Fin 5 → ℝ) →L[ℝ] ℝ :=
    ∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m
  have hL : (fun y : Fin 5 → ℝ => ∑ m : Fin 5, (k m : ℝ) * y m) = L := by
    funext y
    dsimp [L]
    rw [clm_sum_apply]
    rfl
  rw [hL]
  exact L.hasFDerivAt

private lemma heatPhase_fderiv_single (k : Fin 5 → ℤ) (j : Fin 5) :
    (∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m)
      (Pi.single j (1 : ℝ)) = (k j : ℝ) := by
  rw [clm_sum_apply]
  simp [Pi.single_apply]

private lemma heatGradZ_eq (x : Fin 5 → ℝ) (t : ℝ) (α : Fin 30) (i : Fin 5) :
    let r : Fin 15 := ⟨α.1 / 2, by omega⟩
    let k := heatFreq r
    let kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
    let kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * x m
    heatGradZ x t α i =
      if α.1 % 2 = 0 then -(k i : ℝ) * Real.exp (-kSq * t) * Real.sin kx
      else (k i : ℝ) * Real.exp (-kSq * t) * Real.cos kx := by
  dsimp only [heatGradZ, spatialGradAt, heatMode]
  set r : Fin 15 := ⟨α.1 / 2, by omega⟩
  set k := heatFreq r
  set kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
  set c := Real.exp (-kSq * t)
  have hlin := hasFDerivAt_heatPhase k x
  have hlin_val := heatPhase_fderiv_single k i
  split_ifs with hpar
  · have hfd : HasFDerivAt (fun y : Fin 5 → ℝ => c * Real.cos (∑ m : Fin 5, (k m : ℝ) * y m))
        (-(c • Real.sin (∑ m : Fin 5, (k m : ℝ) * x m) •
          ∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m)) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cos (∑ m : Fin 5, (k m : ℝ) * x m)).comp_hasFDerivAt x hlin).const_mul c
    unfold partialX
    rw [hfd.fderiv]
    change -(c * (Real.sin (∑ m : Fin 5, (k m : ℝ) * x m) *
      (∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m)
        (Pi.single i (1 : ℝ)))) = _
    rw [hlin_val]
    ring
  · have hfd : HasFDerivAt (fun y : Fin 5 → ℝ => c * Real.sin (∑ m : Fin 5, (k m : ℝ) * y m))
        (c • (Real.cos (∑ m : Fin 5, (k m : ℝ) * x m)) •
          ∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sin (∑ m : Fin 5, (k m : ℝ) * x m)).comp_hasFDerivAt x hlin).const_mul c
    unfold partialX
    rw [hfd.fderiv]
    change c * (Real.cos (∑ m : Fin 5, (k m : ℝ) * x m) *
      (∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m)
        (Pi.single i (1 : ℝ))) = _
    rw [hlin_val]
    ring

private lemma partialX_heatGradZ_eq (x : Fin 5 → ℝ) (t : ℝ) (α : Fin 30) (i j : Fin 5) :
    let r : Fin 15 := ⟨α.1 / 2, by omega⟩
    let k := heatFreq r
    let kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
    let kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * x m
    partialX (fun y => heatGradZ y t α i) j x =
      if α.1 % 2 = 0 then -(k i : ℝ) * (k j : ℝ) * Real.exp (-kSq * t) * Real.cos kx
      else -(k i : ℝ) * (k j : ℝ) * Real.exp (-kSq * t) * Real.sin kx := by
  have hfun : (fun y => heatGradZ y t α i) = fun y =>
      let r : Fin 15 := ⟨α.1 / 2, by omega⟩
      let k := heatFreq r
      let kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
      let kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * y m
      if α.1 % 2 = 0 then -(k i : ℝ) * Real.exp (-kSq * t) * Real.sin kx
      else (k i : ℝ) * Real.exp (-kSq * t) * Real.cos kx := funext fun y => heatGradZ_eq y t α i
  rw [hfun]
  dsimp only
  set r : Fin 15 := ⟨α.1 / 2, by omega⟩
  set k := heatFreq r
  set kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
  have hlin := hasFDerivAt_heatPhase k x
  have hlin_val := heatPhase_fderiv_single k j
  split_ifs with hpar
  · have hfd : HasFDerivAt
        (fun y : Fin 5 → ℝ => -(k i : ℝ) * Real.exp (-kSq * t) * Real.sin (∑ m : Fin 5, (k m : ℝ) * y m))
        ((-(k i : ℝ) * Real.exp (-kSq * t)) • (Real.cos (∑ m : Fin 5, (k m : ℝ) * x m)) •
          ∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m) x :=
      ((Real.hasDerivAt_sin (∑ m : Fin 5, (k m : ℝ) * x m)).comp_hasFDerivAt x hlin).const_mul
        (-(k i : ℝ) * Real.exp (-kSq * t))
    unfold partialX
    rw [hfd.fderiv]
    change (-(k i : ℝ) * Real.exp (-kSq * t)) * (Real.cos (∑ m : Fin 5, (k m : ℝ) * x m) *
      (∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m)
        (Pi.single j (1 : ℝ))) = _
    rw [hlin_val]
    ring
  · have hfd : HasFDerivAt
        (fun y : Fin 5 → ℝ => (k i : ℝ) * Real.exp (-kSq * t) * Real.cos (∑ m : Fin 5, (k m : ℝ) * y m))
        (((k i : ℝ) * Real.exp (-kSq * t)) • (-Real.sin (∑ m : Fin 5, (k m : ℝ) * x m)) •
          ∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m) x :=
      ((Real.hasDerivAt_cos (∑ m : Fin 5, (k m : ℝ) * x m)).comp_hasFDerivAt x hlin).const_mul
        ((k i : ℝ) * Real.exp (-kSq * t))
    unfold partialX
    rw [hfd.fderiv]
    change ((k i : ℝ) * Real.exp (-kSq * t)) * (-Real.sin (∑ m : Fin 5, (k m : ℝ) * x m) *
      (∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m)
        (Pi.single j (1 : ℝ))) = _
    rw [hlin_val]
    ring

private lemma deriv_heatGradZ_eq (x : Fin 5 → ℝ) (t : ℝ) (α : Fin 30) (i : Fin 5) :
    let r : Fin 15 := ⟨α.1 / 2, by omega⟩
    let k := heatFreq r
    let kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
    let kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * x m
    deriv (fun s => heatGradZ x s α i) t =
      if α.1 % 2 = 0 then kSq * (k i : ℝ) * Real.exp (-kSq * t) * Real.sin kx
      else -kSq * (k i : ℝ) * Real.exp (-kSq * t) * Real.cos kx := by
  have hfun : (fun s => heatGradZ x s α i) = fun s =>
      let r : Fin 15 := ⟨α.1 / 2, by omega⟩
      let k := heatFreq r
      let kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
      let kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * x m
      if α.1 % 2 = 0 then -(k i : ℝ) * Real.exp (-kSq * s) * Real.sin kx
      else (k i : ℝ) * Real.exp (-kSq * s) * Real.cos kx := funext fun s => heatGradZ_eq x s α i
  rw [hfun]
  dsimp only
  set r : Fin 15 := ⟨α.1 / 2, by omega⟩
  set k := heatFreq r
  set kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
  set kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * x m
  have hexp : HasDerivAt (fun s => Real.exp (-kSq * s)) (Real.exp (-kSq * t) * (-kSq)) t := by
    have h1 : HasDerivAt (fun s => -kSq * s) (-kSq) t := by
      simpa using (hasDerivAt_id t).const_mul (-kSq)
    exact h1.exp
  split_ifs with hpar
  · have h := (hexp.const_mul (-(k i : ℝ))).mul_const (Real.sin kx)
    rw [h.deriv]
    ring
  · have h := (hexp.const_mul (k i : ℝ)).mul_const (Real.cos kx)
    rw [h.deriv]
    ring

private lemma contDiff_partialX_heatGradZ (t : ℝ) (α : Fin 30) (i μ : Fin 5) :
    ContDiff ℝ ∞ (fun y => partialX (fun z => heatGradZ z t α i) μ y) := by
  have hfun : (fun y => partialX (fun z => heatGradZ z t α i) μ y) = fun y =>
      let r : Fin 15 := ⟨α.1 / 2, by omega⟩
      let k := heatFreq r
      let kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
      let kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * y m
      if α.1 % 2 = 0 then -(k i : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t) * Real.cos kx
      else -(k i : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t) * Real.sin kx :=
    funext fun y => partialX_heatGradZ_eq y t α i μ
  rw [hfun]
  dsimp only
  have hkx : ContDiff ℝ ∞ (fun y : Fin 5 → ℝ =>
      ∑ m : Fin 5, (heatFreq ⟨α.1 / 2, by omega⟩ m : ℝ) * y m) :=
    ContDiff.sum fun m _ => contDiff_const.mul (contDiff_coord m)
  split_ifs
  · exact contDiff_const.mul (Real.contDiff_cos.comp hkx)
  · exact contDiff_const.mul (Real.contDiff_sin.comp hkx)

private lemma contDiff_deriv_heatGradZ (t : ℝ) (α : Fin 30) (i : Fin 5) :
    ContDiff ℝ ∞ (fun y => deriv (fun s => heatGradZ y s α i) t) := by
  have hfun : (fun y => deriv (fun s => heatGradZ y s α i) t) = fun y =>
      let r : Fin 15 := ⟨α.1 / 2, by omega⟩
      let k := heatFreq r
      let kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
      let kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * y m
      if α.1 % 2 = 0 then kSq * (k i : ℝ) * Real.exp (-kSq * t) * Real.sin kx
      else -kSq * (k i : ℝ) * Real.exp (-kSq * t) * Real.cos kx :=
    funext fun y => deriv_heatGradZ_eq y t α i
  rw [hfun]
  dsimp only
  have hkx : ContDiff ℝ ∞ (fun y : Fin 5 → ℝ =>
      ∑ m : Fin 5, (heatFreq ⟨α.1 / 2, by omega⟩ m : ℝ) * y m) :=
    ContDiff.sum fun m _ => contDiff_const.mul (contDiff_coord m)
  split_ifs
  · exact contDiff_const.mul (Real.contDiff_sin.comp hkx)
  · exact contDiff_const.mul (Real.contDiff_cos.comp hkx)

private lemma partialX_partialX_heatGradZ_symm (x : Fin 5 → ℝ) (t : ℝ) (α : Fin 30)
    (i j μ : Fin 5) :
    partialX (fun y => partialX (fun z => heatGradZ z t α i) μ y) j x =
      partialX (fun y => partialX (fun z => heatGradZ z t α j) μ y) i x := by
  have hcalc : ∀ a b : Fin 5,
      partialX (fun y => partialX (fun z => heatGradZ z t α a) μ y) b x =
        let r : Fin 15 := ⟨α.1 / 2, by omega⟩
        let k := heatFreq r
        let kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
        let kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * x m
        if α.1 % 2 = 0 then (k a : ℝ) * (k b : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t) * Real.sin kx
        else -(k a : ℝ) * (k b : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t) * Real.cos kx := by
    intro a b
    have hfun : (fun y => partialX (fun z => heatGradZ z t α a) μ y) = fun y =>
        let r : Fin 15 := ⟨α.1 / 2, by omega⟩
        let k := heatFreq r
        let kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
        let kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * y m
        if α.1 % 2 = 0 then -(k a : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t) * Real.cos kx
        else -(k a : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t) * Real.sin kx :=
      funext fun y => partialX_heatGradZ_eq y t α a μ
    rw [hfun]
    dsimp only
    set r : Fin 15 := ⟨α.1 / 2, by omega⟩
    set k := heatFreq r
    set kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
    have hlin := hasFDerivAt_heatPhase k x
    have hlin_val := heatPhase_fderiv_single k b
    split_ifs with hpar
    · have hfd : HasFDerivAt
          (fun y : Fin 5 → ℝ => -(k a : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t) *
            Real.cos (∑ m : Fin 5, (k m : ℝ) * y m))
          ((-(k a : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t)) •
            (-Real.sin (∑ m : Fin 5, (k m : ℝ) * x m)) •
            ∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m) x :=
        ((Real.hasDerivAt_cos (∑ m : Fin 5, (k m : ℝ) * x m)).comp_hasFDerivAt x hlin).const_mul
          (-(k a : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t))
      unfold partialX
      rw [hfd.fderiv]
      change (-(k a : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t)) *
        (-Real.sin (∑ m : Fin 5, (k m : ℝ) * x m) *
          (∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m)
            (Pi.single b (1 : ℝ))) = _
      rw [hlin_val]
      ring
    · have hfd : HasFDerivAt
          (fun y : Fin 5 → ℝ => -(k a : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t) *
            Real.sin (∑ m : Fin 5, (k m : ℝ) * y m))
          ((-(k a : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t)) •
            (Real.cos (∑ m : Fin 5, (k m : ℝ) * x m)) •
            ∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m) x :=
        ((Real.hasDerivAt_sin (∑ m : Fin 5, (k m : ℝ) * x m)).comp_hasFDerivAt x hlin).const_mul
          (-(k a : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t))
      unfold partialX
      rw [hfd.fderiv]
      change (-(k a : ℝ) * (k μ : ℝ) * Real.exp (-kSq * t)) *
        (Real.cos (∑ m : Fin 5, (k m : ℝ) * x m) *
          (∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m)
            (Pi.single b (1 : ℝ))) = _
      rw [hlin_val]
      ring
  rw [hcalc i j, hcalc j i]
  dsimp only
  split_ifs <;> ring

private lemma partialX_deriv_heatGradZ_symm (x : Fin 5 → ℝ) (t : ℝ) (α : Fin 30)
    (i j : Fin 5) :
    partialX (fun y => deriv (fun s => heatGradZ y s α i) t) j x =
      partialX (fun y => deriv (fun s => heatGradZ y s α j) t) i x := by
  have hcalc : ∀ a b : Fin 5,
      partialX (fun y => deriv (fun s => heatGradZ y s α a) t) b x =
        let r : Fin 15 := ⟨α.1 / 2, by omega⟩
        let k := heatFreq r
        let kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
        let kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * x m
        if α.1 % 2 = 0 then kSq * (k a : ℝ) * (k b : ℝ) * Real.exp (-kSq * t) * Real.cos kx
        else kSq * (k a : ℝ) * (k b : ℝ) * Real.exp (-kSq * t) * Real.sin kx := by
    intro a b
    have hfun : (fun y => deriv (fun s => heatGradZ y s α a) t) = fun y =>
        let r : Fin 15 := ⟨α.1 / 2, by omega⟩
        let k := heatFreq r
        let kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
        let kx : ℝ := ∑ m : Fin 5, (k m : ℝ) * y m
        if α.1 % 2 = 0 then kSq * (k a : ℝ) * Real.exp (-kSq * t) * Real.sin kx
        else -kSq * (k a : ℝ) * Real.exp (-kSq * t) * Real.cos kx :=
      funext fun y => deriv_heatGradZ_eq y t α a
    rw [hfun]
    dsimp only
    set r : Fin 15 := ⟨α.1 / 2, by omega⟩
    set k := heatFreq r
    set kSq : ℝ := ∑ m : Fin 5, ((k m : ℝ) ^ 2)
    have hlin := hasFDerivAt_heatPhase k x
    have hlin_val := heatPhase_fderiv_single k b
    split_ifs with hpar
    · have hfd : HasFDerivAt
          (fun y : Fin 5 → ℝ => kSq * (k a : ℝ) * Real.exp (-kSq * t) *
            Real.sin (∑ m : Fin 5, (k m : ℝ) * y m))
          ((kSq * (k a : ℝ) * Real.exp (-kSq * t)) •
            (Real.cos (∑ m : Fin 5, (k m : ℝ) * x m)) •
            ∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m) x :=
        ((Real.hasDerivAt_sin (∑ m : Fin 5, (k m : ℝ) * x m)).comp_hasFDerivAt x hlin).const_mul
          (kSq * (k a : ℝ) * Real.exp (-kSq * t))
      unfold partialX
      rw [hfd.fderiv]
      change (kSq * (k a : ℝ) * Real.exp (-kSq * t)) *
        (Real.cos (∑ m : Fin 5, (k m : ℝ) * x m) *
          (∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m)
            (Pi.single b (1 : ℝ))) = _
      rw [hlin_val]
      ring
    · have hfd : HasFDerivAt
          (fun y : Fin 5 → ℝ => -kSq * (k a : ℝ) * Real.exp (-kSq * t) *
            Real.cos (∑ m : Fin 5, (k m : ℝ) * y m))
          ((-kSq * (k a : ℝ) * Real.exp (-kSq * t)) •
            (-Real.sin (∑ m : Fin 5, (k m : ℝ) * x m)) •
            ∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m) x :=
        ((Real.hasDerivAt_cos (∑ m : Fin 5, (k m : ℝ) * x m)).comp_hasFDerivAt x hlin).const_mul
          (-kSq * (k a : ℝ) * Real.exp (-kSq * t))
      unfold partialX
      rw [hfd.fderiv]
      change (-kSq * (k a : ℝ) * Real.exp (-kSq * t)) *
        (-Real.sin (∑ m : Fin 5, (k m : ℝ) * x m) *
          (∑ m : Fin 5, (k m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m)
            (Pi.single b (1 : ℝ))) = _
      rw [hlin_val]
      ring
  rw [hcalc i j, hcalc j i]
  dsimp only
  split_ifs <;> ring

/-! ### 5. Explicit closed-form skew potential `skewPotential` (zero matrix inversion) -/

/-- Auxiliary off-diagonal contribution $S_{j\mu}$ from the 4 diagonal-basis skew modes
$(e_0 + e_q)$ ($q = 1, 2, 3, 4$). -/
private def diagContrib (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (j μ : Fin 5) (p : (Fin 5 → ℝ) × ℝ) : ℝ :=
  ∑ q : Fin 4,
    let q' : Fin 5 := ⟨q.1 + 1, by omega⟩
    V q' ⟨q'.1, by omega⟩ p *
      ((if j = q' then (1 : ℝ) else 0) - (if j = 0 then (1 : ℝ) else 0)) *
      ((if μ = 0 then (1 : ℝ) else 0) + (if μ = q' then (1 : ℝ) else 0))

/-- Skew matrix $A^{(r)}$ matching off-diagonal entries of $V - S$. -/
private def skewA (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (r i j : Fin 5) (p : (Fin 5 → ℝ) × ℝ) : ℝ :=
  if i = r ∧ j ≠ r then V j ⟨r.1, by omega⟩ p - diagContrib V j r p
  else if j = r ∧ i ≠ r then -(V i ⟨r.1, by omega⟩ p - diagContrib V i r p)
  else 0

/-- Skew matrix $B^{(r)}$ matching the 5 time-column entries $V_{j,5}$. -/
private def skewB (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (r i j : Fin 5) (p : (Fin 5 → ℝ) × ℝ) : ℝ :=
  if r = 0 then
    if i = 0 ∧ j ≠ 0 then V j ⟨5, by omega⟩ p
    else if j = 0 ∧ i ≠ 0 then -(V i ⟨5, by omega⟩ p)
    else 0
  else if r = 1 then
    if i = 1 ∧ j = 0 then V 0 ⟨5, by omega⟩ p
    else if i = 0 ∧ j = 1 then -(V 0 ⟨5, by omega⟩ p)
    else 0
  else 0

/-- Skew matrix $C^{(q)}$ for frequency $e_0 + e_{q+1}$ ($q \in \operatorname{Fin} 4$). -/
private def skewC (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (q : Fin 4) (i j : Fin 5) (p : (Fin 5 → ℝ) × ℝ) : ℝ :=
  let q' : Fin 5 := ⟨q.1 + 1, by omega⟩
  V q' ⟨q'.1, by omega⟩ p *
    ((if i = 0 ∧ j = q' then (1 : ℝ) else 0) - (if i = q' ∧ j = 0 then (1 : ℝ) else 0))

/-- Explicit closed-form skew-symmetric potential $Q^\alpha_{ij}(x, t)$ supported on the first
18 heat modes ($\alpha < 18$). -/
private noncomputable def skewPotential (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (α : Fin 30) (i j : Fin 5) (p : (Fin 5 → ℝ) × ℝ) : ℝ :=
  if h1 : α.1 < 10 then
    let r : Fin 5 := ⟨α.1 / 2, by omega⟩
    if α.1 % 2 = 0 then
      -Real.exp p.2 * Real.cos (p.1 r) * skewA V r i j p +
       Real.exp p.2 * Real.sin (p.1 r) * skewB V r i j p
    else
      -Real.exp p.2 * Real.sin (p.1 r) * skewA V r i j p -
       Real.exp p.2 * Real.cos (p.1 r) * skewB V r i j p
  else if h2 : α.1 < 18 then
    let q : Fin 4 := ⟨(α.1 - 10) / 2, by omega⟩
    let q' : Fin 5 := ⟨q.1 + 1, by omega⟩
    if α.1 % 2 = 0 then
      -Real.exp (2 * p.2) * Real.cos (p.1 0 + p.1 q') * skewC V q i j p
    else
      -Real.exp (2 * p.2) * Real.sin (p.1 0 + p.1 q') * skewC V q i j p
  else 0

private lemma skewPotential_skew (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (α : Fin 30) (i j : Fin 5) (p : (Fin 5 → ℝ) × ℝ) :
    skewPotential V α j i p = -skewPotential V α i j p := by
  have hA : ∀ r, skewA V r j i p = -skewA V r i j p := by
    intro r
    unfold skewA
    by_cases h1 : i = r <;> by_cases h2 : j = r <;> simp [h1, h2]
  have hB : ∀ r, skewB V r j i p = -skewB V r i j p := by
    intro r
    unfold skewB
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]
      by_cases h1 : i = 0 <;> by_cases h2 : j = 0 <;> simp [h1, h2]
    · by_cases hr1 : r = 1
      · simp only [hr1, ↓reduceIte]
        by_cases h1 : i = 0 <;> by_cases h2 : j = 0 <;>
        by_cases h3 : i = 1 <;> by_cases h4 : j = 1 <;> simp [h1, h2, h3, h4]
      · simp [hr0, hr1]
  have hC : ∀ q, skewC V q j i p = -skewC V q i j p := by
    intro q
    unfold skewC
    dsimp only
    by_cases h1 : i = 0 <;> by_cases h2 : j = 0 <;>
    by_cases h3 : i = ⟨q.1 + 1, by omega⟩ <;> by_cases h4 : j = ⟨q.1 + 1, by omega⟩ <;>
    simp [h1, h2, h3, h4]
  unfold skewPotential
  by_cases h1 : α.1 < 10
  · simp only [dite_eq_left h1]
    by_cases hp : α.1 % 2 = 0 <;> simp only [hp, ↓reduceIte] <;> rw [hA, hB] <;> ring
  · simp only [dite_eq_right h1]
    by_cases h2 : α.1 < 18
    · simp only [dite_eq_left h2]
      by_cases hp : α.1 % 2 = 0 <;> simp only [hp, ↓reduceIte] <;> rw [hC] <;> ring
    · simp [h2]

private lemma skewPotential_smooth (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (hV : ∀ j μ, ContDiff ℝ ∞ (V j μ)) (α : Fin 30) (i j : Fin 5) :
    ContDiff ℝ ∞ (skewPotential V α i j) := by
  have hDC : ∀ a b, ContDiff ℝ ∞ (diagContrib V a b) := fun a b =>
    ContDiff.sum fun q _ =>
      ((hV ⟨q.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩).mul contDiff_const).mul contDiff_const
  have hA : ∀ r, ContDiff ℝ ∞ (skewA V r i j) := fun r => by
    unfold skewA
    split_ifs
    · exact (hV j ⟨r.1, by omega⟩).sub (hDC j r)
    · exact ((hV i ⟨r.1, by omega⟩).sub (hDC i r)).neg
    · exact contDiff_const
  have hB : ∀ r, ContDiff ℝ ∞ (skewB V r i j) := fun r => by
    unfold skewB
    split_ifs
    · exact hV j ⟨5, by omega⟩
    · exact (hV i ⟨5, by omega⟩).neg
    · exact contDiff_const
    · exact hV 0 ⟨5, by omega⟩
    · exact (hV 0 ⟨5, by omega⟩).neg
    · exact contDiff_const
    · exact contDiff_const
  have hC : ∀ q, ContDiff ℝ ∞ (skewC V q i j) := fun q => by
    unfold skewC
    exact (hV ⟨q.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩).mul contDiff_const
  unfold skewPotential
  by_cases h1 : α.1 < 10
  · simp only [dite_eq_left h1]
    have hexp : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => Real.exp p.2) :=
      Real.contDiff_exp.comp contDiff_snd
    have hcoord : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => p.1 ⟨α.1 / 2, by omega⟩) :=
      (contDiff_coord _).comp contDiff_fst
    by_cases hp : α.1 % 2 = 0
    · simp only [hp, ↓reduceIte]
      exact ((hexp.neg.mul (Real.contDiff_cos.comp hcoord)).mul (hA _)).add
        ((hexp.mul (Real.contDiff_sin.comp hcoord)).mul (hB _))
    · simp only [hp, ↓reduceIte]
      exact ((hexp.neg.mul (Real.contDiff_sin.comp hcoord)).mul (hA _)).sub
        ((hexp.mul (Real.contDiff_cos.comp hcoord)).mul (hB _))
  · simp only [dite_eq_right h1]
    by_cases h2 : α.1 < 18
    · simp only [dite_eq_left h2]
      have hexp : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => Real.exp (2 * p.2)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
      have hcoord : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ =>
          p.1 0 + p.1 ⟨(α.1 - 10) / 2 + 1, by omega⟩) :=
        ((contDiff_coord (0 : Fin 5)).comp contDiff_fst).add
          ((contDiff_coord (⟨(α.1 - 10) / 2 + 1, by omega⟩ : Fin 5)).comp contDiff_fst)
      by_cases hp : α.1 % 2 = 0
      · simp only [hp, ↓reduceIte]
        exact (hexp.neg.mul (Real.contDiff_cos.comp hcoord)).mul (hC ⟨(α.1 - 10) / 2, by omega⟩)
      · simp only [hp, ↓reduceIte]
        exact (hexp.neg.mul (Real.contDiff_sin.comp hcoord)).mul (hC ⟨(α.1 - 10) / 2, by omega⟩)
    · simp only [dite_eq_right h2]
      exact contDiff_const

private lemma skewPotential_per (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (hV : ∀ j μ t, IsPeriodic2Pi 5 (fun x => V j μ (x, t)))
    (α : Fin 30) (i j : Fin 5) (t : ℝ) :
    IsPeriodic2Pi 5 (fun x => skewPotential V α i j (x, t)) := by
  intro x m
  have hVs : ∀ a b, V a b (fun l => x l + 2 * Real.pi * (m l : ℝ), t) = V a b (x, t) :=
    fun a b => hV a b t x m
  have hcos : ∀ (a : ℝ) (k : ℤ), Real.cos (a + 2 * Real.pi * (k : ℝ)) = Real.cos a := by
    intro a k
    have : a + 2 * Real.pi * (k : ℝ) = a + (k : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hsin : ∀ (a : ℝ) (k : ℤ), Real.sin (a + 2 * Real.pi * (k : ℝ)) = Real.sin a := by
    intro a k
    have : a + 2 * Real.pi * (k : ℝ) = a + (k : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]
  have hDC : ∀ a b, diagContrib V a b (fun l => x l + 2 * Real.pi * (m l : ℝ), t) =
      diagContrib V a b (x, t) := by
    intro a b
    unfold diagContrib
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only
    rw [hVs]
  have hA : ∀ r, skewA V r i j (fun l => x l + 2 * Real.pi * (m l : ℝ), t) =
      skewA V r i j (x, t) := by
    intro r
    unfold skewA
    split_ifs
    · rw [hVs, hDC]
    · rw [hVs, hDC]
    · rfl
  have hB : ∀ r, skewB V r i j (fun l => x l + 2 * Real.pi * (m l : ℝ), t) =
      skewB V r i j (x, t) := by
    intro r
    unfold skewB
    split_ifs
    · exact hVs _ _
    · rw [hVs]
    · rfl
    · exact hVs _ _
    · rw [hVs]
    · rfl
    · rfl
  have hC : ∀ q, skewC V q i j (fun l => x l + 2 * Real.pi * (m l : ℝ), t) =
      skewC V q i j (x, t) := by
    intro q
    unfold skewC
    dsimp only
    rw [hVs]
  unfold skewPotential
  by_cases h1 : α.1 < 10
  · simp only [dite_eq_left h1]
    by_cases hp : α.1 % 2 = 0 <;> simp only [hp, ↓reduceIte] <;> rw [hcos, hsin, hA, hB]
  · simp only [dite_eq_right h1]
    by_cases h2 : α.1 < 18
    · simp only [dite_eq_left h2]
      have hsum : x 0 + 2 * Real.pi * (m 0 : ℝ) +
          (x ⟨(α.1 - 10) / 2 + 1, by omega⟩ + 2 * Real.pi * (m ⟨(α.1 - 10) / 2 + 1, by omega⟩ : ℝ)) =
          (x 0 + x ⟨(α.1 - 10) / 2 + 1, by omega⟩) +
            2 * Real.pi * ((m 0 + m ⟨(α.1 - 10) / 2 + 1, by omega⟩ : ℤ) : ℝ) := by
        push_cast; ring
      by_cases hp : α.1 % 2 = 0
      · simp only [hp, ↓reduceIte]
        rw [hsum, hcos, hC]
      · simp only [hp, ↓reduceIte]
        rw [hsum, hsin, hC]
    · simp [h2]

private lemma pair_unit_spatial (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (r : Fin 5) (j μ : Fin 5) (x : Fin 5 → ℝ) (t : ℝ) :
    (∑ i : Fin 5,
      skewPotential V ⟨2 * r.1, by omega⟩ i j (x, t) *
        partialX (fun y => heatGradZ y t ⟨2 * r.1, by omega⟩ i) μ x) +
    (∑ i : Fin 5,
      skewPotential V ⟨2 * r.1 + 1, by omega⟩ i j (x, t) *
        partialX (fun y => heatGradZ y t ⟨2 * r.1 + 1, by omega⟩ i) μ x) =
      if μ = r then skewA V r r j (x, t) else 0 := by
  have hfreq : ∀ m : Fin 5, (heatFreq ⟨r.1, by omega⟩ m : ℝ) = if m = r then 1 else 0 := by
    intro m; fin_cases r <;> fin_cases m <;> norm_num [heatFreq]
  have hkSq : (∑ m : Fin 5, ((heatFreq ⟨r.1, by omega⟩ m : ℝ) ^ 2)) = 1 := by
    simp [hfreq]
  have hkx : (∑ m : Fin 5, (heatFreq ⟨r.1, by omega⟩ m : ℝ) * x m) = x r := by
    simp [hfreq]
  have hdiv0 : (2 * r.1) / 2 = r.1 := by omega
  have hdiv1 : (2 * r.1 + 1) / 2 = r.1 := by omega
  have hmod0 : (2 * r.1) % 2 = 0 := by omega
  have hmod1 : (2 * r.1 + 1) % 2 = 1 := by omega
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin 5,
      skewPotential V ⟨2 * r.1, by omega⟩ i j (x, t) *
        partialX (fun y => heatGradZ y t ⟨2 * r.1, by omega⟩ i) μ x +
      skewPotential V ⟨2 * r.1 + 1, by omega⟩ i j (x, t) *
        partialX (fun y => heatGradZ y t ⟨2 * r.1 + 1, by omega⟩ i) μ x =
      if i = r ∧ μ = r then skewA V r i j (x, t) else 0 := by
    intro i
    rw [partialX_heatGradZ_eq, partialX_heatGradZ_eq]
    unfold skewPotential
    have hlt0 : 2 * r.1 < 10 := by omega
    have hlt1 : 2 * r.1 + 1 < 10 := by omega
    simp only [dite_eq_left hlt0, dite_eq_left hlt1, hmod0, hmod1, ↓reduceIte, one_ne_zero]
    have hrf0 : (⟨(2 * r.1) / 2, by omega⟩ : Fin 15) = ⟨r.1, by omega⟩ := Fin.ext hdiv0
    have hrf1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin 15) = ⟨r.1, by omega⟩ := Fin.ext hdiv1
    have hrf50 : (⟨(2 * r.1) / 2, by omega⟩ : Fin 5) = r := Fin.ext hdiv0
    have hrf51 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin 5) = r := Fin.ext hdiv1
    simp only [hrf0, hrf1, hrf50, hrf51, hkSq, hkx]
    rw [hfreq i, hfreq μ]
    by_cases hi : i = r <;> by_cases hμ : μ = r
    · rw [hi, hμ]
      simp only [↓reduceIte, and_self]
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have htrig : Real.cos (x r) ^ 2 + Real.sin (x r) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x r)
      have hneg : (-1 : ℝ) * t = -t := by ring
      rw [hneg]
      calc
        (-Real.exp t * Real.cos (x r) * skewA V r r j (x, t) +
            Real.exp t * Real.sin (x r) * skewB V r r j (x, t)) *
          (-1 * 1 * Real.exp (-t) * Real.cos (x r)) +
        (-Real.exp t * Real.sin (x r) * skewA V r r j (x, t) -
            Real.exp t * Real.cos (x r) * skewB V r r j (x, t)) *
          (-1 * 1 * Real.exp (-t) * Real.sin (x r))
          = (Real.exp t * Real.exp (-t)) *
            (Real.cos (x r) ^ 2 + Real.sin (x r) ^ 2) * skewA V r r j (x, t) := by ring
        _ = skewA V r r j (x, t) := by rw [hexp, htrig]; ring
    · simp [hi, hμ]
    · simp [hi, hμ]
    · simp [hi, hμ]
  simp_rw [hterm]
  by_cases hμ : μ = r
  · simp [hμ]
  · simp [hμ]

private lemma pair_unit_time (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (r : Fin 5) (j : Fin 5) (x : Fin 5 → ℝ) (t : ℝ) :
    (∑ i : Fin 5,
      skewPotential V ⟨2 * r.1, by omega⟩ i j (x, t) *
        deriv (fun s => heatGradZ x s ⟨2 * r.1, by omega⟩ i) t) +
    (∑ i : Fin 5,
      skewPotential V ⟨2 * r.1 + 1, by omega⟩ i j (x, t) *
        deriv (fun s => heatGradZ x s ⟨2 * r.1 + 1, by omega⟩ i) t) =
      skewB V r r j (x, t) := by
  have hfreq : ∀ m : Fin 5, (heatFreq ⟨r.1, by omega⟩ m : ℝ) = if m = r then 1 else 0 := by
    intro m; fin_cases r <;> fin_cases m <;> norm_num [heatFreq]
  have hkSq : (∑ m : Fin 5, ((heatFreq ⟨r.1, by omega⟩ m : ℝ) ^ 2)) = 1 := by
    simp [hfreq]
  have hkx : (∑ m : Fin 5, (heatFreq ⟨r.1, by omega⟩ m : ℝ) * x m) = x r := by
    simp [hfreq]
  have hdiv0 : (2 * r.1) / 2 = r.1 := by omega
  have hdiv1 : (2 * r.1 + 1) / 2 = r.1 := by omega
  have hmod0 : (2 * r.1) % 2 = 0 := by omega
  have hmod1 : (2 * r.1 + 1) % 2 = 1 := by omega
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin 5,
      skewPotential V ⟨2 * r.1, by omega⟩ i j (x, t) *
        deriv (fun s => heatGradZ x s ⟨2 * r.1, by omega⟩ i) t +
      skewPotential V ⟨2 * r.1 + 1, by omega⟩ i j (x, t) *
        deriv (fun s => heatGradZ x s ⟨2 * r.1 + 1, by omega⟩ i) t =
      if i = r then skewB V r i j (x, t) else 0 := by
    intro i
    rw [deriv_heatGradZ_eq, deriv_heatGradZ_eq]
    unfold skewPotential
    have hlt0 : 2 * r.1 < 10 := by omega
    have hlt1 : 2 * r.1 + 1 < 10 := by omega
    simp only [dite_eq_left hlt0, dite_eq_left hlt1, hmod0, hmod1, ↓reduceIte, one_ne_zero]
    have hrf0 : (⟨(2 * r.1) / 2, by omega⟩ : Fin 15) = ⟨r.1, by omega⟩ := Fin.ext hdiv0
    have hrf1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin 15) = ⟨r.1, by omega⟩ := Fin.ext hdiv1
    have hrf50 : (⟨(2 * r.1) / 2, by omega⟩ : Fin 5) = r := Fin.ext hdiv0
    have hrf51 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin 5) = r := Fin.ext hdiv1
    simp only [hrf0, hrf1, hrf50, hrf51, hkSq, hkx]
    rw [hfreq i]
    by_cases hi : i = r
    · subst hi
      simp only [↓reduceIte]
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have htrig : Real.cos (x i) ^ 2 + Real.sin (x i) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x i)
      have hneg : (-1 : ℝ) * t = -t := by ring
      rw [hneg]
      calc
        (-Real.exp t * Real.cos (x i) * skewA V i i j (x, t) +
            Real.exp t * Real.sin (x i) * skewB V i i j (x, t)) *
          (1 * 1 * Real.exp (-t) * Real.sin (x i)) +
        (-Real.exp t * Real.sin (x i) * skewA V i i j (x, t) -
            Real.exp t * Real.cos (x i) * skewB V i i j (x, t)) *
          (-1 * 1 * Real.exp (-t) * Real.cos (x i))
          = (Real.exp t * Real.exp (-t)) *
            (Real.cos (x i) ^ 2 + Real.sin (x i) ^ 2) * skewB V i i j (x, t) := by ring
        _ = skewB V i i j (x, t) := by rw [hexp, htrig]; ring
    · simp [hi]
  simp_rw [hterm]
  simp

private lemma pair_diag_spatial (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (q : Fin 4) (j μ : Fin 5) (x : Fin 5 → ℝ) (t : ℝ) :
    let q' : Fin 5 := ⟨q.1 + 1, by omega⟩
    (∑ i : Fin 5,
      skewPotential V ⟨10 + 2 * q.1, by omega⟩ i j (x, t) *
        partialX (fun y => heatGradZ y t ⟨10 + 2 * q.1, by omega⟩ i) μ x) +
    (∑ i : Fin 5,
      skewPotential V ⟨10 + 2 * q.1 + 1, by omega⟩ i j (x, t) *
        partialX (fun y => heatGradZ y t ⟨10 + 2 * q.1 + 1, by omega⟩ i) μ x) =
      V q' ⟨q'.1, by omega⟩ (x, t) *
        ((if j = q' then (1 : ℝ) else 0) - (if j = 0 then (1 : ℝ) else 0)) *
        ((if μ = 0 then (1 : ℝ) else 0) + (if μ = q' then (1 : ℝ) else 0)) := by
  dsimp only
  set q' : Fin 5 := ⟨q.1 + 1, by omega⟩
  have hfreq : ∀ m : Fin 5, (heatFreq ⟨5 + q.1, by omega⟩ m : ℝ) =
      (if m = 0 then 1 else 0) + (if m = q' then 1 else 0) := by
    intro m; fin_cases q <;> fin_cases m <;> norm_num [heatFreq, q']
  have hkSq : (∑ m : Fin 5, ((heatFreq ⟨5 + q.1, by omega⟩ m : ℝ) ^ 2)) = 2 := by
    fin_cases q <;> norm_num [heatFreq, Fin.sum_univ_five]
  have hkx : (∑ m : Fin 5, (heatFreq ⟨5 + q.1, by omega⟩ m : ℝ) * x m) = x 0 + x q' := by
    fin_cases q <;> simp [heatFreq, q', Fin.sum_univ_five]
  have hdiv0 : (10 + 2 * q.1) / 2 = 5 + q.1 := by omega
  have hdiv1 : (10 + 2 * q.1 + 1) / 2 = 5 + q.1 := by omega
  have hmod0 : (10 + 2 * q.1) % 2 = 0 := by omega
  have hmod1 : (10 + 2 * q.1 + 1) % 2 = 1 := by omega
  have hq0 : (10 + 2 * q.1 - 10) / 2 = q.1 := by omega
  have hq1 : (10 + 2 * q.1 + 1 - 10) / 2 = q.1 := by omega
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin 5,
      skewPotential V ⟨10 + 2 * q.1, by omega⟩ i j (x, t) *
        partialX (fun y => heatGradZ y t ⟨10 + 2 * q.1, by omega⟩ i) μ x +
      skewPotential V ⟨10 + 2 * q.1 + 1, by omega⟩ i j (x, t) *
        partialX (fun y => heatGradZ y t ⟨10 + 2 * q.1 + 1, by omega⟩ i) μ x =
      skewC V q i j (x, t) * (heatFreq ⟨5 + q.1, by omega⟩ i : ℝ) *
        (heatFreq ⟨5 + q.1, by omega⟩ μ : ℝ) := by
    intro i
    rw [partialX_heatGradZ_eq, partialX_heatGradZ_eq]
    unfold skewPotential
    have hge0 : ¬(10 + 2 * q.1 < 10) := by omega
    have hge1 : ¬(10 + 2 * q.1 + 1 < 10) := by omega
    have hlt0 : 10 + 2 * q.1 < 18 := by omega
    have hlt1 : 10 + 2 * q.1 + 1 < 18 := by omega
    simp only [dite_eq_right hge0, dite_eq_right hge1, dite_eq_left hlt0, dite_eq_left hlt1,
      hmod0, hmod1, ↓reduceIte, one_ne_zero]
    have hrf0 : (⟨(10 + 2 * q.1) / 2, by omega⟩ : Fin 15) = ⟨5 + q.1, by omega⟩ := Fin.ext hdiv0
    have hrf1 : (⟨(10 + 2 * q.1 + 1) / 2, by omega⟩ : Fin 15) = ⟨5 + q.1, by omega⟩ := Fin.ext hdiv1
    have hqf0 : (⟨(10 + 2 * q.1 - 10) / 2, by omega⟩ : Fin 4) = q := Fin.ext hq0
    have hqf1 : (⟨(10 + 2 * q.1 + 1 - 10) / 2, by omega⟩ : Fin 4) = q := Fin.ext hq1
    have hq'0 : (⟨(10 + 2 * q.1 - 10) / 2 + 1, by omega⟩ : Fin 5) = q' :=
      Fin.ext (by dsimp [q']; omega)
    have hq'1 : (⟨(10 + 2 * q.1 + 1 - 10) / 2 + 1, by omega⟩ : Fin 5) = q' :=
      Fin.ext (by dsimp [q']; omega)
    simp only [hrf0, hrf1, hqf0, hqf1, hq'0, hq'1, hkSq, hkx]
    have hexp : Real.exp (2 * t) * Real.exp (-(2 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have htrig : Real.cos (x 0 + x q') ^ 2 + Real.sin (x 0 + x q') ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (x 0 + x q')
    have hneg : -(2 : ℝ) * t = -(2 * t) := by ring
    rw [hneg]
    calc
      -Real.exp (2 * t) * Real.cos (x 0 + x q') * skewC V q i j (x, t) *
        (-(heatFreq ⟨5 + q.1, by omega⟩ i : ℝ) * (heatFreq ⟨5 + q.1, by omega⟩ μ : ℝ) *
          Real.exp (-(2 * t)) * Real.cos (x 0 + x q')) +
      -Real.exp (2 * t) * Real.sin (x 0 + x q') * skewC V q i j (x, t) *
        (-(heatFreq ⟨5 + q.1, by omega⟩ i : ℝ) * (heatFreq ⟨5 + q.1, by omega⟩ μ : ℝ) *
          Real.exp (-(2 * t)) * Real.sin (x 0 + x q'))
        = (Real.exp (2 * t) * Real.exp (-(2 * t))) *
          (Real.cos (x 0 + x q') ^ 2 + Real.sin (x 0 + x q') ^ 2) *
          (skewC V q i j (x, t) * (heatFreq ⟨5 + q.1, by omega⟩ i : ℝ) *
            (heatFreq ⟨5 + q.1, by omega⟩ μ : ℝ)) := by ring
      _ = skewC V q i j (x, t) * (heatFreq ⟨5 + q.1, by omega⟩ i : ℝ) *
          (heatFreq ⟨5 + q.1, by omega⟩ μ : ℝ) := by rw [hexp, htrig]; ring
  simp_rw [hterm, ← Finset.sum_mul, hfreq]
  unfold skewC
  have hsum : (∑ i : Fin 5,
      V q' ⟨q'.1, by omega⟩ (x, t) *
        ((if i = 0 ∧ j = q' then (1 : ℝ) else 0) - (if i = q' ∧ j = 0 then (1 : ℝ) else 0)) *
        ((if i = 0 then 1 else 0) + (if i = q' then 1 else 0))) =
      V q' ⟨q'.1, by omega⟩ (x, t) *
        ((if j = q' then (1 : ℝ) else 0) - (if j = 0 then (1 : ℝ) else 0)) := by
    rw [Fin.sum_univ_five]
    fin_cases q <;> fin_cases j <;> simp [q']
  rw [hsum]

private lemma pair_diag_time (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (q : Fin 4) (j : Fin 5) (x : Fin 5 → ℝ) (t : ℝ) :
    (∑ i : Fin 5,
      skewPotential V ⟨10 + 2 * q.1, by omega⟩ i j (x, t) *
        deriv (fun s => heatGradZ x s ⟨10 + 2 * q.1, by omega⟩ i) t) +
    (∑ i : Fin 5,
      skewPotential V ⟨10 + 2 * q.1 + 1, by omega⟩ i j (x, t) *
        deriv (fun s => heatGradZ x s ⟨10 + 2 * q.1 + 1, by omega⟩ i) t) = 0 := by
  set q' : Fin 5 := ⟨q.1 + 1, by omega⟩
  have hkSq : (∑ m : Fin 5, ((heatFreq ⟨5 + q.1, by omega⟩ m : ℝ) ^ 2)) = 2 := by
    fin_cases q <;> norm_num [heatFreq, Fin.sum_univ_five]
  have hkx : (∑ m : Fin 5, (heatFreq ⟨5 + q.1, by omega⟩ m : ℝ) * x m) = x 0 + x q' := by
    fin_cases q <;> simp [heatFreq, q', Fin.sum_univ_five]
  have hdiv0 : (10 + 2 * q.1) / 2 = 5 + q.1 := by omega
  have hdiv1 : (10 + 2 * q.1 + 1) / 2 = 5 + q.1 := by omega
  have hmod0 : (10 + 2 * q.1) % 2 = 0 := by omega
  have hmod1 : (10 + 2 * q.1 + 1) % 2 = 1 := by omega
  have hq0 : (10 + 2 * q.1 - 10) / 2 = q.1 := by omega
  have hq1 : (10 + 2 * q.1 + 1 - 10) / 2 = q.1 := by omega
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [deriv_heatGradZ_eq, deriv_heatGradZ_eq]
  unfold skewPotential
  have hge0 : ¬(10 + 2 * q.1 < 10) := by omega
  have hge1 : ¬(10 + 2 * q.1 + 1 < 10) := by omega
  have hlt0 : 10 + 2 * q.1 < 18 := by omega
  have hlt1 : 10 + 2 * q.1 + 1 < 18 := by omega
  simp only [dite_eq_right hge0, dite_eq_right hge1, dite_eq_left hlt0, dite_eq_left hlt1,
    hmod0, hmod1, ↓reduceIte, one_ne_zero]
  have hrf0 : (⟨(10 + 2 * q.1) / 2, by omega⟩ : Fin 15) = ⟨5 + q.1, by omega⟩ := Fin.ext hdiv0
  have hrf1 : (⟨(10 + 2 * q.1 + 1) / 2, by omega⟩ : Fin 15) = ⟨5 + q.1, by omega⟩ := Fin.ext hdiv1
  have hqf0 : (⟨(10 + 2 * q.1 - 10) / 2, by omega⟩ : Fin 4) = q := Fin.ext hq0
  have hqf1 : (⟨(10 + 2 * q.1 + 1 - 10) / 2, by omega⟩ : Fin 4) = q := Fin.ext hq1
  have hq'0 : (⟨(10 + 2 * q.1 - 10) / 2 + 1, by omega⟩ : Fin 5) = q' :=
    Fin.ext (by dsimp [q']; omega)
  have hq'1 : (⟨(10 + 2 * q.1 + 1 - 10) / 2 + 1, by omega⟩ : Fin 5) = q' :=
    Fin.ext (by dsimp [q']; omega)
  simp only [hrf0, hrf1, hqf0, hqf1, hq'0, hq'1, hkSq, hkx]
  ring

private lemma sum_fin30_split (f : Fin 30 → ℝ)
    (hzero : ∀ α : Fin 30, 18 ≤ α.1 → f α = 0) :
    ∑ α : Fin 30, f α =
      (∑ r : Fin 5, (f ⟨2 * r.1, by omega⟩ + f ⟨2 * r.1 + 1, by omega⟩)) +
      (∑ q : Fin 4, (f ⟨10 + 2 * q.1, by omega⟩ + f ⟨10 + 2 * q.1 + 1, by omega⟩)) := by
  have hU : (Finset.univ : Finset (Fin 30)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
       18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29} := by decide
  rw [hU, Fin.sum_univ_five, Fin.sum_univ_four]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  rw [hzero 18 (by decide), hzero 19 (by decide), hzero 20 (by decide),
    hzero 21 (by decide), hzero 22 (by decide), hzero 23 (by decide), hzero 24 (by decide),
    hzero 25 (by decide), hzero 26 (by decide), hzero 27 (by decide), hzero 28 (by decide),
    hzero 29 (by decide)]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 +
    (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 +
    (0 + (0 + (0 + 0)))))))))))))))))))))))))))) =
    (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7) + (f 8 + f 9) +
    ((f 10 + f 11) + (f 12 + f 13) + (f 14 + f 15) + (f 16 + f 17))
  ring

private lemma skewPotential_spatial_contraction
    (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (htrace : ∀ x t, ∑ j : Fin 5, V j ⟨j.1, by omega⟩ (x, t) = 0)
    (j μ : Fin 5) (x : Fin 5 → ℝ) (t : ℝ) :
    ∑ α : Fin 30, ∑ i : Fin 5,
      skewPotential V α i j (x, t) * partialX (fun y => heatGradZ y t α i) μ x =
      V j ⟨μ.1, by omega⟩ (x, t) := by
  rw [sum_fin30_split]
  · simp_rw [pair_unit_spatial, pair_diag_spatial]
    have hunit : (∑ r : Fin 5, if μ = r then skewA V r r j (x, t) else 0) =
        skewA V μ μ j (x, t) := by
      rw [Finset.sum_eq_single μ]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · simp
    rw [hunit]
    change skewA V μ μ j (x, t) + diagContrib V j μ (x, t) = V j ⟨μ.1, by omega⟩ (x, t)
    by_cases hjμ : j = μ
    · subst hjμ
      have hA0 : skewA V j j j (x, t) = 0 := by unfold skewA; simp
      rw [hA0, zero_add]
      unfold diagContrib
      fin_cases j
      · have ht := htrace x t
        rw [Fin.sum_univ_five] at ht
        rw [Fin.sum_univ_four]
        simp at ht ⊢
        linarith
      · rw [Fin.sum_univ_four]; simp
      · rw [Fin.sum_univ_four]; simp
      · rw [Fin.sum_univ_four]; simp
      · rw [Fin.sum_univ_four]; simp
    · have hA : skewA V μ μ j (x, t) = V j ⟨μ.1, by omega⟩ (x, t) - diagContrib V j μ (x, t) := by
        unfold skewA
        simp [hjμ]
      rw [hA]
      ring
  · intro α hα
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold skewPotential
    have h1 : ¬(α.1 < 10) := by omega
    have h2 : ¬(α.1 < 18) := by omega
    rw [dite_eq_right h1, dite_eq_right h2, zero_mul]

private lemma skewPotential_time_contraction
    (V : Fin 5 → Fin 6 → (Fin 5 → ℝ) × ℝ → ℝ)
    (j : Fin 5) (x : Fin 5 → ℝ) (t : ℝ) :
    ∑ α : Fin 30, ∑ i : Fin 5,
      skewPotential V α i j (x, t) * deriv (fun s => heatGradZ x s α i) t =
      V j ⟨5, by omega⟩ (x, t) := by
  rw [sum_fin30_split]
  · simp_rw [pair_unit_time, pair_diag_time]
    simp only [Finset.sum_const_zero, add_zero]
    rw [Fin.sum_univ_five]
    unfold skewB
    fin_cases j <;> simp
  · intro α hα
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold skewPotential
    have h1 : ¬(α.1 < 10) := by omega
    have h2 : ¬(α.1 < 18) := by omega
    rw [dite_eq_right h1, dite_eq_right h2, zero_mul]

/-! ### 6. Final proof of Lemma 2.2 -/

private lemma skew_symm_double_sum_zero (Q S : Fin 5 → Fin 5 → ℝ)
    (hQ : ∀ i j, Q j i = -Q i j) (hS : ∀ i j, S i j = S j i) :
    ∑ i : Fin 5, ∑ j : Fin 5, Q i j * S i j = 0 := by
  have h1 : ∑ i : Fin 5, ∑ j : Fin 5, Q i j * S i j =
      -(∑ i : Fin 5, ∑ j : Fin 5, Q i j * S i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQ j i, hS i j]
    ring
  linarith

/-- **Lemma 2.2** (`\label{aux}`, §2.1):
Given smooth $(2\pi\mathbb{Z})^5$-periodic scalar fields $g_\mu$ ($\mu \in \{0,\dots,4\}$ spatial,
$\mu = 5$ time) with zero spatial mean at every time, there exists a smooth $(2\pi\mathbb{Z})^5$-periodic
$30 \times 5$ matrix field $H$ on $\mathbb{T}^5 \times \mathbb{R}$ such that $\operatorname{div} H = 0$
and $H : \partial_\mu Z = g_\mu$ for every space-time index $\mu$. -/
theorem lemma_3_aux_flux_proved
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
          g ⟨5, by omega⟩ (x, t)) := by
  obtain ⟨V, hV_sm, hV_per, hV_div, hV_trace⟩ :=
    exists_trace_free_div_right_inv g hg_smooth hg_per hg_mean
  let Q := skewPotential V
  have hQ_sm : ∀ α i j, ContDiff ℝ ∞ (Q α i j) := skewPotential_smooth V hV_sm
  have hQ_per : ∀ α i j t, IsPeriodic2Pi 5 (fun x => Q α i j (x, t)) := skewPotential_per V hV_per
  have hQ_skew : ∀ α i j p, Q α j i p = -Q α i j p := skewPotential_skew V
  let H : (Fin 5 → ℝ) × ℝ → Mat 30 5 := fun p α i =>
    ∑ j : Fin 5, partialX (fun y => Q α i j (y, p.2)) j p.1
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · refine contDiff_pi.2 fun α => contDiff_pi.2 fun i => ?_
    exact ContDiff.sum fun j _ => contDiff_partialX (hQ_sm α i j) j
  · intro t x m
    funext α i
    dsimp [H]
    exact Finset.sum_congr rfl fun j _ => isPeriodic2Pi_partialX (hQ_per α i j t) j x m
  · intro x t
    funext α
    dsimp [spatialDivAt, H]
    have hdiff : ∀ i j : Fin 5,
        DifferentiableAt ℝ (fun y => partialX (fun z => Q α i j (z, t)) j y) x := fun i j =>
      ((contDiff_partialX (hQ_sm α i j) j).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
    have hsum : ∑ i : Fin 5, partialX (fun y => ∑ j : Fin 5,
        partialX (fun z => Q α i j (z, t)) j y) i x =
      ∑ i : Fin 5, ∑ j : Fin 5,
        partialX (fun y => partialX (fun z => Q α i j (z, t)) j y) i x :=
      Finset.sum_congr rfl fun i _ => partialX_sum Finset.univ _ x (fun j _ => hdiff i j) i
    rw [hsum]
    have hneg : ∀ i j : Fin 5,
        partialX (fun y => partialX (fun z => Q α j i (z, t)) i y) j x =
        -partialX (fun y => partialX (fun z => Q α i j (z, t)) j y) i x := by
      intro i j
      have h1 : (fun z => Q α j i (z, t)) = fun z => -Q α i j (z, t) :=
        funext fun z => hQ_skew α i j (z, t)
      rw [h1]
      have h2 : (fun y => partialX (fun z => -Q α i j (z, t)) i y) =
          fun y => -partialX (fun z => Q α i j (z, t)) i y :=
        funext fun y => partialX_neg _ i y
      rw [h2, partialX_neg]
      congr 1
      have hsm : ContDiff ℝ ∞ (fun z => Q α i j (z, t)) :=
        (hQ_sm α i j).comp (contDiff_id.prodMk contDiff_const)
      exact partialX_comm hsm i j x
    have hself : (∑ i : Fin 5, ∑ j : Fin 5,
        partialX (fun y => partialX (fun z => Q α i j (z, t)) j y) i x) =
      -(∑ i : Fin 5, ∑ j : Fin 5,
        partialX (fun y => partialX (fun z => Q α i j (z, t)) j y) i x) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hneg j i
    linarith
  · intro x t
    constructor
    · intro μ
      unfold frobInner
      dsimp only [H]
      have hprod : ∀ α i j,
          partialX (fun y => Q α i j (y, t)) j x *
            partialX (fun y => heatGradZ y t α i) μ x =
          partialX (fun y => Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y) j x -
          Q α i j (x, t) * partialX (fun y => partialX (fun z => heatGradZ z t α i) μ y) j x := by
        intro α i j
        have hd1 : DifferentiableAt ℝ (fun y => Q α i j (y, t)) x :=
          ((hQ_sm α i j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
        have hd2 : DifferentiableAt ℝ (fun y => partialX (fun z => heatGradZ z t α i) μ y) x :=
          (contDiff_partialX_heatGradZ t α i μ).differentiable (by simp) x
        rw [partialX_mul hd1 hd2 j]
        ring
      simp_rw [Finset.sum_mul, hprod, Finset.sum_sub_distrib]
      have hterm2 : ∑ α : Fin 30, ∑ i : Fin 5, ∑ j : Fin 5,
          Q α i j (x, t) * partialX (fun y => partialX (fun z => heatGradZ z t α i) μ y) j x = 0 :=
        Finset.sum_eq_zero fun α _ =>
          skew_symm_double_sum_zero (fun i j => Q α i j (x, t))
            (fun i j => partialX (fun y => partialX (fun z => heatGradZ z t α i) μ y) j x)
            (fun i j => hQ_skew α i j (x, t))
            (fun i j => partialX_partialX_heatGradZ_symm x t α i j μ)
      rw [hterm2, sub_zero]
      have hswap : (∑ α : Fin 30, ∑ i : Fin 5, ∑ j : Fin 5,
          partialX (fun y => Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y) j x) =
        ∑ j : Fin 5, ∑ α : Fin 30, ∑ i : Fin 5,
          partialX (fun y => Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y) j x := by
        calc
          (∑ α : Fin 30, ∑ i : Fin 5, ∑ j : Fin 5,
              partialX (fun y => Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y) j x)
            = ∑ α : Fin 30, ∑ j : Fin 5, ∑ i : Fin 5,
              partialX (fun y => Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y) j x :=
              Finset.sum_congr rfl fun α _ => Finset.sum_comm
          _ = ∑ j : Fin 5, ∑ α : Fin 30, ∑ i : Fin 5,
              partialX (fun y => Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y) j x :=
              Finset.sum_comm
      rw [hswap]
      have hpull : ∀ j : Fin 5,
          (∑ α : Fin 30, ∑ i : Fin 5,
            partialX (fun y => Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y) j x) =
          partialX (fun y => ∑ α : Fin 30, ∑ i : Fin 5,
            Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y) j x := by
        intro j
        have hd : ∀ α i, DifferentiableAt ℝ (fun y =>
            Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y) x := fun α i =>
          (((hQ_sm α i j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).mul
            ((contDiff_partialX_heatGradZ t α i μ).differentiable (by simp) x)
        have houter := partialX_sum Finset.univ
          (fun (α : Fin 30) (y : Fin 5 → ℝ) =>
            ∑ i : Fin 5, Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y)
          x (fun α _ => DifferentiableAt.fun_sum fun i _ => hd α i) j
        rw [houter]
        exact Finset.sum_congr rfl fun α _ =>
          (partialX_sum Finset.univ
            (fun (i : Fin 5) (y : Fin 5 → ℝ) =>
              Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y)
            x (fun i _ => hd α i) j).symm
      simp_rw [hpull]
      have hcon : ∀ j : Fin 5,
          (fun y => ∑ α : Fin 30, ∑ i : Fin 5,
            Q α i j (y, t) * partialX (fun z => heatGradZ z t α i) μ y) =
          fun y => V j ⟨μ.1, by omega⟩ (y, t) := fun j =>
        funext fun y => skewPotential_spatial_contraction V hV_trace j μ y t
      simp_rw [hcon]
      exact hV_div ⟨μ.1, by omega⟩ x t
    · unfold frobInner
      dsimp only [H]
      have hprod : ∀ α i j,
          partialX (fun y => Q α i j (y, t)) j x *
            deriv (fun s => heatGradZ x s α i) t =
          partialX (fun y => Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t) j x -
          Q α i j (x, t) * partialX (fun y => deriv (fun s => heatGradZ y s α i) t) j x := by
        intro α i j
        have hd1 : DifferentiableAt ℝ (fun y => Q α i j (y, t)) x :=
          ((hQ_sm α i j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
        have hd2 : DifferentiableAt ℝ (fun y => deriv (fun s => heatGradZ y s α i) t) x :=
          (contDiff_deriv_heatGradZ t α i).differentiable (by simp) x
        rw [partialX_mul hd1 hd2 j]
        ring
      simp_rw [Finset.sum_mul, hprod, Finset.sum_sub_distrib]
      have hterm2 : ∑ α : Fin 30, ∑ i : Fin 5, ∑ j : Fin 5,
          Q α i j (x, t) * partialX (fun y => deriv (fun s => heatGradZ y s α i) t) j x = 0 :=
        Finset.sum_eq_zero fun α _ =>
          skew_symm_double_sum_zero (fun i j => Q α i j (x, t))
            (fun i j => partialX (fun y => deriv (fun s => heatGradZ y s α i) t) j x)
            (fun i j => hQ_skew α i j (x, t))
            (fun i j => partialX_deriv_heatGradZ_symm x t α i j)
      rw [hterm2, sub_zero]
      have hswap : (∑ α : Fin 30, ∑ i : Fin 5, ∑ j : Fin 5,
          partialX (fun y => Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t) j x) =
        ∑ j : Fin 5, ∑ α : Fin 30, ∑ i : Fin 5,
          partialX (fun y => Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t) j x := by
        calc
          (∑ α : Fin 30, ∑ i : Fin 5, ∑ j : Fin 5,
              partialX (fun y => Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t) j x)
            = ∑ α : Fin 30, ∑ j : Fin 5, ∑ i : Fin 5,
              partialX (fun y => Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t) j x :=
              Finset.sum_congr rfl fun α _ => Finset.sum_comm
          _ = ∑ j : Fin 5, ∑ α : Fin 30, ∑ i : Fin 5,
              partialX (fun y => Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t) j x :=
              Finset.sum_comm
      rw [hswap]
      have hpull : ∀ j : Fin 5,
          (∑ α : Fin 30, ∑ i : Fin 5,
            partialX (fun y => Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t) j x) =
          partialX (fun y => ∑ α : Fin 30, ∑ i : Fin 5,
            Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t) j x := by
        intro j
        have hd : ∀ α i, DifferentiableAt ℝ (fun y =>
            Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t) x := fun α i =>
          (((hQ_sm α i j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).mul
            ((contDiff_deriv_heatGradZ t α i).differentiable (by simp) x)
        have houter := partialX_sum Finset.univ
          (fun (α : Fin 30) (y : Fin 5 → ℝ) =>
            ∑ i : Fin 5, Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t)
          x (fun α _ => DifferentiableAt.fun_sum fun i _ => hd α i) j
        rw [houter]
        exact Finset.sum_congr rfl fun α _ =>
          (partialX_sum Finset.univ
            (fun (i : Fin 5) (y : Fin 5 → ℝ) =>
              Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t)
            x (fun i _ => hd α i) j).symm
      simp_rw [hpull]
      have hcon : ∀ j : Fin 5,
          (fun y => ∑ α : Fin 30, ∑ i : Fin 5,
            Q α i j (y, t) * deriv (fun s => heatGradZ y s α i) t) =
          fun y => V j ⟨5, by omega⟩ (y, t) := fun j =>
        funext fun y => skewPotential_time_contraction V j y t
      simp_rw [hcon]
      exact hV_div ⟨5, by omega⟩ x t

end GradientFlowBlowup5D
