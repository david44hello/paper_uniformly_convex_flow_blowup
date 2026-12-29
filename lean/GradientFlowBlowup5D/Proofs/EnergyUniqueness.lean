-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib

/-!
# Uniqueness of Energy Solutions for Uniformly Convex Gradient Flows on $\mathbb{T}^n$

Proves Section 5.1 of the paper: for any smooth uniformly convex density $F$ with globally bounded
Hessian ($0 < \lambda I \le D^2 F \le \Lambda I$), any two energy solutions on $[-1, 0]$ with
the same initial trace agree in $L^2(\mathbb{T}^n)$ at every $t \in [-1, 0]$.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

namespace GradientFlowBlowup5D

private lemma frobNormSq_nonneg_aux {m n : ℕ} (V : Mat m n) :
    0 ≤ frobNormSq V := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma vecNormSq_nonneg_aux {m : ℕ} (v : Fin m → ℝ) :
    0 ≤ vecNormSq v := by
  unfold vecNormSq vecInner
  exact Finset.sum_nonneg fun a _ => mul_self_nonneg _

private lemma matrix_expansion {m n : ℕ} (V : Mat m n) :
    (∑ a : Fin m, ∑ j : Fin n,
      V a j • (Pi.single a (Pi.single j (1 : ℝ)) : Mat m n)) = V := by
  classical
  funext b k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro j _
    simp [Ne.symm ha]
  · simp

private lemma fderiv_eq_flux_pairing {m n : ℕ} (F : Mat m n → ℝ)
    (P V : Mat m n) :
    fderiv ℝ F P V = frobInner (fluxOf F P) V := by
  calc
    fderiv ℝ F P V =
        fderiv ℝ F P (∑ a : Fin m, ∑ j : Fin n,
          V a j • (Pi.single a (Pi.single j (1 : ℝ)) : Mat m n)) := by
      rw [matrix_expansion]
    _ = frobInner (fluxOf F P) V := by
      simp only [map_sum, map_smul, smul_eq_mul, frobInner, fluxOf, mul_comm]

private lemma flux_diff_pairing {m n : ℕ} (F : Mat m n → ℝ)
    (A B V : Mat m n) :
    frobInner (fluxOf F A - fluxOf F B) V =
      fderiv ℝ F A V - fderiv ℝ F B V := by
  rw [fderiv_eq_flux_pairing, fderiv_eq_flux_pairing]
  simp only [frobInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma hessian_diagonal_bounds {m n : ℕ} {F : Mat m n → ℝ}
    {lam Lam : ℝ} (hF : IsUniformlyConvexDensity m n F lam Lam)
    (P V : Mat m n) :
    lam * frobNormSq V ≤ fderiv ℝ (fderiv ℝ F) P V V ∧
    fderiv ℝ (fderiv ℝ F) P V V ≤ Lam * frobNormSq V := by
  have h := hF.2.2.2 P V
  have heq : iteratedFDeriv ℝ 2 F P ![V, V] =
      fderiv ℝ (fderiv ℝ F) P V V := by
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]; rfl
  rw [heq] at h
  exact h

private lemma flux_pairing_mean_value {m n : ℕ} {F : Mat m n → ℝ}
    {lam Lam : ℝ} (hF : IsUniformlyConvexDensity m n F lam Lam)
    (A B V : Mat m n) :
    ∃ P : Mat m n, frobInner (fluxOf F A - fluxOf F B) V =
      fderiv ℝ (fderiv ℝ F) P (A - B) V := by
  let D : Mat m n := A - B
  let γ : ℝ → Mat m n := fun s => B + s • D
  let g : ℝ → ℝ := fun s => fderiv ℝ F (γ s) V
  let g' : ℝ → ℝ := fun s => fderiv ℝ (fderiv ℝ F) (γ s) D V
  have hc : ContDiff ℝ 1 (fderiv ℝ F) :=
    hF.2.2.1.fderiv_right (by decide)
  have hd : Differentiable ℝ (fderiv ℝ F) :=
    hc.differentiable (by simp)
  have hg (s : ℝ) : HasDerivAt g (g' s) s := by
    have hγ : HasDerivAt γ D s := by
      simpa only [γ, one_smul] using
        ((hasDerivAt_id' s).smul_const D).const_add B
    have hcomp : HasDerivAt (fun r => fderiv ℝ F (γ r))
        (fderiv ℝ (fderiv ℝ F) (γ s) D) s :=
      (hd (γ s)).hasFDerivAt.comp_hasDerivAt s hγ
    exact (ContinuousLinearMap.apply ℝ ℝ V).hasFDerivAt.comp_hasDerivAt s hcomp
  have hgc : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    intro s _
    exact (hg s).continuousAt.continuousWithinAt
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope g g'
    (show (0 : ℝ) < 1 by norm_num) hgc (fun s _ => hg s)
  have hzero : γ 0 = B := by
    simp [γ]
  have hone : γ 1 = A := by
    simp only [γ, D, one_smul]
    abel
  refine ⟨γ s, ?_⟩
  rw [flux_diff_pairing]
  simpa only [slope_def_field, sub_zero, div_one, g, g', hone, hzero, D]
    using hs.symm

private lemma hessian_mixed_bound {m n : ℕ} {F : Mat m n → ℝ}
    {lam Lam : ℝ} (hF : IsUniformlyConvexDensity m n F lam Lam)
    (P D V : Mat m n)
    (heq : frobNormSq V = fderiv ℝ (fderiv ℝ F) P D V) :
    frobNormSq V ≤ Lam ^ 2 * frobNormSq D := by
  let H := fderiv ℝ (fderiv ℝ F) P
  have hLam : 0 < Lam := lt_of_lt_of_le hF.1 hF.2.1
  have hs : IsSymmSndFDerivAt ℝ F P :=
    hF.2.2.1.contDiffAt.isSymmSndFDerivAt (by simp)
  have hswap : H V D = H D V := hs V D
  have hnonneg (W : Mat m n) : 0 ≤ H W W :=
    le_trans (mul_nonneg hF.1.le (frobNormSq_nonneg_aux W))
      (hessian_diagonal_bounds hF P W).1
  have hD : H D D ≤ Lam * frobNormSq D :=
    (hessian_diagonal_bounds hF P D).2
  have hV : H V V ≤ Lam * frobNormSq V :=
    (hessian_diagonal_bounds hF P V).2
  have hpos := hnonneg (Lam • D - V)
  have hleft (X : Mat m n) :
      H (Lam • D - V) X = Lam * H D X - H V X := by
    rw [map_sub, map_smul]; rfl
  have hexpand : H (Lam • D - V) (Lam • D - V) =
      Lam ^ 2 * H D D - 2 * Lam * H D V + H V V := by
    rw [hleft]
    simp only [map_sub, map_smul, smul_eq_mul, hswap]
    ring
  change frobNormSq V = H D V at heq
  rw [hexpand, ← heq] at hpos
  apply le_of_mul_le_mul_left _ hLam
  linarith only [hpos, hV, mul_le_mul_of_nonneg_left hD (sq_nonneg Lam)]

/-- Monotonicity and Lipschitz bounds for the flux $DF$ of a uniformly convex density
$0 < \lambda I \le D^2 F \le \Lambda I$. -/
theorem flux_monotone_and_lipschitz {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam) (A B : Mat m n) :
    lam * frobNormSq (A - B) ≤ frobInner (fluxOf F A - fluxOf F B) (A - B) ∧
    frobNormSq (fluxOf F A - fluxOf F B) ≤ Lam ^ 2 * frobNormSq (A - B) := by
  constructor
  · obtain ⟨P, hP⟩ := flux_pairing_mean_value hF A B (A - B)
    rw [hP]
    exact (hessian_diagonal_bounds hF P (A - B)).1
  · obtain ⟨P, hP⟩ :=
      flux_pairing_mean_value hF A B (fluxOf F A - fluxOf F B)
    exact hessian_mixed_bound hF P (A - B) (fluxOf F A - fluxOf F B) hP

noncomputable section

open Filter Set

private abbrev Space (n : ℕ) := Fin n → ℝ
private abbrev Freq (n : ℕ) := Fin n → ℤ
private abbrev ScalarField (n : ℕ) := Space n × ℝ → ℝ

private def cellMeasure (n : ℕ) : Measure (Space n) :=
  volume.restrict (torusCell n)

private def timeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioo (-1 : ℝ) T)

private def cylinder (n : ℕ) (T : ℝ) : Measure (Space n × ℝ) :=
  (cellMeasure n).prod (timeMeasure T)

private instance cellMeasure_finite (n : ℕ) : IsFiniteMeasure (cellMeasure n) where
  measure_univ_lt_top := by
    rw [cellMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    have hs : torusCell n ⊆
        Icc (fun _ : Fin n => -Real.pi) (fun _ : Fin n => Real.pi) := by
      intro x hx
      exact ⟨fun i => (hx i (mem_univ i)).1.le,
        fun i => (hx i (mem_univ i)).2⟩
    exact lt_of_le_of_lt (measure_mono hs) isCompact_Icc.measure_lt_top

private instance timeMeasure_finite (T : ℝ) : IsFiniteMeasure (timeMeasure T) where
  measure_univ_lt_top := by
    rw [timeMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact lt_of_le_of_lt (measure_mono Ioo_subset_Icc_self)
      isCompact_Icc.measure_lt_top

private instance cylinder_finite (n : ℕ) (T : ℝ) :
    IsFiniteMeasure (cylinder n T) := by
  unfold cylinder
  infer_instance

private lemma cylinder_eq (n : ℕ) (T : ℝ) :
    cylinder n T =
      volume.restrict (torusCell n ×ˢ Ioo (-1 : ℝ) T) := by
  unfold cylinder cellMeasure timeMeasure
  rw [Measure.prod_restrict]
  rfl

private lemma timeMeasure_mono {S T : ℝ} (h : S ≤ T) :
    timeMeasure S ≤ timeMeasure T := by
  exact Measure.restrict_mono
    (show Ioo (-1 : ℝ) S ⊆ Ioo (-1 : ℝ) T from
      fun _ hx => ⟨hx.1, hx.2.trans_le h⟩) le_rfl

private lemma cylinder_mono (n : ℕ) {S T : ℝ} (h : S ≤ T) :
    cylinder n S ≤ cylinder n T := by
  rw [cylinder_eq, cylinder_eq]
  apply Measure.restrict_mono _ le_rfl
  intro p hp
  exact ⟨hp.1, hp.2.1, hp.2.2.trans_le h⟩

private lemma time_mem_ae (T : ℝ) :
    ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (-1 : ℝ) T :=
  ae_restrict_mem measurableSet_Ioo

private lemma vec_entry_bound {m : ℕ} (v : Fin m → ℝ) (a : Fin m) :
    (v a) ^ 2 ≤ vecNormSq v := by
  unfold vecNormSq vecInner
  rw [pow_two]
  exact Finset.single_le_sum
    (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ a)

private lemma mat_entry_bound {m n : ℕ} (V : Mat m n) (a : Fin m) (j : Fin n) :
    (V a j) ^ 2 ≤ frobNormSq V := by
  unfold frobNormSq frobInner
  rw [pow_two]
  calc
    _ ≤ ∑ i : Fin n, V a i * V a i :=
      Finset.single_le_sum (fun i _ => mul_self_nonneg (V a i))
        (Finset.mem_univ j)
    _ ≤ ∑ b : Fin m, ∑ i : Fin n, V b i * V b i :=
      Finset.single_le_sum
        (fun b _ => Finset.sum_nonneg fun i _ => mul_self_nonneg (V b i))
        (Finset.mem_univ a)

private lemma vec_entry_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : ℕ} {v : α → Fin m → ℝ}
    (hv : AEStronglyMeasurable v μ)
    (hi : Integrable (fun x => vecNormSq (v x)) μ) (a : Fin m) :
    MemLp (fun x => v x a) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => v x a) μ :=
    (continuous_apply a).comp_aestronglyMeasurable hv
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply hi.mono' (hm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact vec_entry_bound (v x) a

private lemma mat_entry_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m n : ℕ} {V : α → Mat m n}
    (hV : AEStronglyMeasurable V μ)
    (hi : Integrable (fun x => frobNormSq (V x)) μ) (a : Fin m) (j : Fin n) :
    MemLp (fun x => V x a j) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => V x a j) μ :=
    (continuous_apply j).comp_aestronglyMeasurable
      ((continuous_apply a).comp_aestronglyMeasurable hV)
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply hi.mono' (hm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mat_entry_bound (V x) a j

private lemma flux_entry_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam)
    {V : α → Mat m n} (hV : AEStronglyMeasurable V μ)
    (hi : Integrable (fun x => frobNormSq (V x)) μ) (a : Fin m) (j : Fin n) :
    MemLp (fun x => fluxOf F (V x) a j) 2 μ := by
  let c := fluxOf F 0 a j
  let f : α → ℝ := fun x => fluxOf F (V x) a j - c
  have hc : ContDiff ℝ 1 (fderiv ℝ F) :=
    hF.2.2.1.fderiv_right (by decide)
  have hcont : Continuous (fun P : Mat m n => fluxOf F P a j) := by
    exact (ContinuousLinearMap.apply ℝ ℝ
      (Pi.single a (Pi.single j (1 : ℝ)) : Mat m n)).continuous.comp hc.continuous
  have hm : AEStronglyMeasurable f μ :=
    (hcont.comp_aestronglyMeasurable hV).sub aestronglyMeasurable_const
  have hf : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq hm).mpr
    apply (hi.const_mul (Lam ^ 2)).mono' (hm.pow 2)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := (flux_monotone_and_lipschitz hF (V x) 0).2
    rw [sub_zero] at h
    exact (mat_entry_bound (fluxOf F (V x) - fluxOf F 0) a j).trans h
  have hconst : MemLp (fun _ : α => c) 2 μ := memLp_const c
  have he : f + (fun _ : α => c) = (fun x => fluxOf F (V x) a j) := by
    funext x
    simp [f]
  rw [← he]
  exact hf.add hconst

private lemma scalar_sq_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun x => f x ^ 2) μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf

private lemma scalar_mul_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := by
  apply ((scalar_sq_integrable hf).add (scalar_sq_integrable hg)).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards with x
  change ‖f x * g x‖ ≤ f x ^ 2 + g x ^ 2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x + g x),
    sq_nonneg (f x), sq_nonneg (g x)]

private lemma integral_finite_sum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, Integrable (f j) μ :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : Integrable (fun x => ∑ j ∈ s, f j x) μ :=
      integrable_finsetSum s hs
    simp only [Finset.sum_insert hi, integral_add hi' hsum, ih hs]

private lemma finite_sum_hasSum {ι κ : Type*} (s : Finset κ)
    (f : κ → ι → ℝ) (g : κ → ℝ)
    (h : ∀ j ∈ s, HasSum (f j) (g j)) :
    HasSum (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hj' := h j (Finset.mem_insert_self j s)
    have hs := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    simpa only [Finset.sum_insert hj, Pi.add_apply] using hj'.add hs

private def phase {n : ℕ} (k : Freq n) : Space n →L[ℝ] ℝ :=
  ∑ j : Fin n, (k j : ℝ) • ContinuousLinearMap.proj j

private def cosine {n : ℕ} (k : Freq n) (x : Space n) : ℝ :=
  Real.cos (phase k x)

private def sine {n : ℕ} (k : Freq n) (x : Space n) : ℝ :=
  Real.sin (phase k x)

private def frequency {n : ℕ} (k : Freq n) : Fin n → ℝ :=
  fun j => (k j : ℝ)

private structure SpatialTest {n : ℕ} (ψ : Space n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  periodic : IsPeriodic2Pi n ψ
  bound : ∀ x, |ψ x| ≤ 1

private structure Wave {n : ℕ} (ψ ξ : Space n → ℝ) (r : Fin n → ℝ) : Prop where
  first : SpatialTest ψ
  second : SpatialTest ξ
  derivative : ∀ j x, partialX ψ j x = -(r j) * ξ x

private lemma phase_apply {n : ℕ} (k : Freq n) (x : Space n) :
    phase k x = ∑ j : Fin n, (k j : ℝ) * x j := by
  change (ContinuousLinearMap.apply ℝ ℝ x) (phase k) = _
  unfold phase
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rfl

private lemma phase_single {n : ℕ} (k : Freq n) (j : Fin n) :
    phase k (Pi.single j (1 : ℝ)) = (k j : ℝ) := by
  rw [phase_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private lemma phase_translate {n : ℕ} (k l : Freq n) (x : Space n) :
    phase k (fun i => x i + 2 * Real.pi * (l i : ℝ)) =
      phase k x + (↑(∑ i : Fin n, k i * l i) : ℝ) * (2 * Real.pi) := by
  rw [phase_apply, phase_apply]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma cosine_test {n : ℕ} (k : Freq n) : SpatialTest (cosine k) := by
  constructor
  · exact Real.contDiff_cos.comp (phase k).contDiff
  · intro x l
    unfold cosine
    rw [phase_translate, Real.cos_add_int_mul_two_pi]
  · intro x
    exact Real.abs_cos_le_one _

private lemma sine_test {n : ℕ} (k : Freq n) : SpatialTest (sine k) := by
  constructor
  · exact Real.contDiff_sin.comp (phase k).contDiff
  · intro x l
    unfold sine
    rw [phase_translate, Real.sin_add_int_mul_two_pi]
  · intro x
    exact Real.abs_sin_le_one _

private lemma cosine_wave {n : ℕ} (k : Freq n) :
    Wave (cosine k) (sine k) (frequency k) := by
  refine ⟨cosine_test k, sine_test k, ?_⟩
  intro j x
  have hd := (Real.hasDerivAt_cos (phase k x)).comp_hasFDerivAt x
    (phase k).hasFDerivAt
  unfold partialX cosine sine frequency
  rw [show fderiv ℝ (fun y => Real.cos (phase k y)) x =
      (-Real.sin (phase k x)) • phase k from hd.fderiv]
  change (-Real.sin (phase k x)) * phase k (Pi.single j (1 : ℝ)) = _
  rw [phase_single]
  ring

private lemma sine_wave {n : ℕ} (k : Freq n) :
    Wave (sine k) (cosine k) (-frequency k) := by
  refine ⟨sine_test k, cosine_test k, ?_⟩
  intro j x
  have hd := (Real.hasDerivAt_sin (phase k x)).comp_hasFDerivAt x
    (phase k).hasFDerivAt
  unfold partialX cosine sine frequency
  rw [show fderiv ℝ (fun y => Real.sin (phase k y)) x =
      Real.cos (phase k x) • phase k from hd.fderiv]
  change Real.cos (phase k x) * phase k (Pi.single j (1 : ℝ)) = _
  rw [phase_single, Pi.neg_apply, neg_neg]
  ring

private def coefficient {n : ℕ} (ψ f : Space n → ℝ) : ℝ :=
  ∫ x, f x * ψ x ∂cellMeasure n

private def projected {n : ℕ} (ψ : Space n → ℝ) (u : ScalarField n) (t : ℝ) : ℝ :=
  coefficient ψ (fun x => u (x, t))

private def rate {n : ℕ} (r : Fin n → ℝ) (ξ : Space n → ℝ)
    (q : Fin n → ScalarField n) (t : ℝ) : ℝ :=
  ∑ j : Fin n, r j * projected ξ (q j) t

private def modePair {n : ℕ} (k : Freq n) (f g : Space n → ℝ) : ℝ :=
  coefficient (cosine k) f * coefficient (cosine k) g +
    coefficient (sine k) f * coefficient (sine k) g

private def modePairAt {n : ℕ} (k : Freq n) (f g : ScalarField n) (t : ℝ) : ℝ :=
  modePair k (fun x => f (x, t)) (fun x => g (x, t))

private lemma test_memLp {n : ℕ} {ψ : Space n → ℝ} (hψ : SpatialTest ψ) :
    MemLp ψ 2 (cellMeasure n) := by
  apply MemLp.of_bound hψ.smooth.continuous.aestronglyMeasurable 1
  filter_upwards with x
  simpa only [Real.norm_eq_abs] using hψ.bound x

private lemma coefficient_integrable {n : ℕ} {ψ f : Space n → ℝ}
    (hψ : SpatialTest ψ) (hf : MemLp f 2 (cellMeasure n)) :
    Integrable (fun x => f x * ψ x) (cellMeasure n) :=
  scalar_mul_integrable hf (test_memLp hψ)

private lemma coefficient_sub {n : ℕ} {ψ f g : Space n → ℝ}
    (hψ : SpatialTest ψ) (hf : MemLp f 2 (cellMeasure n))
    (hg : MemLp g 2 (cellMeasure n)) :
    coefficient ψ (fun x => f x - g x) = coefficient ψ f - coefficient ψ g := by
  unfold coefficient
  simp only [sub_mul]
  exact integral_sub (coefficient_integrable hψ hf) (coefficient_integrable hψ hg)

private lemma coefficient_sq_bound {n : ℕ} {ψ f : Space n → ℝ}
    (hψ : SpatialTest ψ) (hf : MemLp f 2 (cellMeasure n)) :
    coefficient ψ f ^ 2 ≤
      ((cellMeasure n).real univ + 1) * ∫ x, f x ^ 2 ∂cellMeasure n := by
  let μ := cellMeasure n
  let A := coefficient ψ f
  let B := ∫ x, f x ^ 2 ∂μ
  let K := μ.real univ + 1
  have hK : 0 < K := by
    unfold K
    positivity
  let c := A / K
  have hc : K * c = A := by
    unfold c
    field_simp
  have hleft := (coefficient_integrable hψ hf).const_mul (2 * c)
  have hright := (scalar_sq_integrable hf).add
    (integrable_const (μ := cellMeasure n) (c ^ 2))
  have hineq : 2 * c * A ≤ B + μ.real univ * c ^ 2 := by
    have h := integral_mono hleft hright (fun x => by
      change 2 * c * (f x * ψ x) ≤ f x ^ 2 + c ^ 2
      have hp := abs_le.mp (hψ.bound x)
      have hsq : ψ x ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
      have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg (f x))
      nlinarith [sq_nonneg (f x * ψ x - c)])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_add (scalar_sq_integrable hf)
      (integrable_const (c ^ 2)), integral_const, smul_eq_mul] at h
    exact h
  have hAc : A * c ≤ B := by
    have he : (μ.real univ + 1) * c * c = A * c :=
      congrArg (fun z : ℝ => z * c) hc
    nlinarith only [hineq, he, sq_nonneg c]
  change A ^ 2 ≤ K * B
  rw [pow_two, mul_comm K, ← div_le_iff₀ hK, mul_div_assoc]
  exact hAc

private lemma slice_memLp {n : ℕ} {T : ℝ} {u : ScalarField n}
    (hu : MemLp u 2 (cylinder n T)) :
    ∀ᵐ t ∂timeMeasure T, MemLp (fun x => u (x, t)) 2 (cellMeasure n) := by
  have hi := hu.integrable (by norm_num)
  have hs := scalar_sq_integrable hu
  unfold cylinder at hi hs
  filter_upwards [hi.prod_left_ae, hs.prod_left_ae] with t ht hts
  exact (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr hts

private lemma projected_memLp {n : ℕ} {T : ℝ} {ψ : Space n → ℝ}
    {u : ScalarField n} (hψ : SpatialTest ψ)
    (hu : MemLp u 2 (cylinder n T)) :
    MemLp (projected ψ u) 2 (timeMeasure T) := by
  have htest : MemLp (fun p : Space n × ℝ => ψ p.1) 2 (cylinder n T) := by
    apply MemLp.of_bound
      (hψ.smooth.continuous.comp continuous_fst).aestronglyMeasurable 1
    filter_upwards with p
    change ‖ψ p.1‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact hψ.bound p.1
  have hi := scalar_mul_integrable hu htest
  have hs := scalar_sq_integrable hu
  unfold cylinder at hi hs
  have hm : AEStronglyMeasurable (projected ψ u) (timeMeasure T) :=
    hi.integral_prod_right.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (hs.integral_prod_right.const_mul
    ((cellMeasure n).real univ + 1)).mono' (hm.pow 2)
  filter_upwards [slice_memLp hu] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact coefficient_sq_bound hψ ht

private lemma projected_sub_ae {n : ℕ} {T : ℝ} {ψ : Space n → ℝ}
    {u v : ScalarField n} (hψ : SpatialTest ψ)
    (hu : MemLp u 2 (cylinder n T)) (hv : MemLp v 2 (cylinder n T)) :
    ∀ᵐ t ∂timeMeasure T,
      projected ψ (u - v) t = projected ψ u t - projected ψ v t := by
  filter_upwards [slice_memLp hu, slice_memLp hv] with t ht ht'
  exact coefficient_sub hψ ht ht'

private lemma rate_integrable {n : ℕ} {T : ℝ} {ξ : Space n → ℝ}
    {q : Fin n → ScalarField n} (r : Fin n → ℝ) (hξ : SpatialTest ξ)
    (hq : ∀ j, MemLp (q j) 2 (cylinder n T)) :
    Integrable (rate r ξ q) (timeMeasure T) := by
  unfold rate
  exact integrable_finsetSum Finset.univ fun j _ =>
    ((projected_memLp hξ (hq j)).integrable (by norm_num)).const_mul (r j)

private lemma rate_sub_ae {n : ℕ} {T : ℝ} {ξ : Space n → ℝ}
    {q₁ q₂ : Fin n → ScalarField n} (r : Fin n → ℝ) (hξ : SpatialTest ξ)
    (hq₁ : ∀ j, MemLp (q₁ j) 2 (cylinder n T))
    (hq₂ : ∀ j, MemLp (q₂ j) 2 (cylinder n T)) :
    ∀ᵐ t ∂timeMeasure T,
      rate r ξ (q₁ - q₂) t = rate r ξ q₁ t - rate r ξ q₂ t := by
  have h : ∀ᵐ t ∂timeMeasure T, ∀ j,
      projected ξ (q₁ j - q₂ j) t =
        projected ξ (q₁ j) t - projected ξ (q₂ j) t :=
    ae_all_iff.mpr fun j => projected_sub_ae hξ (hq₁ j) (hq₂ j)
  filter_upwards [h] with t ht
  simp only [rate, Pi.sub_apply, ht, mul_sub, Finset.sum_sub_distrib]

private lemma projected_continuous {m n : ℕ}
    {u : Space n → ℝ → Fin m → ℝ}
    (hs : ∀ t ∈ Icc (-1 : ℝ) 0,
      AEStronglyMeasurable (fun x => u x t) (cellMeasure n) ∧
      Integrable (fun x => vecNormSq (u x t)) (cellMeasure n))
    (hc : ∀ t ∈ Icc (-1 : ℝ) 0, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (-1 : ℝ) 0, |s - t| < δ →
        ∫ x, vecNormSq (u x s - u x t) ∂cellMeasure n < ε)
    {ψ : Space n → ℝ} (hψ : SpatialTest ψ) (a : Fin m) :
    ContinuousOn (projected ψ (fun p => u p.1 p.2 a)) (Icc (-1 : ℝ) 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let K := (cellMeasure n).real univ + 1
  have hK : 0 < K := by
    unfold K
    positivity
  obtain ⟨δ, hδ, hδ'⟩ := hc t ht (ε ^ 2 / K) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro s hs' hst
  rw [Real.dist_eq] at hst ⊢
  have hsmall := hδ' s hs' hst
  have hmem (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 0) (b : Fin m) :
      MemLp (fun x => u x r b) 2 (cellMeasure n) :=
    vec_entry_memLp (hs r hr).1 (hs r hr).2 b
  have hd (b : Fin m) :
      MemLp (fun x => u x s b - u x t b) 2 (cellMeasure n) :=
    (hmem s hs' b).sub (hmem t ht b)
  have hvi : Integrable (fun x => vecNormSq (u x s - u x t)) (cellMeasure n) := by
    unfold vecNormSq vecInner
    simp only [Pi.sub_apply]
    exact integrable_finsetSum Finset.univ fun b _ =>
      scalar_mul_integrable (hd b) (hd b)
  have hle :
      (∫ x, (u x s a - u x t a) ^ 2 ∂cellMeasure n) ≤
        ∫ x, vecNormSq (u x s - u x t) ∂cellMeasure n :=
    integral_mono (scalar_sq_integrable (hd a)) hvi
      (fun x => vec_entry_bound (u x s - u x t) a)
  have hbound := coefficient_sq_bound hψ (hd a)
  have hlt :
      coefficient ψ (fun x => u x s a - u x t a) ^ 2 < ε ^ 2 := by
    apply lt_of_le_of_lt hbound
    change K * _ < ε ^ 2
    rw [mul_comm, ← lt_div_iff₀ hK]
    exact lt_of_le_of_lt hle hsmall
  rw [coefficient_sub hψ (hmem s hs' a) (hmem t ht a)] at hlt
  change |coefficient ψ (fun x => u x s a) - coefficient ψ (fun x => u x t a)| < ε
  rw [← sq_lt_sq₀ (abs_nonneg _) hε.le, sq_abs]
  exact hlt

private def TimeTest (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧
    ∃ a b : ℝ, -1 < a ∧ a ≤ b ∧ b < 0 ∧ ∀ t, t ∉ Icc a b → η t = 0

open scoped Topology

private def timeRamp (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

private lemma timeRamp_smooth (a b : ℝ) :
    ContDiff ℝ ∞ (timeRamp a b) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => (t - a) / (b - a)) := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact Real.smoothTransition.contDiff.comp h

private lemma timeRamp_left {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    timeRamp a b t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (sub_nonneg.mpr hab.le)

private lemma timeRamp_right {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    timeRamp a b t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (sub_pos.mpr hab), one_mul]
  linarith

private lemma timeRamp_bound (a b t : ℝ) : ‖timeRamp a b t‖ ≤ 1 := by
  unfold timeRamp
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private lemma timeRamp_deriv_zero {a b t : ℝ} (hab : a < b)
    (ht : t ∉ Icc a b) : deriv (timeRamp a b) t = 0 := by
  rcases lt_or_ge t a with h | h
  · have he : timeRamp a b =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact timeRamp_left hab (le_of_lt hs)
    rw [he.deriv_eq]
    simp
  · have hbt : b < t := lt_of_not_ge fun h' => ht ⟨h, h'⟩
    have he : timeRamp a b =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hbt] with s hs
      exact timeRamp_right hab (le_of_lt hs)
    rw [he.deriv_eq]
    simp

private lemma timeRamp_deriv_bound {a b t C : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b)
    (hC : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition x‖ ≤ C) :
    ‖deriv (timeRamp a b) t‖ ≤ C / (b - a) := by
  have hgap := sub_pos.mpr hab
  let y := (t - a) / (b - a)
  have hy : y ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr ht.1) hgap.le, ?_⟩
    unfold y
    rw [div_le_iff₀ hgap, one_mul]
    linarith [ht.2]
  have hs : ContDiff ℝ ∞ Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hd : HasDerivAt (timeRamp a b)
      (deriv Real.smoothTransition y * (1 / (b - a))) t :=
    ((hs.differentiable (by simp) y).hasDerivAt).comp t
      (((hasDerivAt_id' t).sub_const a).div_const (b - a))
  have hn : ‖(1 : ℝ) / (b - a)‖ = 1 / (b - a) := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hd.deriv, norm_mul, hn, one_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hC y hy) hgap.le

private lemma time_cont_integrable {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc (-1 : ℝ) 0)) :
    Integrable v (timeMeasure 0) := by
  exact (hv.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma timeRamp_deriv_integral {a b : ℝ}
    (ha : -1 < a) (hab : a < b) (hb : b < 0) :
    (∫ t, deriv (timeRamp a b) t ∂timeMeasure 0) = 1 := by
  have hs := timeRamp_smooth a b
  have hd : Continuous (deriv (timeRamp a b)) :=
    hs.continuous_deriv (by simp)
  unfold timeMeasure
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 0 by norm_num)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hs.differentiable (by simp) x).hasDerivAt)
    (hd.intervalIntegrable (-1) 0)]
  rw [timeRamp_right hab hb.le, timeRamp_left hab ha.le, sub_zero]

private lemma timeRamp_weighted_integrable {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 0)) (a b : ℝ) :
    Integrable (fun t => g t * deriv (timeRamp a b) t) (timeMeasure 0) := by
  exact time_cont_integrable
    (hg.mul ((timeRamp_smooth a b).continuous_deriv (by simp)).continuousOn)

private lemma timeRamp_limit {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 0))
    {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 0)
    (a b : ℝ → ℝ)
    (ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hint : ∀ᶠ d in 𝓝[>] (0 : ℝ), -1 < a d ∧ a d < b d ∧ b d < 0) :
    Tendsto (fun d => ∫ t, g t * deriv (timeRamp (a d) (b d)) t ∂timeMeasure 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (g c)) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition :=
    Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hs.continuous_deriv (by simp)).continuousOn
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hCp : 0 < C + 1 := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ :=
    Metric.continuousWithinAt_iff.mp (hg c hc) (ε / (C + 1)) (by positivity)
  filter_upwards [hint, ha.eventually (Metric.ball_mem_nhds c hδ),
    hb.eventually (Metric.ball_mem_nhds c hδ)] with d hd had hbd
  obtain ⟨hal, hab, hbr⟩ := hd
  have hgap : 0 < b d - a d := sub_pos.mpr hab
  change dist (a d) c < δ at had
  change dist (b d) c < δ at hbd
  rw [Real.dist_eq, abs_lt] at had hbd
  let R := timeRamp (a d) (b d)
  let B := ε / (C + 1) * (C / (b d - a d))
  have hsub : Icc (a d) (b d) ⊆ Ioo (-1 : ℝ) 0 := by
    intro t ht
    exact ⟨hal.trans_le ht.1, ht.2.trans_lt hbr⟩
  have hdint : Integrable (deriv R) (timeMeasure 0) :=
    time_cont_integrable
      ((timeRamp_smooth (a d) (b d)).continuous_deriv (by simp)).continuousOn
  have he :
      (∫ t, (g t - g c) * deriv R t ∂timeMeasure 0) =
        (∫ t, g t * deriv R t ∂timeMeasure 0) - g c := by
    simp only [sub_mul]
    rw [integral_sub (timeRamp_weighted_integrable hg (a d) (b d))
      (hdint.const_mul (g c)), integral_const_mul]
    have hR : (∫ t, deriv R t ∂timeMeasure 0) = 1 :=
      timeRamp_deriv_integral hal hab hbr
    rw [hR, mul_one]
  have hBi : Integrable ((Icc (a d) (b d)).indicator (fun _ : ℝ => B))
      (timeMeasure 0) :=
    (integrable_const B).indicator measurableSet_Icc
  change dist (∫ t, g t * deriv R t ∂timeMeasure 0) (g c) < ε
  rw [dist_eq_norm, ← he]
  calc
    _ ≤ ∫ t, (Icc (a d) (b d)).indicator (fun _ : ℝ => B) t
        ∂timeMeasure 0 := by
      apply norm_integral_le_of_norm_le hBi
      filter_upwards with t
      by_cases ht : t ∈ Icc (a d) (b d)
      · rw [Set.indicator_of_mem ht, norm_mul]
        have htc : dist t c < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2, had.1, hbd.2]
        have hgt := hδg (Ioo_subset_Icc_self (hsub ht)) htc
        rw [dist_eq_norm] at hgt
        exact mul_le_mul hgt.le (timeRamp_deriv_bound hab ht hC)
          (norm_nonneg _) (by positivity)
      · rw [Set.indicator_of_notMem ht]
        have hz : deriv R t = 0 := timeRamp_deriv_zero hab ht
        rw [hz, mul_zero, norm_zero]
    _ = (b d - a d) * B := by
      rw [integral_indicator measurableSet_Icc, timeMeasure,
        Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub,
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal hgap.le]
    _ = ε / (C + 1) * C := by
      unfold B
      field_simp
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hCp]
      linarith

private lemma timeRamp_weak {g f : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 0))
    (hweak : ∀ η : ℝ → ℝ, TimeTest η →
      ∫ t, g t * deriv η t ∂timeMeasure 0 =
        -(∫ t, f t * η t ∂timeMeasure 0))
    {a b p q : ℝ} (ha : -1 < a) (hab : a < b)
    (hbp : b < p) (hpq : p < q) (hq : q < 0) :
    (∫ t, g t * deriv (timeRamp a b) t ∂timeMeasure 0) -
      (∫ t, g t * deriv (timeRamp p q) t ∂timeMeasure 0) =
      -(∫ t, f t * (timeRamp a b t - timeRamp p q t) ∂timeMeasure 0) := by
  let η : ℝ → ℝ := fun t => timeRamp a b t - timeRamp p q t
  have hη : TimeTest η := by
    refine ⟨(timeRamp_smooth a b).sub (timeRamp_smooth p q),
      a, q, ha, by linarith, hq, ?_⟩
    intro t ht
    unfold η
    rcases lt_or_ge t a with h | h
    · rw [timeRamp_left hab h.le, timeRamp_left hpq (by linarith), sub_self]
    · have hqt : q < t := lt_of_not_ge fun h' => ht ⟨h, h'⟩
      rw [timeRamp_right hab (by linarith), timeRamp_right hpq hqt.le, sub_self]
  have he (t : ℝ) : g t * deriv η t =
      g t * deriv (timeRamp a b) t - g t * deriv (timeRamp p q) t := by
    have hd : HasDerivAt η
        (deriv (timeRamp a b) t - deriv (timeRamp p q) t) t :=
      (((timeRamp_smooth a b).differentiable (by simp) t).hasDerivAt).sub
        (((timeRamp_smooth p q).differentiable (by simp) t).hasDerivAt)
    rw [hd.deriv, mul_sub]
  have hw := hweak η hη
  simp only [he] at hw
  rw [integral_sub (timeRamp_weighted_integrable hg a b)
    (timeRamp_weighted_integrable hg p q)] at hw
  exact hw

private lemma scalar_distribution_primitive {g f : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 0))
    (hf : Integrable f (timeMeasure 0))
    (hweak : ∀ η : ℝ → ℝ, TimeTest η →
      ∫ t, g t * deriv η t ∂timeMeasure 0 =
        -(∫ t, f t * η t ∂timeMeasure 0)) :
    ∀ T ∈ Icc (-1 : ℝ) 0, g T - g (-1) = ∫ t, f t ∂timeMeasure T := by
  intro T hT
  rcases hT.1.eq_or_lt with h | h
  · subst T
    simp [timeMeasure]
  let a : ℝ → ℝ := fun d => -1 + d
  let b : ℝ → ℝ := fun d => -1 + 2 * d
  let p : ℝ → ℝ := fun d => T - 2 * d
  let q : ℝ → ℝ := fun d => T - d
  have lim (r : ℝ → ℝ) (hr : Continuous r) :
      Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 (r 0)) :=
    hr.continuousWithinAt
  have ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    simpa [a] using lim a (by unfold a; fun_prop)
  have hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    simpa [b] using lim b (by unfold b; fun_prop)
  have hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 T) := by
    simpa [p] using lim p (by unfold p; fun_prop)
  have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 T) := by
    simpa [q] using lim q (by unfold q; fun_prop)
  have hi : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      -1 < a d ∧ a d < b d ∧ b d < p d ∧ p d < q d ∧ q d < 0 := by
    have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < (T + 1) / 4 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
    have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
    filter_upwards [hsmall, hpos] with d hd hd'
    unfold a b p q
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    linarith [hT.2]
  have hl := timeRamp_limit hg (c := -1) ⟨le_rfl, by norm_num⟩ a b ha hb
    (hi.mono fun d hd => ⟨hd.1, hd.2.1,
      hd.2.2.1.trans (hd.2.2.2.1.trans hd.2.2.2.2)⟩)
  have hr := timeRamp_limit hg hT p q hp hq
    (hi.mono fun d hd => ⟨hd.1.trans (hd.2.1.trans hd.2.2.1),
      hd.2.2.2.1, hd.2.2.2.2⟩)
  let H : ℝ → ℝ → ℝ := fun d t =>
    f t * (timeRamp (a d) (b d) t - timeRamp (p d) (q d) t)
  have hlim : Tendsto (fun d => ∫ t, H d t ∂timeMeasure 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t, (Iio T).indicator f t ∂timeMeasure 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖f t‖ * 2)
    · refine Eventually.of_forall fun d => ?_
      exact hf.aestronglyMeasurable.mul
        (((timeRamp_smooth (a d) (b d)).continuous.sub
          (timeRamp_smooth (p d) (q d)).continuous).aestronglyMeasurable)
    · refine Eventually.of_forall fun d => ?_
      filter_upwards with t
      unfold H
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans
        ((add_le_add (timeRamp_bound _ _ _) (timeRamp_bound _ _ _)).trans
          (by norm_num))
    · exact hf.norm.mul_const 2
    · have hne : ∀ᵐ t ∂timeMeasure 0, t ≠ T := by
        apply ae_restrict_of_ae
        simp [ae_iff]
      filter_upwards [time_mem_ae 0, hne] with t ht ht'
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne ht' with hlt | hgt
      · filter_upwards [hi, hb.eventually (Iio_mem_nhds ht.1),
          hp.eventually (Ioi_mem_nhds hlt)] with d hd hbt htp
        change b d < t at hbt
        change t < p d at htp
        unfold H
        rw [Set.indicator_of_mem (show t ∈ Iio T from hlt),
          timeRamp_right hd.2.1 hbt.le,
          timeRamp_left hd.2.2.2.1 htp.le, sub_zero, mul_one]
      · filter_upwards [hi, hb.eventually (Iio_mem_nhds ht.1),
          hq.eventually (Iio_mem_nhds hgt)] with d hd hbt hqt
        change b d < t at hbt
        change q d < t at hqt
        unfold H
        rw [Set.indicator_of_notMem (show t ∉ Iio T from not_lt.mpr hgt.le),
          timeRamp_right hd.2.1 hbt.le,
          timeRamp_right hd.2.2.2.1 hqt.le, sub_self, mul_zero]
  have he :
      (fun d => (∫ t, g t * deriv (timeRamp (a d) (b d)) t ∂timeMeasure 0) -
        (∫ t, g t * deriv (timeRamp (p d) (q d)) t ∂timeMeasure 0))
        =ᶠ[𝓝[>] (0 : ℝ)] (fun d => -(∫ t, H d t ∂timeMeasure 0)) := by
    filter_upwards [hi] with d hd
    exact timeRamp_weak hg hweak hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
  have hres := tendsto_nhds_unique ((hl.sub hr).congr' he) hlim.neg
  have hset : Iio T ∩ Ioo (-1 : ℝ) 0 = Ioo (-1 : ℝ) T := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun h' => ⟨h'.2.1, h'.1⟩,
      fun h' => ⟨h'.2, h'.1, h'.2.trans_le hT.2⟩⟩
  rw [integral_indicator measurableSet_Iio, timeMeasure,
    Measure.restrict_restrict measurableSet_Iio, hset] at hres
  unfold timeMeasure
  linarith only [hres]

private lemma primitive_square {g f : ℝ → ℝ} {T : ℝ}
    (hT : T ∈ Icc (-1 : ℝ) 0)
    (hf : Integrable f (timeMeasure 0))
    (hg : ∀ t ∈ Icc (-1 : ℝ) 0, g t = ∫ s, f s ∂timeMeasure t) :
    g T ^ 2 = 2 * ∫ t, g t * f t ∂timeMeasure T := by
  let μ := timeMeasure T
  have hfT : Integrable f μ := hf.mono_measure (timeMeasure_mono hT.2)
  let H : ℝ × ℝ → ℝ :=
    fun p => if p.1 < p.2 then f p.1 * f p.2 else 0
  have hH : Integrable H (μ.prod μ) := by
    have hi := (hfT.mul_prod hfT).indicator
      (measurableSet_lt measurable_fst measurable_snd)
    apply hi.congr
    filter_upwards with p
    simp [H, Set.indicator]
  have hlow : ∀ᵐ t ∂μ, (∫ s, H (s, t) ∂μ) = g t * f t := by
    filter_upwards [time_mem_ae T] with t ht
    have ht' : t ∈ Icc (-1 : ℝ) 0 := ⟨ht.1.le, ht.2.le.trans hT.2⟩
    have hset : Iio t ∩ Ioo (-1 : ℝ) T = Ioo (-1 : ℝ) t := by
      ext s
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
    have he : (fun s => H (s, t)) =
        (Iio t).indicator (fun s => f s * f t) := by
      funext s
      simp [H, Set.indicator]
    rw [he, integral_indicator measurableSet_Iio]
    unfold μ timeMeasure
    rw [Measure.restrict_restrict measurableSet_Iio, hset, integral_mul_const]
    rw [hg t ht']
    rfl
  have hboth : ∀ᵐ s ∂μ,
      (∫ t, H (s, t) ∂μ) + (∫ t, H (t, s) ∂μ) = f s * g T := by
    filter_upwards [hH.prod_right_ae, hH.prod_left_ae] with s hs hs'
    rw [← integral_add hs hs', hg T hT, ← integral_const_mul]
    apply integral_congr_ae
    have hne : ∀ᵐ t ∂μ, t ≠ s := by
      apply ae_restrict_of_ae
      simp [ae_iff]
    filter_upwards [hne] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · simp [H, h, not_lt.mpr h.le, mul_comm]
    · simp [H, h, not_lt.mpr h.le]
  have htriangle :
      (∫ s, ∫ t, H (s, t) ∂μ ∂μ) =
        ∫ t, ∫ s, H (s, t) ∂μ ∂μ := by
    rw [← integral_prod H hH, ← integral_prod_symm H hH]
  have htotal :
      (∫ s, ∫ t, H (s, t) ∂μ ∂μ) +
        (∫ s, ∫ t, H (t, s) ∂μ ∂μ) = g T ^ 2 := by
    rw [← integral_add hH.integral_prod_left hH.integral_prod_right,
      integral_congr_ae hboth, integral_mul_const, ← hg T hT, pow_two]
  have he := integral_congr_ae hlow
  change (∫ t, ∫ s, H (s, t) ∂μ ∂μ) = (∫ t, g t * f t ∂μ) at he
  change g T ^ 2 = 2 * ∫ t, g t * f t ∂μ
  linarith only [htotal, htriangle, he]

private lemma weighted_spacetime_integral {n : ℕ}
    {u : ScalarField n} {ψ : Space n → ℝ} {η : ℝ → ℝ}
    (hu : MemLp u 2 (cylinder n 0)) (hψ : SpatialTest ψ)
    (hη : Continuous η) :
    Integrable (fun p => u p * ψ p.1 * η p.2) (cylinder n 0) ∧
    (∫ p, u p * ψ p.1 * η p.2 ∂cylinder n 0) =
      ∫ t, projected ψ u t * η t ∂timeMeasure 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 0) hη.continuousOn
  have hc : 0 ≤ C :=
    (norm_nonneg (η 0)).trans (hC 0 ⟨by norm_num, le_rfl⟩)
  have hm : MemLp (fun p : Space n × ℝ => ψ p.1 * η p.2) 2 (cylinder n 0) := by
    apply MemLp.of_bound
      ((hψ.smooth.continuous.comp continuous_fst).mul
        (hη.comp continuous_snd)).aestronglyMeasurable C
    rw [cylinder_eq]
    have hcell : MeasurableSet (torusCell n) := by
      unfold torusCell
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    filter_upwards [ae_restrict_mem (hcell.prod measurableSet_Ioo)] with p hp
    change ‖ψ p.1 * η p.2‖ ≤ C
    rw [norm_mul]
    have h1 : ‖ψ p.1‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs] using hψ.bound p.1
    exact (mul_le_mul h1 (hC p.2 ⟨hp.2.1.le, hp.2.2.le⟩)
      (norm_nonneg _) zero_le_one).trans (by simp)
  have hi : Integrable (fun p => u p * ψ p.1 * η p.2) (cylinder n 0) := by
    simpa only [mul_assoc] using scalar_mul_integrable hu hm
  refine ⟨hi, ?_⟩
  unfold cylinder at hi ⊢
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with t
  rw [integral_mul_const]
  rfl

private lemma weak_projected_equation {m n : ℕ} {F : Mat m n → ℝ}
    {u : Space n → ℝ → Fin m → ℝ} {D : Space n → ℝ → Mat m n}
    (a : Fin m)
    (hu : MemLp (fun p : Space n × ℝ => u p.1 p.2 a) 2 (cylinder n 0))
    (hq : ∀ j : Fin n, MemLp
      (fun p : Space n × ℝ => fluxOf F (D p.1 p.2) a j) 2 (cylinder n 0))
    (hpde : ∀ φ : Space n × ℝ → Fin m → ℝ,
      ContDiff ℝ ∞ φ →
      (∀ t : ℝ, IsPeriodic2Pi n (fun x => φ (x, t))) →
      (∃ b c : ℝ, -1 < b ∧ b ≤ c ∧ c < 0 ∧
        ∀ x t, t ∉ Icc b c → φ (x, t) = 0) →
      ∫ p in torusCell n ×ˢ Ioo (-1 : ℝ) 0,
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
      ∫ p in torusCell n ×ˢ Ioo (-1 : ℝ) 0,
        frobInner (fluxOf F (D p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))
    {ψ ξ : Space n → ℝ} {r : Fin n → ℝ} (hw : Wave ψ ξ r)
    (η : ℝ → ℝ) (hη : TimeTest η) :
    (∫ t, projected ψ (fun p => u p.1 p.2 a) t * deriv η t ∂timeMeasure 0) =
      -(∫ t, rate r ξ (fun j p => fluxOf F (D p.1 p.2) a j) t * η t
        ∂timeMeasure 0) := by
  classical
  let φ : Space n × ℝ → Fin m → ℝ :=
    fun p b => if b = a then η p.2 * ψ p.1 else 0
  have hφ : ContDiff ℝ ∞ φ := by
    apply contDiff_pi.mpr
    intro b
    by_cases hb : b = a
    · simp only [φ, ite_eq_left hb]
      exact (hη.1.comp contDiff_snd).mul (hw.first.smooth.comp contDiff_fst)
    · simp only [φ, ite_eq_right hb]
      exact contDiff_const
  have hper : ∀ t : ℝ, IsPeriodic2Pi n (fun x => φ (x, t)) := by
    intro t x k
    funext b
    simp only [φ, hw.first.periodic x k]
  have hsupport : ∃ b c : ℝ, -1 < b ∧ b ≤ c ∧ c < 0 ∧
      ∀ x t, t ∉ Icc b c → φ (x, t) = 0 := by
    obtain ⟨b, c, hb, hbc, hc, hz⟩ := hη.2
    refine ⟨b, c, hb, hbc, hc, ?_⟩
    intro x t ht
    funext i
    simp [φ, hz t ht]
  have hder (x : Space n) (t : ℝ) :
      deriv (fun s => φ (x, s)) t =
        fun b => if b = a then deriv η t * ψ x else 0 := by
    apply HasDerivAt.deriv
    apply hasDerivAt_pi.mpr
    intro b
    by_cases hb : b = a
    · simpa only [φ, ite_eq_left hb] using
        ((hη.1.differentiable (by simp) t).hasDerivAt.mul_const (ψ x))
    · simp only [φ, ite_eq_right hb]
      exact hasDerivAt_const _ _
  have hgrad (x : Space n) (t : ℝ) (b : Fin m) (j : Fin n) :
      spatialGradAt (fun y => φ (y, t)) x b j =
        if b = a then η t * (-(r j) * ξ x) else 0 := by
    by_cases hb : b = a
    · simp only [spatialGradAt, φ, ite_eq_left hb]
      rw [← hw.derivative j x]
      have hd := (hw.first.smooth.differentiable (by simp) x).hasFDerivAt
      unfold partialX
      have he : fderiv ℝ (fun y => η t * ψ y) x =
          η t • fderiv ℝ ψ x := by
        exact (hd.const_smul (η t)).fderiv
      rw [he]
      rfl
    · simp [spatialGradAt, partialX, φ, hb]
  let U : ScalarField n := fun p => u p.1 p.2 a
  let Q : Fin n → ScalarField n := fun j p => fluxOf F (D p.1 p.2) a j
  have hL (p : Space n × ℝ) :
      vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
        U p * ψ p.1 * deriv η p.2 := by
    rw [hder]
    simp only [vecInner]
    rw [Finset.sum_eq_single a]
    · simp only [ite_true, U]
      ring
    · intro b _ hb
      simp [hb]
    · simp
  have hR (p : Space n × ℝ) :
      frobInner (fluxOf F (D p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) =
        -(∑ j : Fin n, r j * (Q j p * ξ p.1 * η p.2)) := by
    unfold frobInner
    rw [Finset.sum_eq_single a]
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hgrad, ite_eq_left rfl]
      unfold Q
      ring
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro j _
      rw [hgrad, ite_eq_right hb, mul_zero]
    · simp
  have he := hpde φ hφ hper hsupport
  rw [← cylinder_eq] at he
  simp only [hL, hR] at he
  have hη' : Continuous (deriv η) := hη.1.continuous_deriv (by simp)
  have hU := weighted_spacetime_integral hu hw.first hη'
  have hQ (j : Fin n) :=
    weighted_spacetime_integral (hq j) hw.second hη.1.continuous
  have hqi (j : Fin n) :
      Integrable (fun p => r j * (Q j p * ξ p.1 * η p.2)) (cylinder n 0) :=
    (hQ j).1.const_mul (r j)
  have hti (j : Fin n) :
      Integrable (fun t => r j * (projected ξ (Q j) t * η t)) (timeMeasure 0) := by
    have hi := (hQ j).1
    unfold cylinder at hi
    have hi' := hi.integral_prod_right
    have haux : Integrable (fun t => projected ξ (Q j) t * η t)
        (timeMeasure 0) := by
      apply hi'.congr
      filter_upwards with t
      rw [integral_mul_const]
      rfl
    exact haux.const_mul (r j)
  change (∫ t, projected ψ U t * deriv η t ∂timeMeasure 0) =
    -(∫ t, rate r ξ Q t * η t ∂timeMeasure 0)
  rw [← hU.2, he, integral_neg]
  congr 1
  rw [integral_finite_sum Finset.univ
    (fun j p => r j * (Q j p * ξ p.1 * η p.2)) (fun j _ => hqi j)]
  simp only [rate, Finset.sum_mul, mul_assoc]
  rw [integral_finite_sum Finset.univ
    (fun j t => r j * (projected ξ (Q j) t * η t)) (fun j _ => hti j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_const_mul]
  congr 1
  simpa only [Q, mul_assoc] using (hQ j).2

private structure FourierRow {n : ℕ} (u : ScalarField n)
    (d q : Fin n → ScalarField n) : Prop where
  slice : ∀ t ∈ Icc (-1 : ℝ) 0,
    MemLp (fun x => u (x, t)) 2 (cellMeasure n)
  bulk : MemLp u 2 (cylinder n 0)
  gradient : ∀ j, MemLp (d j) 2 (cylinder n 0)
  flux : ∀ j, MemLp (q j) 2 (cylinder n 0)
  spatial : ∀ (ψ ξ : Space n → ℝ) (r : Fin n → ℝ), Wave ψ ξ r →
    ∀ᵐ t ∂timeMeasure 0, ∀ j,
      projected ψ (d j) t = r j * projected ξ u t
  evolution : ∀ (ψ ξ : Space n → ℝ) (r : Fin n → ℝ), Wave ψ ξ r →
    ∀ T ∈ Icc (-1 : ℝ) 0,
      projected ψ u T - projected ψ u (-1) =
        ∫ t, rate r ξ q t ∂timeMeasure T

private lemma solution_rows {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam)
    {u₀ : Space n → Fin m → ℝ} {u : Space n → ℝ → Fin m → ℝ}
    (hu : IsEnergySolution m n F u₀ u) :
    ∃ D : Space n → ℝ → Mat m n,
      ((fun x => u x (-1)) =ᵐ[cellMeasure n] u₀) ∧
      ∀ a : Fin m, FourierRow
        (fun p => u p.1 p.2 a)
        (fun j p => D p.1 p.2 a j)
        (fun j p => fluxOf F (D p.1 p.2) a j) := by
  obtain ⟨D, _, _, hs, hc, hum, hui, hdm, hdi, hg, hinit, hpde⟩ := hu
  refine ⟨D, hinit, ?_⟩
  change AEStronglyMeasurable _ (volume.restrict (torusCell n ×ˢ Ioo (-1 : ℝ) 0)) at hum
  change Integrable _ (volume.restrict (torusCell n ×ˢ Ioo (-1 : ℝ) 0)) at hui
  change AEStronglyMeasurable _ (volume.restrict (torusCell n ×ˢ Ioo (-1 : ℝ) 0)) at hdm
  change Integrable _ (volume.restrict (torusCell n ×ˢ Ioo (-1 : ℝ) 0)) at hdi
  rw [← cylinder_eq] at hum hui hdm hdi
  intro a
  have hu' := vec_entry_memLp hum hui a
  have hd' (j : Fin n) := mat_entry_memLp hdm hdi a j
  have hq' (j : Fin n) := flux_entry_memLp hF hdm hdi a j
  refine ⟨fun t ht => vec_entry_memLp (hs t ht).1 (hs t ht).2 a,
    hu', hd', hq', ?_, ?_⟩
  · intro ψ ξ r hw
    change ∀ᵐ t ∂timeMeasure 0, _ at hg
    filter_upwards [hg] with t ht
    intro j
    have he := ht ψ hw.first.smooth hw.first.periodic a j
    change (∫ x, D x t a j * ψ x ∂cellMeasure n) =
      -(∫ x, u x t a * partialX ψ j x ∂cellMeasure n) at he
    unfold projected coefficient
    rw [he]
    simp only [hw.derivative]
    have he' : (fun x => u x t a * (-(r j) * ξ x)) =
        (fun x => -(r j) * (u x t a * ξ x)) := by
      funext x
      ring
    rw [he', integral_const_mul]
    ring
  · intro ψ ξ r hw
    apply scalar_distribution_primitive
      (projected_continuous hs hc hw.first a)
      (rate_integrable r hw.second hq')
    intro η hη
    exact weak_projected_equation a hu' hq' hpde hw η hη

private lemma FourierRow.sub {n : ℕ} {u v : ScalarField n}
    {d e q z : Fin n → ScalarField n}
    (hu : FourierRow u d q) (hv : FourierRow v e z) :
    FourierRow (u - v) (d - e) (q - z) := by
  refine ⟨fun t ht => (hu.slice t ht).sub (hv.slice t ht),
    hu.bulk.sub hv.bulk, fun j => (hu.gradient j).sub (hv.gradient j),
    fun j => (hu.flux j).sub (hv.flux j), ?_, ?_⟩
  · intro ψ ξ r hw
    have hd : ∀ᵐ t ∂timeMeasure 0, ∀ j,
        projected ψ (d j - e j) t =
          projected ψ (d j) t - projected ψ (e j) t :=
      ae_all_iff.mpr fun j =>
        projected_sub_ae hw.first (hu.gradient j) (hv.gradient j)
    filter_upwards [hu.spatial ψ ξ r hw, hv.spatial ψ ξ r hw,
      hd, projected_sub_ae hw.second hu.bulk hv.bulk] with t ht ht' hdt hvt
    intro j
    rw [Pi.sub_apply, hdt j, ht j, ht' j, hvt, mul_sub]
  · intro ψ ξ r hw T hT
    have hp (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
        projected ψ (u - v) t = projected ψ u t - projected ψ v t :=
      coefficient_sub hw.first (hu.slice t ht) (hv.slice t ht)
    have hq (j : Fin n) := (hu.flux j).mono_measure (cylinder_mono n hT.2)
    have hz (j : Fin n) := (hv.flux j).mono_measure (cylinder_mono n hT.2)
    have hr := rate_sub_ae r hw.second hq hz
    rw [hp T hT, hp (-1) ⟨le_rfl, by norm_num⟩,
      integral_congr_ae hr,
      integral_sub (rate_integrable r hw.second hq) (rate_integrable r hw.second hz)]
    linarith only [hu.evolution ψ ξ r hw T hT, hv.evolution ψ ξ r hw T hT]

private lemma FourierRow.projected_zero {n : ℕ} {u : ScalarField n}
    (hz : ∀ᵐ x ∂cellMeasure n, u (x, -1) = 0) (ψ : Space n → ℝ) :
    projected ψ u (-1) = 0 := by
  unfold projected coefficient
  have he : (fun x => u (x, -1) * ψ x) =ᵐ[cellMeasure n] (fun _ => (0 : ℝ)) := by
    filter_upwards [hz] with x hx
    simp [hx]
  rw [integral_congr_ae he, integral_zero]

private lemma wave_square {n : ℕ} {u : ScalarField n}
    {d q : Fin n → ScalarField n} (hu : FourierRow u d q)
    (hz : ∀ᵐ x ∂cellMeasure n, u (x, -1) = 0)
    {ψ ξ : Space n → ℝ} {r : Fin n → ℝ}
    (hw : Wave ψ ξ r) (hw' : Wave ξ ψ (-r))
    {T : ℝ} (hT : T ∈ Icc (-1 : ℝ) 0) :
    projected ψ u T ^ 2 =
      -2 * ∑ j : Fin n, ∫ t, projected ξ (q j) t * projected ξ (d j) t
        ∂timeMeasure T := by
  have hprim (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
      projected ψ u t = ∫ s, rate r ξ q s ∂timeMeasure t := by
    have h := hu.evolution ψ ξ r hw t ht
    rw [FourierRow.projected_zero hz ψ, sub_zero] at h
    exact h
  have hsq := primitive_square hT (rate_integrable r hw.second hu.flux) hprim
  have hd := ae_mono (timeMeasure_mono hT.2) (hu.spatial ξ ψ (-r) hw')
  have he : (fun t => projected ψ u t * rate r ξ q t) =ᵐ[timeMeasure T]
      (fun t => -(∑ j : Fin n, projected ξ (q j) t * projected ξ (d j) t)) := by
    filter_upwards [hd] with t ht
    unfold rate
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [ht j, Pi.neg_apply]
    ring
  have hi (j : Fin n) : Integrable
      (fun t => projected ξ (q j) t * projected ξ (d j) t) (timeMeasure T) :=
    scalar_mul_integrable
      (projected_memLp hw.second ((hu.flux j).mono_measure (cylinder_mono n hT.2)))
      (projected_memLp hw.second ((hu.gradient j).mono_measure (cylinder_mono n hT.2)))
  rw [hsq, integral_congr_ae he, integral_neg,
    integral_finite_sum Finset.univ
      (fun j t => projected ξ (q j) t * projected ξ (d j) t) (fun j _ => hi j)]
  ring

private lemma per_mode_energy {n : ℕ} {u : ScalarField n}
    {d q : Fin n → ScalarField n} (hu : FourierRow u d q)
    (hz : ∀ᵐ x ∂cellMeasure n, u (x, -1) = 0)
    {T : ℝ} (hT : T ∈ Icc (-1 : ℝ) 0) (k : Freq n) :
    modePairAt k u u T =
      -2 * ∑ j : Fin n, ∫ t, modePairAt k (q j) (d j) t ∂timeMeasure T := by
  have hc := wave_square hu hz (cosine_wave k) (sine_wave k) hT
  have hw : Wave (cosine k) (sine k) (- -frequency k) := by
    simpa only [neg_neg] using cosine_wave k
  have hs := wave_square hu hz (sine_wave k) hw hT
  have hi (ψ : Space n → ℝ) (hp : SpatialTest ψ) (j : Fin n) :
      Integrable (fun t => projected ψ (q j) t * projected ψ (d j) t)
        (timeMeasure T) :=
    scalar_mul_integrable
      (projected_memLp hp ((hu.flux j).mono_measure (cylinder_mono n hT.2)))
      (projected_memLp hp ((hu.gradient j).mono_measure (cylinder_mono n hT.2)))
  have he (j : Fin n) :
      (∫ t, modePairAt k (q j) (d j) t ∂timeMeasure T) =
        (∫ t, projected (cosine k) (q j) t * projected (cosine k) (d j) t
          ∂timeMeasure T) +
        (∫ t, projected (sine k) (q j) t * projected (sine k) (d j) t
          ∂timeMeasure T) :=
    integral_add (hi _ (cosine_test k) j) (hi _ (sine_test k) j)
  change projected (cosine k) u T * projected (cosine k) u T +
      projected (sine k) u T * projected (sine k) u T = _
  simp only [he, Finset.sum_add_distrib, ← pow_two]
  rw [hc, hs]
  ring

private lemma modePair_bound {n : ℕ} (k : Freq n) (f g : Space n → ℝ) :
    |modePair k f g| ≤ modePair k f f + modePair k g g := by
  unfold modePair
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (coefficient (cosine k) f - coefficient (cosine k) g),
      sq_nonneg (coefficient (sine k) f - coefficient (sine k) g),
      sq_nonneg (coefficient (cosine k) f + coefficient (cosine k) g),
      sq_nonneg (coefficient (sine k) f + coefficient (sine k) g),
      sq_nonneg (coefficient (cosine k) f),
      sq_nonneg (coefficient (sine k) f),
      sq_nonneg (coefficient (cosine k) g),
      sq_nonneg (coefficient (sine k) g)]

private lemma modePair_nonneg {n : ℕ} (k : Freq n) (f : Space n → ℝ) :
    0 ≤ modePair k f f :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private def CellParseval (n : ℕ) (V : ℝ) : Prop :=
  ∀ f g : Space n → ℝ, MemLp f 2 (cellMeasure n) → MemLp g 2 (cellMeasure n) →
    HasSum (fun k : Freq n => modePair k f g)
      (V * ∫ x, f x * g x ∂cellMeasure n)

section CellFourier

open AddCircle UnitAddTorus

private def cubeBase (n : ℕ) : Space n := fun _ => -1 / 2

private def unitCoords (n : ℕ) : UnitAddTorus (Fin n) → Space n :=
  Subtype.val ∘ measurableEquivPiIoc (cubeBase n)

private lemma unitCoords_measurable (n : ℕ) : Measurable (unitCoords n) :=
  measurable_subtypeVal.comp (measurableEquivPiIoc (cubeBase n)).measurable

private abbrev preservingSource {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} {μ : Measure α} {ν : Measure β}
    (_ : MeasurePreserving f μ ν) : Measure α := μ

private abbrev torusVolume (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  preservingSource (measurePreserving_equivPiIoc (cubeBase n))

private lemma unitCoords_map (n : ℕ) :
    Measure.map (unitCoords n) (torusVolume n) =
      volume.restrict {x : Space n |
        ∀ i, x i ∈ Ioc (cubeBase n i) (cubeBase n i + 1)} := by
  rw [unitCoords, ← Measure.map_map measurable_subtypeVal
    (measurableEquivPiIoc (cubeBase n)).measurable,
    (measurePreserving_equivPiIoc (cubeBase n)).map_eq]
  have hs : MeasurableSet {x : Space n |
      ∀ i, x i ∈ Ioc (cubeBase n i) (cubeBase n i + 1)} :=
    MeasurableSet.univ_pi' (fun i => measurableSet_Ioc
      (a := cubeBase n i) (b := cubeBase n i + 1))
  exact map_comap_subtypeVal hs (volume : Measure (Space n))

private lemma unitCoords_coe (n : ℕ) (z : UnitAddTorus (Fin n)) :
    (fun i => (unitCoords n z i : UnitAddCircle)) = z :=
  (measurableEquivPiIoc (cubeBase n)).symm_apply_apply z

private def cellDilation (n : ℕ) : Space n →ₗ[ℝ] Space n :=
  (2 * Real.pi) • LinearMap.id

private def cellPoint (n : ℕ) : UnitAddTorus (Fin n) → Space n :=
  cellDilation n ∘ unitCoords n

private lemma cellDilation_measurable (n : ℕ) :
    Measurable (cellDilation n) :=
  (cellDilation n).continuous_of_finiteDimensional.measurable

private lemma cellPoint_measurable (n : ℕ) : Measurable (cellPoint n) :=
  (cellDilation_measurable n).comp (unitCoords_measurable n)

private lemma cellDilation_preimage (n : ℕ) :
    {x : Space n | ∀ i, x i ∈ Ioc (cubeBase n i) (cubeBase n i + 1)} =
      (cellDilation n) ⁻¹' torusCell n := by
  ext x
  have he (i : Fin n) :
      x i ∈ Ioc (cubeBase n i) (cubeBase n i + 1) ↔
        cellDilation n x i ∈ Ioc (-Real.pi) Real.pi := by
    change (-1 / 2 : ℝ) < x i ∧ x i ≤ -1 / 2 + 1 ↔
      -Real.pi < 2 * Real.pi * x i ∧ 2 * Real.pi * x i ≤ Real.pi
    have hp : 0 < 2 * Real.pi := by positivity
    rw [← mul_lt_mul_iff_right₀ hp, ← mul_le_mul_iff_right₀ hp]
    ring_nf
  exact ⟨fun hx i _ => (he i).mp (hx i),
    fun hx i => (he i).mpr (hx i (mem_univ i))⟩

open Real MeasureTheory.Measure in
private lemma cellDilation_map (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      Measure.map (cellDilation n) volume =
        ENNReal.ofReal c • (volume : Measure (Space n)) := by
  have hdet : LinearMap.det (cellDilation n) ≠ 0 := by
    rw [cellDilation, LinearMap.det_smul, LinearMap.det_id]
    positivity
  have h := map_linearMap_volume_pi_eq_smul_volume_pi hdet
  refine ⟨_, ?_, h⟩
  positivity

private lemma cellPoint_map (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      Measure.map (cellPoint n) (torusVolume n) = ENNReal.ofReal c • cellMeasure n := by
  obtain ⟨c, hc, hd⟩ := cellDilation_map n
  refine ⟨c, hc, ?_⟩
  have hm := cellDilation_measurable n
  have ht : MeasurableSet (torusCell n) := by
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  rw [cellPoint, ← Measure.map_map hm (unitCoords_measurable n),
    unitCoords_map, cellDilation_preimage]
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs),
    ← Set.preimage_inter, ← Measure.map_apply hm (hs.inter ht), hd,
    smul_apply, smul_apply, cellMeasure, Measure.restrict_apply hs]

private lemma cellMap_integrable {n : ℕ} {c : ℝ}
    (hmap : Measure.map (cellPoint n) (torusVolume n) = ENNReal.ofReal c • cellMeasure n)
    {E : Type*} [NormedAddCommGroup E] {f : Space n → E}
    (hf : Integrable f (cellMeasure n)) :
    Integrable f (Measure.map (cellPoint n) (torusVolume n)) := by
  rw [hmap]
  apply hf.smul_measure
  simp

private lemma cellPoint_integral {n : ℕ} {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map (cellPoint n) (torusVolume n) = ENNReal.ofReal c • cellMeasure n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space n → E} (hf : Integrable f (cellMeasure n)) :
    (∫ z : UnitAddTorus (Fin n), f (cellPoint n z) ∂torusVolume n) =
      c • ∫ x, f x ∂cellMeasure n := by
  have hi := cellMap_integrable hmap hf
  have he := integral_map (cellPoint_measurable n).aemeasurable
    hi.aestronglyMeasurable
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hc.le] at he
  exact he.symm

private def cellLift {n : ℕ} (f : Space n → ℝ) (z : UnitAddTorus (Fin n)) : ℂ :=
  (f (cellPoint n z) : ℂ)

private lemma cellLift_memLp {n : ℕ} {c : ℝ}
    (hmap : Measure.map (cellPoint n) (torusVolume n) = ENNReal.ofReal c • cellMeasure n)
    {f : Space n → ℝ} (hf : MemLp f 2 (cellMeasure n)) :
    MemLp (cellLift f) 2 (torusVolume n) := by
  have hcomp (g : Space n → ℝ) (hg : Integrable g (cellMeasure n)) :
      Integrable (g ∘ cellPoint n) (torusVolume n) := by
    have hi := cellMap_integrable hmap hg
    exact (integrable_map_measure hi.aestronglyMeasurable
      (cellPoint_measurable n).aemeasurable).mp hi
  have hi := hcomp f (hf.integrable (by norm_num))
  have hm : AEStronglyMeasurable (cellLift f) (torusVolume n) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa [cellLift, Function.comp_def, Real.norm_eq_abs] using
    hcomp (fun x => f x ^ 2) (scalar_sq_integrable hf)

private lemma cellLift_norm_integral {n : ℕ} {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map (cellPoint n) (torusVolume n) = ENNReal.ofReal c • cellMeasure n)
    {f : Space n → ℝ} (hf : MemLp f 2 (cellMeasure n)) :
    (∫ z : UnitAddTorus (Fin n), ‖cellLift f z‖ ^ 2 ∂torusVolume n) =
      c * ∫ x, f x ^ 2 ∂cellMeasure n := by
  simpa [cellLift, Real.norm_eq_abs, smul_eq_mul] using
    cellPoint_integral hc hmap (scalar_sq_integrable hf)

private lemma mFourier_dilation {n : ℕ} (k : Freq n) (y : Space n) :
    mFourier (-k) (fun i => (y i : UnitAddCircle)) =
      Complex.exp ((↑(-phase k (cellDilation n y)) : ℂ) * Complex.I) := by
  rw [phase_apply, ← Finset.sum_neg_distrib, Complex.ofReal_sum,
    Finset.sum_mul, Complex.exp_sum, mFourier, ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i _
  rw [AddCircle.fourier_coe_apply, Pi.neg_apply]
  congr 1
  change _ = (↑(-((k i : ℝ) * (2 * Real.pi * y i))) : ℂ) * Complex.I
  push_cast
  ring

private lemma mFourier_cellPoint {n : ℕ} (k : Freq n)
    (z : UnitAddTorus (Fin n)) :
    mFourier (-k) z =
      (cosine k (cellPoint n z) : ℂ) -
        (sine k (cellPoint n z) : ℂ) * Complex.I := by
  have he := mFourier_dilation k (unitCoords n z)
  rw [unitCoords_coe] at he
  rw [he, Complex.exp_mul_I]
  simp only [cosine, sine, cellPoint, Function.comp_apply, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin,
    neg_mul, sub_eq_add_neg]

private lemma complexify_integrable {n : ℕ} {v : Space n → ℝ}
    (hv : Integrable v (cellMeasure n)) :
    Integrable (fun x => (v x : ℂ)) (cellMeasure n) := by
  apply hv.norm.mono'
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hv.aestronglyMeasurable)
  filter_upwards with x
  simp [Real.norm_eq_abs]

private lemma cellLift_fourier {n : ℕ} {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map (cellPoint n) (torusVolume n) = ENNReal.ofReal c • cellMeasure n)
    {f : Space n → ℝ} (hf : MemLp f 2 (cellMeasure n)) (k : Freq n) :
    mFourierCoeff (cellLift f) k =
      c • ((coefficient (cosine k) f : ℂ) -
        (coefficient (sine k) f : ℂ) * Complex.I) := by
  let A : Space n → ℂ := fun x => (↑(f x * cosine k x) : ℂ)
  let B : Space n → ℂ := fun x => (↑(f x * sine k x) : ℂ)
  have ha : Integrable A (cellMeasure n) :=
    complexify_integrable (coefficient_integrable (cosine_test k) hf)
  have hb : Integrable B (cellMeasure n) :=
    complexify_integrable (coefficient_integrable (sine_test k) hf)
  have hab : Integrable (fun x => A x - B x * Complex.I) (cellMeasure n) :=
    ha.sub (hb.mul_const Complex.I)
  have he (z : UnitAddTorus (Fin n)) :
      mFourier (-k) z • cellLift f z =
        A (cellPoint n z) - B (cellPoint n z) * Complex.I := by
    rw [mFourier_cellPoint, smul_eq_mul]
    unfold A B cellLift
    push_cast
    ring
  unfold mFourierCoeff
  simp only [he]
  refine (cellPoint_integral hc hmap hab).trans ?_
  rw [integral_sub ha (hb.mul_const Complex.I), integral_mul_const]
  unfold A B coefficient
  rw [integral_complex_ofReal, integral_complex_ofReal]

private lemma cellLift_fourier_sq {n : ℕ} {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map (cellPoint n) (torusVolume n) = ENNReal.ofReal c • cellMeasure n)
    {f : Space n → ℝ} (hf : MemLp f 2 (cellMeasure n)) (k : Freq n) :
    ‖mFourierCoeff (cellLift f) k‖ ^ 2 = c ^ 2 * modePair k f f := by
  rw [cellLift_fourier hc hmap hf, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [modePair, Complex.mul_re, Complex.mul_im]

private lemma cellLift_parseval {n : ℕ} {f : Space n → ℝ}
    (hf : MemLp (cellLift f) 2 (torusVolume n)) :
    HasSum (fun k : Freq n => ‖mFourierCoeff (cellLift f) k‖ ^ 2)
      (∫ z : UnitAddTorus (Fin n), ‖cellLift f z‖ ^ 2 ∂torusVolume n) := by
  let L : Lp ℂ 2 (torusVolume n) := hf.toLp (cellLift f)
  have hL : ⇑L =ᵐ[torusVolume n] cellLift f := hf.coeFn_toLp
  have he (k : Freq n) :
      mFourierCoeff L k = mFourierCoeff (cellLift f) k := by
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards [hL] with z hz
    rw [hz]
  have hn : (∫ z, ‖L z‖ ^ 2 ∂torusVolume n) =
      ∫ z : UnitAddTorus (Fin n), ‖cellLift f z‖ ^ 2 ∂torusVolume n := by
    apply integral_congr_ae
    filter_upwards [hL] with z hz
    rw [hz]
  rw [← hn]
  have hs := hasSum_sq_mFourierCoeff (d := Fin n) L
  simpa only [he, Complex.normSq_eq_norm_sq] using hs

private lemma cell_parseval_sq (n : ℕ) :
    ∃ V : ℝ, 0 < V ∧
      ∀ f : Space n → ℝ, MemLp f 2 (cellMeasure n) →
        HasSum (fun k : Freq n => modePair k f f)
          (V * ∫ x, f x ^ 2 ∂cellMeasure n) := by
  obtain ⟨c, hc, hmap⟩ := cellPoint_map n
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro f hf
  have hs := cellLift_parseval (cellLift_memLp hmap hf)
  simp only [cellLift_fourier_sq hc hmap hf,
    cellLift_norm_integral hc hmap hf] at hs
  have he (a : ℝ) : (c ^ 2)⁻¹ * (c ^ 2 * a) = a := by
    field_simp
  have he' (a : ℝ) : (c ^ 2)⁻¹ * (c * a) = c⁻¹ * a := by
    field_simp
  have heq : (fun k : Freq n => modePair k f f) =
      (fun k => (c ^ 2)⁻¹ * (c ^ 2 * modePair k f f)) :=
    funext fun k => (he (modePair k f f)).symm
  rw [heq, ← he' (∫ x, f x ^ 2 ∂cellMeasure n)]
  exact hs.mul_left (c ^ 2)⁻¹

end CellFourier

private lemma cell_parseval (n : ℕ) :
    ∃ V : ℝ, 0 < V ∧ CellParseval n V := by
  obtain ⟨V, hV, hp⟩ := cell_parseval_sq n
  refine ⟨V, hV, ?_⟩
  intro f g hf hg
  let d : Space n → ℝ := fun x => f x - g x
  have hd : MemLp d 2 (cellMeasure n) := hf.sub hg
  have hmode (k : Freq n) :
      (1 / 2 : ℝ) * (modePair k f f + modePair k g g - modePair k d d) =
        modePair k f g := by
    unfold modePair d
    rw [coefficient_sub (cosine_test k) hf hg,
      coefficient_sub (sine_test k) hf hg]
    ring
  have hi : Integrable (fun x => f x ^ 2 + g x ^ 2) (cellMeasure n) :=
    (scalar_sq_integrable hf).add (scalar_sq_integrable hg)
  have hI :
      (∫ x, d x ^ 2 ∂cellMeasure n) =
        (∫ x, f x ^ 2 ∂cellMeasure n) +
        (∫ x, g x ^ 2 ∂cellMeasure n) -
        2 * (∫ x, f x * g x ∂cellMeasure n) := by
    have he (x : Space n) : d x ^ 2 = f x ^ 2 + g x ^ 2 - 2 * (f x * g x) := by
      unfold d
      ring
    simp only [he]
    rw [integral_sub hi ((scalar_mul_integrable hf hg).const_mul 2),
      integral_add (scalar_sq_integrable hf) (scalar_sq_integrable hg),
      integral_const_mul]
  have hs := (((hp f hf).add (hp g hg)).sub (hp d hd)).mul_left (1 / 2 : ℝ)
  change HasSum (fun k : Freq n =>
    (1 / 2 : ℝ) * (modePair k f f + modePair k g g - modePair k d d)) _ at hs
  simp only [hmode, hI] at hs
  have hval :
      (1 / 2 : ℝ) * (V * (∫ x, f x ^ 2 ∂cellMeasure n) +
        V * (∫ x, g x ^ 2 ∂cellMeasure n) -
        V * ((∫ x, f x ^ 2 ∂cellMeasure n) +
          (∫ x, g x ^ 2 ∂cellMeasure n) -
          2 * (∫ x, f x * g x ∂cellMeasure n))) =
        V * (∫ x, f x * g x ∂cellMeasure n) := by
    ring
  rw [hval] at hs
  exact hs

private lemma modePairAt_integrable {n : ℕ} {T : ℝ} {f g : ScalarField n}
    (hf : MemLp f 2 (cylinder n T)) (hg : MemLp g 2 (cylinder n T))
    (k : Freq n) :
    Integrable (modePairAt k f g) (timeMeasure T) := by
  exact (scalar_mul_integrable
    (projected_memLp (cosine_test k) hf)
    (projected_memLp (cosine_test k) hg)).add
      (scalar_mul_integrable
        (projected_memLp (sine_test k) hf)
        (projected_memLp (sine_test k) hg))

private lemma parseval_time {n : ℕ} {V T : ℝ} (hp : CellParseval n V)
    {f g : ScalarField n} (hf : MemLp f 2 (cylinder n T))
    (hg : MemLp g 2 (cylinder n T)) :
    HasSum (fun k : Freq n => ∫ t, modePairAt k f g t ∂timeMeasure T)
      (V * ∫ p, f p * g p ∂cylinder n T) := by
  classical
  let F : Finset (Freq n) → ℝ → ℝ :=
    fun s t => ∑ k ∈ s, modePairAt k f g t
  let G : ℝ → ℝ :=
    fun t => V * ∫ x, f (x, t) * g (x, t) ∂cellMeasure n
  let B : ℝ → ℝ := fun t =>
    V * (∫ x, f (x, t) * f (x, t) ∂cellMeasure n) +
    V * (∫ x, g (x, t) * g (x, t) ∂cellMeasure n)
  have hff := scalar_mul_integrable hf hf
  have hgg := scalar_mul_integrable hg hg
  have hfg := scalar_mul_integrable hf hg
  unfold cylinder at hff hgg hfg
  have hB : Integrable B (timeMeasure T) :=
    (hff.integral_prod_right.const_mul V).add (hgg.integral_prod_right.const_mul V)
  have hFi (s : Finset (Freq n)) : Integrable (F s) (timeMeasure T) :=
    integrable_finsetSum s fun k _ => modePairAt_integrable hf hg k
  have hbound (s : Finset (Freq n)) : ∀ᵐ t ∂timeMeasure T, ‖F s t‖ ≤ B t := by
    filter_upwards [slice_memLp hf, slice_memLp hg] with t hft hgt
    let a : Space n → ℝ := fun x => f (x, t)
    let b : Space n → ℝ := fun x => g (x, t)
    have ha := hp a a hft hft
    have hb := hp b b hgt hgt
    have hsa : ∑ k ∈ s, modePair k a a ≤
        V * ∫ x, a x * a x ∂cellMeasure n := by
      rw [← ha.tsum_eq]
      exact ha.summable.sum_le_tsum s (fun k _ => modePair_nonneg k a)
    have hsb : ∑ k ∈ s, modePair k b b ≤
        V * ∫ x, b x * b x ∂cellMeasure n := by
      rw [← hb.tsum_eq]
      exact hb.summable.sum_le_tsum s (fun k _ => modePair_nonneg k b)
    rw [Real.norm_eq_abs]
    calc
      |F s t| ≤ ∑ k ∈ s, |modePair k a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ s, (modePair k a a + modePair k b b) :=
        Finset.sum_le_sum fun k _ => modePair_bound k a b
      _ ≤ B t := by
        rw [Finset.sum_add_distrib]
        exact add_le_add hsa hsb
  have hlim : ∀ᵐ t ∂timeMeasure T,
      Tendsto (fun s => F s t) atTop (nhds (G t)) := by
    filter_upwards [slice_memLp hf, slice_memLp hg] with t hft hgt
    exact hp _ _ hft hgt
  have hconv : Tendsto (fun s => ∫ t, F s t ∂timeMeasure T) atTop
      (nhds (∫ t, G t ∂timeMeasure T)) :=
    tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun s => (hFi s).aestronglyMeasurable)
      (Eventually.of_forall hbound) hB hlim
  have hFin (s : Finset (Freq n)) :
      (∫ t, F s t ∂timeMeasure T) =
        ∑ k ∈ s, ∫ t, modePairAt k f g t ∂timeMeasure T :=
    integral_finite_sum s (fun k => modePairAt k f g)
      (fun k _ => modePairAt_integrable hf hg k)
  have hG : (∫ t, G t ∂timeMeasure T) = V * ∫ p, f p * g p ∂cylinder n T := by
    unfold G cylinder
    rw [integral_const_mul, integral_prod_symm _ hfg]
  simp only [hFin, hG] at hconv
  exact hconv

private lemma scalar_row_energy {n : ℕ} {V : ℝ} (hV : 0 < V)
    (hp : CellParseval n V) {u : ScalarField n}
    {d q : Fin n → ScalarField n} (hu : FourierRow u d q)
    (hz : ∀ᵐ x ∂cellMeasure n, u (x, -1) = 0)
    {T : ℝ} (hT : T ∈ Icc (-1 : ℝ) 0) :
    (∫ x, u (x, T) * u (x, T) ∂cellMeasure n) =
      -2 * ∑ j : Fin n, ∫ p, q j p * d j p ∂cylinder n T := by
  have hleft := hp _ _ (hu.slice T hT) (hu.slice T hT)
  have hright (j : Fin n) := parseval_time hp
    ((hu.flux j).mono_measure (cylinder_mono n hT.2))
    ((hu.gradient j).mono_measure (cylinder_mono n hT.2))
  have hsum := finite_sum_hasSum Finset.univ
    (fun j k => ∫ t, modePairAt k (q j) (d j) t ∂timeMeasure T)
    (fun j => V * ∫ p, q j p * d j p ∂cylinder n T)
    (fun j _ => hright j)
  have hsum' := hsum.mul_left (-2)
  have he : (fun k : Freq n =>
      -2 * ∑ j : Fin n, ∫ t, modePairAt k (q j) (d j) t ∂timeMeasure T) =
      (fun k => modePair k (fun x => u (x, T)) (fun x => u (x, T))) := by
    funext k
    exact (per_mode_energy hu hz hT k).symm
  rw [he] at hsum'
  have h := hleft.unique hsum'
  rw [← Finset.mul_sum] at h
  apply mul_left_cancel₀ hV.ne'
  rw [h]
  ring

private lemma dissipation_nonneg {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam)
    (D₁ D₂ : Space n → ℝ → Mat m n)
    {T : ℝ}
    (hi : ∀ (a : Fin m) (j : Fin n), Integrable
      (fun p : Space n × ℝ =>
        (fluxOf F (D₁ p.1 p.2) a j - fluxOf F (D₂ p.1 p.2) a j) *
        (D₁ p.1 p.2 a j - D₂ p.1 p.2 a j)) (cylinder n T)) :
    0 ≤ ∑ a : Fin m, ∑ j : Fin n,
      ∫ p, (fluxOf F (D₁ p.1 p.2) a j - fluxOf F (D₂ p.1 p.2) a j) *
        (D₁ p.1 p.2 a j - D₂ p.1 p.2 a j) ∂cylinder n T := by
  let H : Fin m → Fin n → ScalarField n := fun a j p =>
    (fluxOf F (D₁ p.1 p.2) a j - fluxOf F (D₂ p.1 p.2) a j) *
      (D₁ p.1 p.2 a j - D₂ p.1 p.2 a j)
  have hH (a : Fin m) : Integrable (fun p => ∑ j : Fin n, H a j p)
      (cylinder n T) :=
    integrable_finsetSum Finset.univ fun j _ => hi a j
  have he (a : Fin m) : (∫ p, ∑ j : Fin n, H a j p ∂cylinder n T) =
      ∑ j : Fin n, ∫ p, H a j p ∂cylinder n T :=
    integral_finite_sum Finset.univ (H a) (fun j _ => hi a j)
  have htot : (∫ p, ∑ a : Fin m, ∑ j : Fin n, H a j p ∂cylinder n T) =
      ∑ a : Fin m, ∑ j : Fin n, ∫ p, H a j p ∂cylinder n T := by
    rw [integral_finite_sum Finset.univ
      (fun a p => ∑ j : Fin n, H a j p) (fun a _ => hH a)]
    exact Finset.sum_congr rfl fun a _ => he a
  change 0 ≤ ∑ a : Fin m, ∑ j : Fin n, ∫ p, H a j p ∂cylinder n T
  rw [← htot]
  apply integral_nonneg
  intro p
  have h := (flux_monotone_and_lipschitz hF (D₁ p.1 p.2) (D₂ p.1 p.2)).1
  exact (mul_nonneg hF.1.le (frobNormSq_nonneg_aux _)).trans h

end

/-- Energy inequality and uniqueness in the energy class
$C([-1, 0]; L^2(\mathbb{T}^n)) \cap L^2([-1, 0]; H^1(\mathbb{T}^n))$:
if `u₁` and `u₂` are energy solutions with the same initial trace `u₀`, then
`u₁(·, t) = u₂(·, t)` in $L^2(\mathbb{T}^n)$ at every $t \in [-1, 0]$. -/
theorem energy_solution_unique {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam)
    {u₀ : (Fin n → ℝ) → (Fin m → ℝ)}
    {u₁ u₂ : (Fin n → ℝ) → ℝ → (Fin m → ℝ)}
    (hu₁ : IsEnergySolution m n F u₀ u₁)
    (hu₂ : IsEnergySolution m n F u₀ u₂) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 0,
      ∫ x in torusCell n, vecNormSq (u₁ x t - u₂ x t) = 0 := by
  obtain ⟨D₁, hinit₁, hr₁⟩ := solution_rows hF hu₁
  obtain ⟨D₂, hinit₂, hr₂⟩ := solution_rows hF hu₂
  obtain ⟨V, hV, hp⟩ := cell_parseval n
  let w : Fin m → ScalarField n := fun a p => u₁ p.1 p.2 a - u₂ p.1 p.2 a
  let d : Fin m → Fin n → ScalarField n := fun a j p =>
    D₁ p.1 p.2 a j - D₂ p.1 p.2 a j
  let q : Fin m → Fin n → ScalarField n := fun a j p =>
    fluxOf F (D₁ p.1 p.2) a j - fluxOf F (D₂ p.1 p.2) a j
  have hr (a : Fin m) : FourierRow (w a) (d a) (q a) :=
    (hr₁ a).sub (hr₂ a)
  have hz (a : Fin m) : ∀ᵐ x ∂cellMeasure n, w a (x, -1) = 0 := by
    filter_upwards [hinit₁, hinit₂] with x hx₁ hx₂
    change u₁ x (-1) = u₀ x at hx₁
    change u₂ x (-1) = u₀ x at hx₂
    simp only [w, hx₁, hx₂, sub_self]
  intro T hT
  have he (a : Fin m) :
      (∫ x, w a (x, T) * w a (x, T) ∂cellMeasure n) =
        -2 * ∑ j : Fin n, ∫ p, q a j p * d a j p ∂cylinder n T :=
    scalar_row_energy hV hp (hr a) (hz a) hT
  have hi (a : Fin m) (j : Fin n) :
      Integrable (fun p => q a j p * d a j p) (cylinder n T) :=
    scalar_mul_integrable
      (((hr a).flux j).mono_measure (cylinder_mono n hT.2))
      (((hr a).gradient j).mono_measure (cylinder_mono n hT.2))
  have hpos : 0 ≤ ∑ a : Fin m, ∑ j : Fin n,
      ∫ p, q a j p * d a j p ∂cylinder n T :=
    dissipation_nonneg hF D₁ D₂ hi
  have henergy :
      (∫ x in torusCell n, vecNormSq (u₁ x T - u₂ x T)) =
        -2 * ∑ a : Fin m, ∑ j : Fin n,
          ∫ p, q a j p * d a j p ∂cylinder n T := by
    change (∫ x, ∑ a : Fin m, w a (x, T) * w a (x, T) ∂cellMeasure n) = _
    rw [integral_finite_sum Finset.univ
      (fun a x => w a (x, T) * w a (x, T))
      (fun a _ => scalar_mul_integrable ((hr a).slice T hT) ((hr a).slice T hT))]
    simp only [he, Finset.mul_sum]
  have hnonneg : 0 ≤ ∫ x in torusCell n, vecNormSq (u₁ x T - u₂ x T) :=
    integral_nonneg fun x => vecNormSq_nonneg_aux _
  linarith only [henergy, hpos, hnonneg]

/-- Public Parseval identity on `torusCell n` in terms of `cos(k·x)` and `sin(k·x)` modes. -/
theorem torusCell_parseval (n : ℕ) :
    ∃ V : ℝ, 0 < V ∧
      ∀ f g : (Fin n → ℝ) → ℝ,
        MemLp f 2 (volume.restrict (torusCell n)) →
        MemLp g 2 (volume.restrict (torusCell n)) →
        HasSum (fun k : Fin n → ℤ =>
          (∫ x in torusCell n, f x * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) *
          (∫ x in torusCell n, g x * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) +
          (∫ x in torusCell n, f x * Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) *
          (∫ x in torusCell n, g x * Real.sin (∑ i : Fin n, (k i : ℝ) * x i)))
          (V * ∫ x in torusCell n, f x * g x) := by
  obtain ⟨V, hV, hp⟩ := cell_parseval n
  refine ⟨V, hV, fun f g hf hg => ?_⟩
  have h := hp f g hf hg
  have heq : (fun k : Fin n → ℤ => modePair k f g) =
      (fun k : Fin n → ℤ =>
        (∫ x in torusCell n, f x * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) *
        (∫ x in torusCell n, g x * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) +
        (∫ x in torusCell n, f x * Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) *
        (∫ x in torusCell n, g x * Real.sin (∑ i : Fin n, (k i : ℝ) * x i))) := by
    funext k
    unfold modePair coefficient cosine sine cellMeasure
    simp only [phase_apply, mul_comm]
  rw [← heq]
  exact h

end GradientFlowBlowup5D
