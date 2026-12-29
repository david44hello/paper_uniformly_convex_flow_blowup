module

public import GradientFlowBlowup5D.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib

@[expose] public section

open scoped ContDiff
open MeasureTheory Filter Topology

namespace GradientFlowBlowup5D

noncomputable section

private abbrev E := Mat 43 5
private abbrev Z := E × ℝ

private def radius (z : Z) : ℝ :=
  Real.sqrt (frobNormSq z.1 + z.2 ^ 2)

private def direction (z : Z) : E :=
  (radius z)⁻¹ • z.1

private def smoothNear (g : E → ℝ) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y

private def homogeneous (g : E → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x : E, g (t • x) = t ^ 2 * g x

private def homogeneousZ (g : Z → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ z : Z, g (t • z) = t ^ 2 * g z

private lemma q_nonneg (x : E) : 0 ≤ frobNormSq x := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (x i j)

private lemma q_zero : frobNormSq (0 : E) = 0 := by
  simp [frobNormSq, frobInner]

private lemma coordinate_sq_le (x : E) (i : Fin 43) (j : Fin 5) :
    x i j ^ 2 ≤ frobNormSq x := by
  unfold frobNormSq frobInner
  rw [sq]
  exact le_trans
    (Finset.single_le_sum
      (f := fun k : Fin 5 => x i k * x i k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum
      (f := fun a : Fin 43 => ∑ k : Fin 5, x a k * x a k)
      (fun a _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i))

private lemma q_eq_zero (x : E) (h : frobNormSq x = 0) : x = 0 := by
  funext i j
  have hh := coordinate_sq_le x i j
  change x i j = 0
  nlinarith [sq_nonneg (x i j)]

private lemma q_pos (x : E) (hx : x ≠ 0) : 0 < frobNormSq x := by
  exact lt_of_le_of_ne (q_nonneg x) fun h => hx (q_eq_zero x h.symm)

private lemma q_smul (t : ℝ) (x : E) :
    frobNormSq (t • x) = t ^ 2 * frobNormSq x := by
  unfold frobNormSq frobInner
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma q_mix (a b : ℝ) (x y : E) :
    frobNormSq (a • x + b • y) =
      a ^ 2 * frobNormSq x + b ^ 2 * frobNormSq y +
        2 * a * b * frobInner x y := by
  unfold frobNormSq frobInner
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma q_line (x v : E) (t : ℝ) :
    frobNormSq (x + t • v) =
      frobNormSq x + t ^ 2 * frobNormSq v + 2 * t * frobInner x v := by
  simpa using q_mix 1 t x v

private lemma q_smooth : ContDiff ℝ ∞ (fun x : E => frobNormSq x) := by
  unfold frobNormSq frobInner
  fun_prop

private lemma radius_nonneg (z : Z) : 0 ≤ radius z :=
  Real.sqrt_nonneg _

private lemma radius_sq (z : Z) :
    radius z ^ 2 = frobNormSq z.1 + z.2 ^ 2 := by
  exact Real.sq_sqrt (add_nonneg (q_nonneg _) (sq_nonneg _))

private lemma radius_pos (z : Z) (hz : z ≠ 0) : 0 < radius z := by
  apply Real.sqrt_pos.2
  by_cases hx : z.1 = 0
  · have hs : z.2 ≠ 0 := by
      intro hs
      apply hz
      exact Prod.ext hx hs
    exact add_pos_of_nonneg_of_pos (q_nonneg _) (sq_pos_of_ne_zero hs)
  · exact add_pos_of_pos_of_nonneg (q_pos _ hx) (sq_nonneg _)

private lemma radius_pos_of_second (x : E) (s : ℝ) (hs : s ≠ 0) :
    0 < radius (x, s) := by
  apply radius_pos
  intro h
  exact hs (congrArg Prod.snd h)

private lemma radius_smul (t : ℝ) (ht : 0 < t) (z : Z) :
    radius (t • z) = t * radius z := by
  change Real.sqrt (frobNormSq (t • z.1) + (t * z.2) ^ 2) =
    t * Real.sqrt (frobNormSq z.1 + z.2 ^ 2)
  rw [q_smul, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht.le]

private lemma direction_smul (t : ℝ) (ht : 0 < t) (z : Z) :
    direction (t • z) = direction z := by
  unfold direction
  rw [radius_smul t ht]
  change (t * radius z)⁻¹ • (t • z.1) = _
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

private lemma radius_continuous : Continuous radius := by
  unfold radius
  exact ((q_smooth.continuous.comp continuous_fst).add
    (continuous_snd.pow 2)).sqrt

private lemma radius_smooth (z : Z) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ radius z := by
  have h : 0 < frobNormSq z.1 + z.2 ^ 2 := by
    rw [← radius_sq]
    exact sq_pos_of_pos (radius_pos z hz)
  have hq : ContDiff ℝ ∞ (fun w : Z => frobNormSq w.1 + w.2 ^ 2) :=
    (q_smooth.comp contDiff_fst).add (contDiff_snd.pow 2)
  exact hq.contDiffAt.sqrt h.ne'

private lemma direction_smooth (z : Z) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ direction z := by
  unfold direction
  exact ((radius_smooth z hz).inv (radius_pos z hz).ne').smul
    contDiffAt_fst

private lemma radius_one (z : Z) (h : frobNormSq z.1 + z.2 ^ 2 = 1) :
    radius z = 1 := by
  simp [radius, h]

private lemma norm_le_one_of_q_le_one (x : E) (h : frobNormSq x ≤ 1) :
    ‖x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs]
  have hh := coordinate_sq_le x i j
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private def sphereZ : Set Z :=
  {z | frobNormSq z.1 + z.2 ^ 2 = 1}

private def sphereE : Set E :=
  {x | frobNormSq x = 1}

private lemma sphereZ_ne_zero {z : Z} (hz : z ∈ sphereZ) : z ≠ 0 := by
  intro he
  subst z
  simp [sphereZ, q_zero] at hz

private lemma sphereE_compact : IsCompact sphereE := by
  apply (isCompact_closedBall (0 : E) 1).of_isClosed_subset
  · exact isClosed_eq q_smooth.continuous continuous_const
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_one_of_q_le_one x (le_of_eq hx)

private lemma sphereZ_compact : IsCompact sphereZ := by
  apply ((isCompact_closedBall (0 : E) 1).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
  · exact isClosed_eq
      ((q_smooth.continuous.comp continuous_fst).add (continuous_snd.pow 2))
      continuous_const
  · intro z hz
    change frobNormSq z.1 + z.2 ^ 2 = 1 at hz
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_one_of_q_le_one _ (by nlinarith [sq_nonneg z.2])
    · constructor <;> nlinarith [q_nonneg z.1]

private lemma normalized_mem (z : Z) (hz : z ≠ 0) :
    (radius z)⁻¹ • z ∈ sphereZ := by
  have hr := radius_pos z hz
  change frobNormSq ((radius z)⁻¹ • z.1) +
    ((radius z)⁻¹ * z.2) ^ 2 = 1
  rw [q_smul, mul_pow, ← mul_add, ← radius_sq]
  field_simp

private lemma normalized_vector_mem (v : E) (hv : v ≠ 0) :
    (Real.sqrt (frobNormSq v))⁻¹ • v ∈ sphereE := by
  have hq := q_pos v hv
  change frobNormSq _ = 1
  rw [q_smul, inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']

private lemma smoothNear_smul (g : E → ℝ) (hg : homogeneous g)
    {x : E} (hx : smoothNear g x) {t : ℝ} (ht : 0 < t) :
    smoothNear g (t • x) := by
  have ht' : t ≠ 0 := ht.ne'
  have hc : Continuous (fun y : E => t⁻¹ • y) := by fun_prop
  have he : t⁻¹ • (t • x) = x := inv_smul_smul₀ ht' x
  have htend : Tendsto (fun y : E => t⁻¹ • y) (𝓝 (t • x)) (𝓝 x) := by
    simpa only [ContinuousAt, he] using hc.continuousAt (x := t • x)
  have heq : g = fun y : E => t ^ 2 * g (t⁻¹ • y) := by
    funext y
    exact (congrArg g (smul_inv_smul₀ ht' y).symm).trans
      (hg t ht.le (t⁻¹ • y))
  unfold smoothNear at hx ⊢
  filter_upwards [htend.eventually hx] with y hy
  have hc' : ContDiffAt ℝ ∞ (fun w : E => t⁻¹ • w) y := by fun_prop
  have hh : ContDiffAt ℝ ∞ (fun w : E => t ^ 2 * g (t⁻¹ • w)) y :=
    contDiffAt_const.mul (hy.comp y hc')
  rwa [← heq] at hh

private lemma smoothNear_of_open (g : E → ℝ) (U : Set E)
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {x : E} (hx : x ∈ U) : smoothNear g x := by
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hg.contDiffAt (hU.mem_nhds hy)

private lemma smoothNear_open (g : E → ℝ) :
    IsOpen {x | smoothNear g x} := by
  exact isOpen_iff_mem_nhds.mpr fun x hx =>
    eventually_eventually_nhds.mpr hx

private lemma protected_compact (K : Set E) (hK : IsCompact K)
    (h0 : ∀ x ∈ K, 0 < frobNormSq x) (b : ℝ) :
    IsCompact (direction '' (K ×ˢ Set.Icc (0 : ℝ) b)) := by
  apply (hK.prod isCompact_Icc).image_of_continuousOn
  intro z hz
  have hn : z ≠ 0 := by
    intro he
    have hp := h0 z.1 hz.1
    rw [he] at hp
    simp [q_zero] at hp
  exact (direction_smooth z hn).continuousAt.continuousWithinAt

private lemma protected_good (g : E → ℝ) (hg : homogeneous g)
    (K : Set E) (h0 : ∀ x ∈ K, 0 < frobNormSq x)
    (hgood : ∀ x ∈ K, smoothNear g x) (b : ℝ) :
    direction '' (K ×ˢ Set.Icc (0 : ℝ) b) ⊆
      {x | smoothNear g x ∧ x ≠ 0} := by
  rintro _ ⟨z, hz, rfl⟩
  have hx : z.1 ≠ 0 := by
    intro he
    have hp := h0 z.1 hz.1
    rw [he, q_zero] at hp
    exact lt_irrefl _ hp
  have hn : z ≠ 0 := fun he => hx (congrArg Prod.fst he)
  have hr := inv_pos.mpr (radius_pos z hn)
  exact ⟨smoothNear_smul g hg (hgood _ hz.1) hr,
    smul_ne_zero hr.ne' hx⟩

private lemma cutoff_exists (D W : Set E) (hD : IsCompact D)
    (hW : IsOpen W) (hDW : D ⊆ W) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x ∈ D, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      ∀ x ∉ W, χ =ᶠ[𝓝 x] (fun _ => 0) := by
  classical
  have hlocal : ∀ x : D, ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (f =ᶠ[𝓝 (x : E)] (fun _ => 1)) ∧
      ∀ y ∉ W, f =ᶠ[𝓝 y] (fun _ => 0) := by
    intro x
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.mp (hW.mem_nhds (hDW x.property))
    let f : ContDiffBump (x : E) :=
      ⟨r / 4, r / 2, by linarith, by linarith⟩
    refine ⟨f, f.contDiff, ?_, ?_⟩
    · filter_upwards [Metric.ball_mem_nhds (x : E) f.rIn_pos] with y hy
      exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    · intro y hy
      have hdist : r ≤ dist y (x : E) := by
        exact le_of_not_gt fun hh => hy (hball hh)
      have hlt : f.rOut < dist y (x : E) := by
        change r / 2 < _
        linarith
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.dist continuous_const)).mem_nhds hlt] with z hz
      exact f.zero_of_le_dist (le_of_lt hz)
  choose f hf hone hzero using hlocal
  let V : D → Set E := fun x => interior {y | f x y = 1}
  have hcover : D ⊆ ⋃ x : D, V x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr
      (hone ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hD.elim_finite_subcover V
    (fun _ => isOpen_interior) hcover
  have hfinite : ∀ t : Finset D, ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ y ∈ ⋃ x ∈ t, V x, χ =ᶠ[𝓝 y] (fun _ => 1)) ∧
      ∀ y ∉ W, χ =ᶠ[𝓝 y] (fun _ => 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, contDiff_const, ?_, fun _ _ => EventuallyEq.rfl⟩
      simp
    | @insert x t _ ih =>
      obtain ⟨χ, hχ, hχone, hχzero⟩ := ih
      refine ⟨fun y => 1 - (1 - f x y) * (1 - χ y),
        contDiff_const.sub
          ((contDiff_const.sub (hf x)).mul (contDiff_const.sub hχ)), ?_, ?_⟩
      · intro y hy
        simp only [Finset.set_biUnion_insert] at hy
        rcases hy with hy | hy
        · have he : ∀ᶠ z in 𝓝 y, f x z = 1 :=
            mem_interior_iff_mem_nhds.mp hy
          filter_upwards [he] with z hz
          simp [hz]
        · filter_upwards [hχone y hy] with z hz
          simp [hz]
      · intro y hy
        filter_upwards [hzero x y hy, hχzero y hy] with z hfz hχz
        simp [hfz, hχz]
  obtain ⟨χ, hχ, hχone, hχzero⟩ := hfinite s
  exact ⟨χ, hχ, fun x hx => hχone x (hs hx), hχzero⟩

private lemma direction_slice_continuousAt (x : E) :
    ContinuousAt (fun y : E => direction (y, 1)) x := by
  have hp : ContinuousAt (fun y : E => (y, (1 : ℝ))) x := by
    fun_prop
  have hd : Tendsto direction (𝓝 (x, (1 : ℝ))) (𝓝 (direction (x, 1))) :=
    (direction_smooth (x, 1) (by simp)).continuousAt
  have ht := hd.comp hp.tendsto
  exact ht

private lemma radial_cutoff (g : E → ℝ) (hg : homogeneous g)
    (K : Set E) (hK : IsCompact K)
    (h0 : ∀ x ∈ K, 0 < frobNormSq x)
    (hgood : ∀ x ∈ K, smoothNear g x)
    (b : ℝ) (hb : 0 < b) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧
      (χ =ᶠ[𝓝 0] (fun _ => 0)) ∧
      (∀ x : E, smoothNear g x ∨ χ =ᶠ[𝓝 x] (fun _ => 0)) ∧
      ∀ x ∈ K, ∀ β : ℝ, b ≤ β →
        (fun y : E => χ (direction (y, 1))) =ᶠ[𝓝 (β • x)] (fun _ => 1) := by
  let D := direction '' (K ×ˢ Set.Icc (0 : ℝ) b⁻¹)
  let W := {x : E | smoothNear g x ∧ x ≠ 0}
  have hW : IsOpen W :=
    (smoothNear_open g).inter (isOpen_ne_fun continuous_id continuous_const)
  obtain ⟨χ, hχ, hone, hzero⟩ := cutoff_exists D W
    (protected_compact K hK h0 b⁻¹) hW
    (protected_good g hg K h0 hgood b⁻¹)
  refine ⟨χ, hχ, hzero 0 (by simp [W]), ?_, ?_⟩
  · intro x
    by_cases hx : smoothNear g x
    · exact Or.inl hx
    · exact Or.inr (hzero x (fun h => hx h.1))
  · intro x hx β hβ
    have hβp := lt_of_lt_of_le hb hβ
    have hmem : direction (β • x, 1) ∈ D := by
      refine ⟨(x, β⁻¹), ⟨hx, inv_nonneg.mpr hβp.le,
        by simpa only [one_div] using one_div_le_one_div_of_le hb hβ⟩, ?_⟩
      have he : β • (x, β⁻¹) = (β • x, (1 : ℝ)) := by
        apply Prod.ext
        · rfl
        · exact mul_inv_cancel₀ hβp.ne'
      rw [← he, direction_smul β hβp]
    exact (hone _ hmem).comp_tendsto (direction_slice_continuousAt (β • x))

private def averaged (μ : Measure E) (g : E → ℝ) (z : Z) : ℝ :=
  ∫ y, (g (z.1 + z.2 • y) + g (z.1 - z.2 • y)) / 2 ∂μ

private lemma bump_probability :
    ∃ (μ : Measure E) (ψ : E → ℝ) (S : Set E),
      IsProbabilityMeasure μ ∧
      (∀ f : E → ℝ, Continuous f → Integrable f μ) ∧
      ContDiff ℝ ∞ ψ ∧ IsCompact S ∧
      (∀ y ∉ S, ψ y = 0) ∧
      ∀ f : E → ℝ, (∫ y, f y ∂μ) = ∫ y, ψ y * f y := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let ψ : E → ℝ := b.normed volume
  have hψ : ContDiff ℝ ∞ ψ := b.contDiff_normed
  have hn : ∀ y, 0 ≤ ψ y := fun y => b.nonneg_normed y
  have hi : Integrable ψ (volume : Measure E) := b.integrable_normed
  have hmass : (∫ y, ψ y) = 1 := b.integral_normed
  have hcs : HasCompactSupport ψ := b.hasCompactSupport_normed
  obtain ⟨S, hS, hs⟩ := exists_compact_iff_hasCompactSupport.2 hcs
  let ρ : E → NNReal := fun y => ⟨ψ y, hn y⟩
  have hρ : Measurable ρ := by
    have he : ρ = fun y => (ψ y).toNNReal := by
      funext y
      ext
      change ψ y = ((ψ y).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (hn y)]
    rw [he]
    exact (continuous_real_toNNReal.comp hψ.continuous).measurable
  let μ : Measure E :=
    (volume : Measure E).withDensity (fun y => (ρ y : ENNReal))
  have hprob : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have ht : (∫⁻ y, ENNReal.ofReal (ψ y)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),
        hmass, ENNReal.ofReal_one]
    change (∫⁻ y, ENNReal.ofReal (ρ y : ℝ)) = 1 at ht
    simpa only [ENNReal.ofReal_coe_nnreal] using ht
  refine ⟨μ, ψ, S, hprob, ?_, hψ, hS, hs, ?_⟩
  · intro f hf
    unfold μ
    rw [integrable_withDensity_iff_integrable_coe_smul hρ]
    change Integrable (fun y => ψ y * f y) (volume : Measure E)
    apply (hψ.continuous.mul hf).integrable_of_hasCompactSupport
    refine exists_compact_iff_hasCompactSupport.mp ⟨S, hS, ?_⟩
    intro y hy
    change ψ y * f y = 0
    rw [hs y hy, zero_mul]
  · intro f
    exact integral_withDensity_eq_integral_smul (μ := volume) hρ f

private lemma smooth_supported_integral (a : E → ℝ) (ha : Continuous a)
    (k : Z × E → ℝ) (S : Set E) (hS : IsCompact S)
    (U : Set Z) (hU : IsOpen U)
    (hk : ∀ w ∈ U, ∀ y : E, ContDiffAt ℝ ∞ k (w, y))
    (hs : ∀ w ∈ U, ∀ y ∉ S, k (w, y) = 0) :
    ContDiffOn ℝ ∞ (fun w : Z => ∫ y, a y * k (w, y)) U := by
  let g : Z → E → ℝ := fun w y => k (w, -y)
  let T : Set E := (fun y : E => -y) '' S
  have hT : IsCompact T :=
    hS.image (show Continuous (fun y : E => -y) from continuous_id.neg)
  have hgs : ∀ w, ∀ y, w ∈ U → y ∉ T → g w y = 0 := by
    intro w y hw hy
    apply hs w hw (-y)
    intro hm
    exact hy ⟨-y, hm, neg_neg y⟩
  have hg : ContDiffOn ℝ ∞ (fun p : Z × E => g p.1 p.2)
      (U ×ˢ Set.univ) := by
    intro p hp
    have hr : ContDiffAt ℝ ∞ (fun q : Z × E => (q.1, -q.2)) p := by
      fun_prop
    have hh : ContDiffAt ℝ ∞ (fun q : Z × E => k (q.1, -q.2)) p :=
      (hk p.1 hp.1 (-p.2)).comp p hr
    exact hh.contDiffWithinAt
  have hv : ContDiffOn ℝ ∞ (fun _ : Z => (0 : E)) U := contDiffOn_const
  have ha' : LocallyIntegrable a (volume : Measure E) := ha.locallyIntegrable
  have hc := contDiffOn_convolution_right_with_param_comp
    (n := ⊤) (g := g) (ContinuousLinearMap.mul ℝ ℝ)
    hv hU hT hgs ha' hg
  change ContDiffOn ℝ ∞
    (fun w : Z => ∫ y : E, a y * k (w, -((0 : E) - y))) U at hc
  simpa only [zero_sub, neg_neg] using hc

private lemma integral_translate_dilate (f : E → ℝ) (x : E) (s : ℝ)
    (_hs : s ≠ 0) :
    (∫ y : E, f (x + s • y)) =
      |(s ^ Module.finrank ℝ E)⁻¹| * (∫ y : E, f y) := by
  simpa only [integral_add_left_eq_self, smul_eq_mul] using
    Measure.integral_comp_smul (volume : Measure E) (fun y => f (x + y)) s

private lemma smooth_average_zero (g ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (S : Set E) (hS : IsCompact S)
    (hs : ∀ y ∉ S, ψ y = 0)
    (z : Z) (hz : z.2 = 0) (hg : smoothNear g z.1) :
    ContDiffAt ℝ ∞
      (fun w : Z => ∫ y : E, ψ y * g (w.1 + w.2 • y)) z := by
  let A : Z × E → E := fun p => p.1.1 + p.1.2 • p.2
  have hA : ContDiff ℝ ∞ A := by
    unfold A
    fun_prop
  let W := A ⁻¹' {x | smoothNear g x}
  have hW : IsOpen W := (smoothNear_open g).preimage hA.continuous
  have hsub : ({z} : Set Z) ×ˢ S ⊆ W := by
    rintro ⟨w, y⟩ ⟨hw, _⟩
    change w = z at hw
    subst w
    change smoothNear g (z.1 + z.2 • y)
    simpa only [hz, zero_smul, add_zero] using hg
  obtain ⟨U, V, hU, _, hzU, hSV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hS hW hsub
  let k : Z × E → ℝ := fun p => ψ p.2 * g (A p)
  have hk : ∀ w ∈ U, ∀ y : E, ContDiffAt ℝ ∞ k (w, y) := by
    intro w hw y
    by_cases hy : y ∈ S
    · have hnear : smoothNear g (A (w, y)) :=
        hUV (show (w, y) ∈ U ×ˢ V from ⟨hw, hSV hy⟩)
      have hgy : ContDiffAt ℝ ∞ g (A (w, y)) :=
        Filter.Eventually.self_of_nhds hnear
      exact (hψ.contDiffAt.comp (w, y) contDiffAt_snd).mul
        (hgy.comp (w, y) hA.contDiffAt)
    · have ho : IsOpen {p : Z × E | p.2 ∉ S} :=
        hS.isClosed.isOpen_compl.preimage continuous_snd
      have he : k =ᶠ[𝓝 (w, y)] (fun _ => 0) := by
        filter_upwards [ho.mem_nhds
          (show (w, y) ∈ {p : Z × E | p.2 ∉ S} from hy)] with p hp
        change p.2 ∉ S at hp
        simp [k, hs p.2 hp]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hk0 : ∀ w ∈ U, ∀ y ∉ S, k (w, y) = 0 := by
    intro w _ y hy
    simp [k, hs y hy]
  have h := (smooth_supported_integral (fun _ => 1) continuous_const
    k S hS U hU hk hk0).contDiffAt
      (hU.mem_nhds (hzU (Set.mem_singleton z)))
  simpa only [one_mul, k, A] using h

private lemma smooth_average_nonzero (g ψ : E → ℝ)
    (hg : Continuous g) (hψ : ContDiff ℝ ∞ ψ)
    (S : Set E) (hS : IsCompact S) (hs : ∀ y ∉ S, ψ y = 0)
    (z : Z) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞
      (fun w : Z => ∫ y : E, ψ y * g (w.1 + w.2 • y)) z := by
  let U := Metric.ball z 1 ∩ {w : Z | w.2 ≠ 0}
  have hU : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_ne_fun continuous_snd continuous_const)
  have hzU : z ∈ U := ⟨Metric.mem_ball_self (by norm_num), hz⟩
  let A : Z × E → E := fun p => p.1.1 + p.1.2 • p.2
  have hA : Continuous A := by
    unfold A
    fun_prop
  let T := A '' (Metric.closedBall z 1 ×ˢ S)
  have hT : IsCompact T :=
    ((isCompact_closedBall z 1).prod hS).image hA
  let k : Z × E → ℝ :=
    fun p => ψ (p.1.2⁻¹ • (p.2 - p.1.1))
  have hk : ∀ w ∈ U, ∀ y : E, ContDiffAt ℝ ∞ k (w, y) := by
    intro w hw y
    have hn : w.2 ≠ 0 := hw.2
    have ht : ContDiffAt ℝ ∞ (fun p : Z × E => p.1.2) (w, y) := by
      fun_prop
    have hy : ContDiffAt ℝ ∞ (fun p : Z × E => p.2 - p.1.1) (w, y) := by
      fun_prop
    exact hψ.contDiffAt.comp (w, y) ((ht.inv hn).smul hy)
  have hk0 : ∀ w ∈ U, ∀ y ∉ T, k (w, y) = 0 := by
    intro w hw y hy
    have hn : w.2 ≠ 0 := hw.2
    apply hs
    intro hm
    apply hy
    refine ⟨(w, w.2⁻¹ • (y - w.1)),
      ⟨Metric.ball_subset_closedBall hw.1, hm⟩, ?_⟩
    change w.1 + w.2 • (w.2⁻¹ • (y - w.1)) = y
    rw [smul_inv_smul₀ hn]
    abel
  have hi : ContDiffAt ℝ ∞ (fun w : Z => ∫ y, g y * k (w, y)) z :=
    (smooth_supported_integral g hg k T hT U hU hk hk0).contDiffAt
      (hU.mem_nhds hzU)
  have hJ : ContDiffAt ℝ ∞
      (fun w : Z => |(w.2 ^ Module.finrank ℝ E)⁻¹|) z := by
    have hn : z.2 ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hz
    have hinv : ContDiffAt ℝ ∞
        (fun w : Z => (w.2 ^ Module.finrank ℝ E)⁻¹) z :=
      (contDiffAt_snd.pow _).inv hn
    simpa only [Real.sqrt_sq_eq_abs] using
      (hinv.pow 2).sqrt (sq_pos_of_ne_zero (inv_ne_zero hn)).ne'
  have he : (fun w : Z => ∫ y : E, ψ y * g (w.1 + w.2 • y)) =ᶠ[𝓝 z]
      (fun w : Z => |(w.2 ^ Module.finrank ℝ E)⁻¹| *
        (∫ y, g y * k (w, y))) := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    have hn : w.2 ≠ 0 := hw.2
    rw [← integral_translate_dilate (fun y => g y * k (w, y)) w.1 w.2 hn]
    apply integral_congr_ae
    filter_upwards with y
    change ψ y * g (w.1 + w.2 • y) =
      g (w.1 + w.2 • y) * ψ (w.2⁻¹ • ((w.1 + w.2 • y) - w.1))
    rw [add_sub_cancel_left, inv_smul_smul₀ hn, mul_comm]
  exact (hJ.mul hi).congr_of_eventuallyEq he

private lemma smoothing_kernel (g : E → ℝ) (hg : Continuous g) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧
      (∀ f : E → ℝ, Continuous f → Integrable f μ) ∧
      ∀ z : Z, z.2 ≠ 0 ∨ smoothNear g z.1 →
        ContDiffAt ℝ ∞ (averaged μ g) z := by
  obtain ⟨μ, ψ, S, hprob, hint, hψ, hS, hs, hμ⟩ := bump_probability
  let B : Z → ℝ := fun w => ∫ y : E, ψ y * g (w.1 + w.2 • y)
  let R : Z → Z := fun w => (w.1, -w.2)
  have hB : ∀ z : Z, z.2 ≠ 0 ∨ smoothNear g z.1 →
      ContDiffAt ℝ ∞ B z := by
    intro z hz
    by_cases hn : z.2 = 0
    · exact smooth_average_zero g ψ hψ S hS hs z hn
        (hz.resolve_left (not_not.mpr hn))
    · exact smooth_average_nonzero g ψ hg hψ S hS hs z hn
  have he : averaged μ g = fun w => (B w + B (R w)) / 2 := by
    funext w
    have hp := hint (fun y => g (w.1 + w.2 • y)) (by fun_prop)
    have hm := hint (fun y => g (w.1 - w.2 • y)) (by fun_prop)
    unfold averaged
    simp only [div_eq_mul_inv]
    rw [integral_mul_const, integral_add hp hm, hμ, hμ]
    simp only [B, R, neg_smul, sub_eq_add_neg]
  refine ⟨μ, hprob, hint, ?_⟩
  intro z hz
  have hr : ContDiffAt ℝ ∞ R z := by
    unfold R
    fun_prop
  have hz' : (R z).2 ≠ 0 ∨ smoothNear g (R z).1 := by
    rcases hz with hn | hnear
    · exact Or.inl (neg_ne_zero.mpr hn)
    · exact Or.inr hnear
  rw [he]
  exact ((hB z hz).add ((hB (R z) hz').comp z hr)).div_const 2

private lemma averaged_zero (μ : Measure E) [IsProbabilityMeasure μ]
    (g : E → ℝ) (x : E) :
    averaged μ g (x, 0) = g x := by
  have he : (fun y : E => (g (x + (0 : ℝ) • y) +
      g (x - (0 : ℝ) • y)) / 2) = fun _ => g x := by
    funext y
    simp
  unfold averaged
  change (∫ y : E, (g (x + (0 : ℝ) • y) +
    g (x - (0 : ℝ) • y)) / 2 ∂μ) = g x
  rw [he]
  simp

private lemma averaged_even (μ : Measure E) (g : E → ℝ) (x : E) (s : ℝ) :
    averaged μ g (x, -s) = averaged μ g (x, s) := by
  unfold averaged
  apply integral_congr_ae
  filter_upwards with y
  simp only [neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [add_comm]

private lemma averaged_homogeneous (μ : Measure E) (g : E → ℝ)
    (hg : homogeneous g) : homogeneousZ (averaged μ g) := by
  intro t ht z
  unfold averaged
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change (g (t • z.1 + (t * z.2) • y) +
    g (t • z.1 - (t * z.2) • y)) / 2 =
      t ^ 2 * ((g (z.1 + z.2 • y) + g (z.1 - z.2 • y)) / 2)
  rw [← smul_smul, ← smul_add, ← smul_sub, hg t ht.le, hg t ht.le]
  ring

private lemma averaged_convex (μ : Measure E)
    (hint : ∀ f : E → ℝ, Continuous f → Integrable f μ)
    (g : E → ℝ) (hgc : Continuous g)
    (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (averaged μ g) := by
  let f : Z → E → ℝ :=
    fun z y => (g (z.1 + z.2 • y) + g (z.1 - z.2 • y)) / 2
  have hi : ∀ z, Integrable (f z) μ := by
    intro z
    apply hint
    unfold f
    fun_prop
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change (∫ w, f (a • x + b • y) w ∂μ) ≤
    a * (∫ w, f x w ∂μ) + b * (∫ w, f y w ∂μ)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi x).const_mul a) ((hi y).const_mul b)]
  apply integral_mono (hi _) (((hi x).const_mul a).add ((hi y).const_mul b))
  intro w
  have hp := hg.2 (Set.mem_univ (x.1 + x.2 • w))
    (Set.mem_univ (y.1 + y.2 • w)) ha hb hab
  have hm := hg.2 (Set.mem_univ (x.1 - x.2 • w))
    (Set.mem_univ (y.1 - y.2 • w)) ha hb hab
  have ep : (a • x + b • y).1 + (a • x + b • y).2 • w =
      a • (x.1 + x.2 • w) + b • (y.1 + y.2 • w) := by
    change a • x.1 + b • y.1 + (a * x.2 + b * y.2) • w = _
    rw [add_smul, ← smul_smul, ← smul_smul, smul_add, smul_add]
    abel
  have em : (a • x + b • y).1 - (a • x + b • y).2 • w =
      a • (x.1 - x.2 • w) + b • (y.1 - y.2 • w) := by
    change a • x.1 + b • y.1 - (a * x.2 + b * y.2) • w = _
    rw [add_smul, ← smul_smul, ← smul_smul, smul_sub, smul_sub]
    abel
  simp only [smul_eq_mul] at hp hm
  change f (a • x + b • y) w ≤ a * f x w + b * f y w
  unfold f
  rw [ep, em]
  linarith

private lemma even_convex_mono (M : Z → ℝ)
    (hc : ConvexOn ℝ Set.univ M)
    (he : ∀ x s, M (x, -s) = M (x, s))
    (x : E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    M (x, s) ≤ M (x, t) := by
  by_cases ht : t = 0
  · have hs' : s = 0 := by linarith
    rw [hs', ht]
  have htp : 0 < t := lt_of_le_of_ne (hs.trans hst) (Ne.symm ht)
  let a := (t + s) / (2 * t)
  let b := (t - s) / (2 * t)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hab : a + b = 1 := by
    unfold a b
    field_simp
    ring
  have hmix : a • (x, t) + b • (x, -t) = (x, s) := by
    apply Prod.ext
    · change a • x + b • x = x
      rw [← add_smul, hab, one_smul]
    · change a * t + b * (-t) = s
      unfold a b
      field_simp
      ring
  have h := hc.2 (Set.mem_univ (x, t)) (Set.mem_univ (x, -t)) ha hb hab
  rw [hmix, he, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul] at h
  exact h

private lemma radius_convex_slice (s : ℝ) (hs : s ≠ 0) :
    ConvexOn ℝ Set.univ (fun x : E => radius (x, s)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let u := radius (x, s)
  let v := radius (y, s)
  have hu : 0 < u := radius_pos_of_second x s hs
  have hv : 0 < v := radius_pos_of_second y s hs
  have hu2 : u ^ 2 = frobNormSq x + s ^ 2 := radius_sq _
  have hv2 : v ^ 2 = frobNormSq y + s ^ 2 := radius_sq _
  have hcross : 2 * frobInner x y + 2 * s ^ 2 ≤ 2 * u * v := by
    have hq := q_nonneg (v • x + (-u) • y)
    rw [q_mix] at hq
    have hprod : 0 ≤ u * v *
        (2 * u * v - (2 * frobInner x y + 2 * s ^ 2)) := by
      have he :
          u * v * (2 * u * v - (2 * frobInner x y + 2 * s ^ 2)) =
          v ^ 2 * frobNormSq x + (-u) ^ 2 * frobNormSq y +
            2 * v * (-u) * frobInner x y + (v * s - u * s) ^ 2 := by
        linear_combination v ^ 2 * hu2 + u ^ 2 * hv2
      rw [he]
      exact add_nonneg hq (sq_nonneg _)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod (mul_pos hu hv))
  change radius (a • x + b • y, s) ≤ a * u + b * v
  have hright : 0 ≤ a * u + b * v := by positivity
  have hsq : radius (a • x + b • y, s) ^ 2 ≤ (a * u + b * v) ^ 2 := by
    rw [radius_sq]
    change frobNormSq (a • x + b • y) + s ^ 2 ≤ _
    rw [q_mix]
    have he :
        a ^ 2 * frobNormSq x + b ^ 2 * frobNormSq y +
          2 * a * b * frobInner x y + s ^ 2 =
        a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2 +
          a * b * (2 * frobInner x y + 2 * s ^ 2) := by
      rw [hu2, hv2]
      have hss : (a + b) ^ 2 * s ^ 2 = s ^ 2 := by rw [hab]; ring
      linear_combination -hss
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb)]
  nlinarith [radius_nonneg (a • x + b • y, s)]

private def base (M : Z → ℝ) (d : ℝ) (z : Z) : ℝ :=
  M (z.1, d * radius z) / 2

private lemma base_convex (M : Z → ℝ)
    (hc : ConvexOn ℝ Set.univ M)
    (he : ∀ x s, M (x, -s) = M (x, s))
    (d : ℝ) (hd : 0 < d) (s : ℝ) (hs : s ≠ 0) :
    ConvexOn ℝ Set.univ (fun x : E => base M d (x, s)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hr := (radius_convex_slice s hs).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hr
  have hm := even_convex_mono M hc he (a • x + b • y)
    (mul_nonneg hd.le (radius_nonneg (a • x + b • y, s)))
    (mul_le_mul_of_nonneg_left hr hd.le)
  have hh := hc.2 (Set.mem_univ (x, d * radius (x, s)))
    (Set.mem_univ (y, d * radius (y, s))) ha hb hab
  have hw : a • (x, d * radius (x, s)) + b • (y, d * radius (y, s)) =
      (a • x + b • y, d * (a * radius (x, s) + b * radius (y, s))) := by
    apply Prod.ext
    · rfl
    · change a * (d * radius (x, s)) + b * (d * radius (y, s)) = _
      ring
  rw [hw] at hh
  simp only [smul_eq_mul] at hh
  change M (a • x + b • y, d * radius (a • x + b • y, s)) / 2 ≤
    a * (M (x, d * radius (x, s)) / 2) +
      b * (M (y, d * radius (y, s)) / 2)
  linarith

private lemma base_homogeneous (M : Z → ℝ) (hM : homogeneousZ M)
    (d : ℝ) : homogeneousZ (base M d) := by
  intro t ht z
  have he : ((t • z).1, d * radius (t • z)) =
      t • (z.1, d * radius z) := by
    apply Prod.ext
    · rfl
    · change d * radius (t • z) = t * (d * radius z)
      rw [radius_smul t ht]
      ring
  unfold base
  rw [he, hM t ht]
  ring

private lemma base_smooth (M : Z → ℝ)
    (hM : ∀ z : Z, z.2 ≠ 0 → ContDiffAt ℝ ∞ M z)
    (d : ℝ) (hd : 0 < d) (z : Z) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (base M d) z := by
  have hn : d * radius z ≠ 0 := (mul_pos hd (radius_pos z hz)).ne'
  have hp : ContDiffAt ℝ ∞ (fun w : Z => (w.1, d * radius w)) z :=
    contDiffAt_fst.prodMk (contDiffAt_const.mul (radius_smooth z hz))
  exact ((hM (z.1, d * radius z) hn).comp z hp).div_const 2

private def correction (g : E → ℝ) (M : Z → ℝ) (χ : E → ℝ)
    (L : Z →L[ℝ] ℝ) (ε : ℝ) (p : ℝ × Z) : ℝ :=
  (ε * frobNormSq p.2.1 +
    χ (direction p.2) *
      (g p.2.1 - M (p.2.1, p.1 * radius p.2) +
        p.1 * p.2.2 * L (p.2.1, 0)) -
    p.1 * p.2.2 * L (p.2.1, 0)) / 2

private def total (M : Z → ℝ) (J : ℝ × Z → ℝ) (d : ℝ) (z : Z) : ℝ :=
  base M d z + J (d, z)

private def slice (T : Z → ℝ) (x : E) : ℝ :=
  T (x, 1)

private lemma correction_zero (g : E → ℝ) (M : Z → ℝ) (χ : E → ℝ)
    (L : Z →L[ℝ] ℝ) (ε : ℝ)
    (hM : ∀ x : E, M (x, 0) = g x) (z : Z) :
    correction g M χ L ε (0, z) = ε * frobNormSq z.1 / 2 := by
  simp [correction, hM]

private lemma correction_homogeneous (g : E → ℝ) (M : Z → ℝ) (χ : E → ℝ)
    (L : Z →L[ℝ] ℝ) (ε : ℝ)
    (hg : homogeneous g) (hM : homogeneousZ M) (d : ℝ) :
    homogeneousZ (fun z => correction g M χ L ε (d, z)) := by
  intro t ht z
  have he : ((t • z).1, d * radius (t • z)) =
      t • (z.1, d * radius z) := by
    apply Prod.ext
    · rfl
    · change d * radius (t • z) = t * (d * radius z)
      rw [radius_smul t ht]
      ring
  have hl : ((t • z).1, (0 : ℝ)) = t • (z.1, (0 : ℝ)) := by
    apply Prod.ext
    · rfl
    · simp
  unfold correction
  dsimp only
  rw [direction_smul t ht, he, hM t ht, hl, map_smul]
  change (ε * frobNormSq (t • z.1) +
    χ (direction z) * (g (t • z.1) -
      t ^ 2 * M (z.1, d * radius z) +
      d * (t * z.2) * (t * L (z.1, 0))) -
      d * (t * z.2) * (t * L (z.1, 0))) / 2 = _
  rw [q_smul, hg t ht.le]
  ring

private lemma total_homogeneous (M : Z → ℝ) (J : ℝ × Z → ℝ)
    (hM : homogeneousZ M)
    (hJ : ∀ d, homogeneousZ (fun z => J (d, z))) (d : ℝ) :
    homogeneousZ (total M J d) := by
  intro t ht z
  unfold total
  have hj : J (d, t • z) = t ^ 2 * J (d, z) := hJ d t ht z
  rw [base_homogeneous M hM d t ht, hj, mul_add]

private lemma correction_smooth (g : E → ℝ) (M : Z → ℝ) (χ : E → ℝ)
    (L : Z →L[ℝ] ℝ) (ε : ℝ)
    (hg : homogeneous g)
    (hM : ∀ z : Z, z.2 ≠ 0 ∨ smoothNear g z.1 →
      ContDiffAt ℝ ∞ M z)
    (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x : E, smoothNear g x ∨ χ =ᶠ[𝓝 x] (fun _ => 0))
    (p : ℝ × Z) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (correction g M χ L ε) p := by
  have hr : ContDiffAt ℝ ∞ (fun w : ℝ × Z => radius w.2) p :=
    (radius_smooth _ hp).comp p contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (fun w : ℝ × Z => direction w.2) p :=
    (direction_smooth _ hp).comp p contDiffAt_snd
  have hx : ContDiffAt ℝ ∞ (fun w : ℝ × Z => w.2.1) p := by fun_prop
  have hq : ContDiffAt ℝ ∞ (fun w : ℝ × Z => frobNormSq w.2.1) p :=
    q_smooth.contDiffAt.comp p hx
  have hl : ContDiffAt ℝ ∞
      (fun w : ℝ × Z => w.1 * w.2.2 * L (w.2.1, 0)) p := by
    fun_prop
  rcases hsupp (direction p.2) with hgood | hzero
  · have hgood' : smoothNear g p.2.1 := by
      have h := smoothNear_smul g hg hgood (radius_pos p.2 hp)
      unfold direction at h
      rwa [smul_inv_smul₀ (radius_pos p.2 hp).ne'] at h
    have hgs : ContDiffAt ℝ ∞ (fun w : ℝ × Z => g w.2.1) p :=
      (show ContDiffAt ℝ ∞ g p.2.1 from
        Filter.Eventually.self_of_nhds hgood').comp p hx
    have hms : ContDiffAt ℝ ∞
        (fun w : ℝ × Z => M (w.2.1, w.1 * radius w.2)) p :=
      (hM (p.2.1, p.1 * radius p.2) (Or.inr hgood')).comp p
        (hx.prodMk (contDiffAt_fst.mul hr))
    have hcs : ContDiffAt ℝ ∞ (fun w : ℝ × Z => χ (direction w.2)) p :=
      hχ.contDiffAt.comp p hd
    exact (((contDiffAt_const.mul hq).add
      (hcs.mul ((hgs.sub hms).add hl))).sub hl).div_const 2
  · have he : correction g M χ L ε =ᶠ[𝓝 p]
        (fun w : ℝ × Z => (ε * frobNormSq w.2.1 -
          w.1 * w.2.2 * L (w.2.1, 0)) / 2) := by
      filter_upwards [hzero.comp_tendsto hd.continuousAt] with w hw
      change χ (direction w.2) = 0 at hw
      simp [correction, hw]
    exact (((contDiffAt_const.mul hq).sub hl).div_const 2).congr_of_eventuallyEq he

private lemma total_smooth (M : Z → ℝ) (J : ℝ × Z → ℝ)
    (hM : ∀ z : Z, z.2 ≠ 0 → ContDiffAt ℝ ∞ M z)
    (hJ : ∀ p : ℝ × Z, p.2 ≠ 0 → ContDiffAt ℝ ∞ J p)
    (d : ℝ) (hd : 0 < d) (z : Z) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (total M J d) z := by
  exact (base_smooth M hM d hd z hz).add
    ((hJ (d, z) hz).comp z (contDiffAt_const.prodMk contDiffAt_id))

private lemma slice_smooth (T : Z → ℝ)
    (hT : ∀ z : Z, z ≠ 0 → ContDiffAt ℝ ∞ T z) :
    ContDiff ℝ ∞ (slice T) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hn : (x, (1 : ℝ)) ≠ (0 : Z) := by simp
  exact (hT _ hn).comp x (contDiffAt_id.prodMk contDiffAt_const)

private def secondLine {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A → ℝ) (x v : A) : ℝ :=
  deriv (deriv (fun t : ℝ => f (x + t • v))) 0

private def hessian {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A → ℝ) (x v : A) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x v v

private lemma line_hasDerivAt {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (x v : A) (t : ℝ) :
    HasDerivAt (fun u : ℝ => x + u • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

private lemma secondLine_eq_hessian {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (f : A → ℝ) (x v : A)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    secondLine f x v = hessian f x v := by
  have h0 : ContDiffAt ℝ ∞ f x := hf.self_of_nhds
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
    h0.fderiv_right (by simp)
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using (line_hasDerivAt x v 0).continuousAt
  have he : deriv (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ f (x + t • v) v) := by
    filter_upwards [ht.eventually hf] with t hft
    exact ((hft.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (line_hasDerivAt x v t)).deriv
  have hd : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v))
      (fderiv ℝ (fderiv ℝ f) x v) 0 := by
    have hline := line_hasDerivAt x v 0
    have hh : HasFDerivAt (fderiv ℝ f)
        (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
      simpa using (h1.differentiableAt (by simp)).hasFDerivAt
    exact hh.comp_hasDerivAt 0 hline
  unfold secondLine hessian
  rw [he.deriv_eq]
  simpa using (hd.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv

private lemma secondLine_eq_iterated (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (x v : E) :
    secondLine f x v = iteratedFDeriv ℝ 2 f x ![v, v] := by
  rw [secondLine_eq_hessian f x v (Eventually.of_forall fun _ => hf.contDiffAt)]
  simp [hessian, iteratedFDeriv_two_apply]

private lemma hessian_continuousAt {A P : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [TopologicalSpace P]
    (f : A → ℝ) (x v : P → A) (p : P)
    (hf : ContDiffAt ℝ ∞ f (x p))
    (hx : ContinuousAt x p) (hv : ContinuousAt v p) :
    ContinuousAt (fun q => hessian f (x q) (v q)) p := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) (x p) :=
    hf.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) (x p) :=
    h1.fderiv_right (by simp)
  exact ((h2.continuousAt.comp hx).clm_apply hv).clm_apply hv

private lemma secondLine_q (x v : E) (c : ℝ) :
    secondLine (fun y : E => c * frobNormSq y / 2) x v =
      c * frobNormSq v := by
  have he : deriv (fun t : ℝ => c * frobNormSq (x + t • v) / 2) =
      (fun t : ℝ => c * (t * frobNormSq v + frobInner x v)) := by
    funext t
    have h := (((((hasDerivAt_id' t).pow 2).mul_const
      (frobNormSq v)).const_add (frobNormSq x)).add
        (((hasDerivAt_id' t).const_mul 2).mul_const (frobInner x v)))
    have hh := ((h.const_mul c).div_const 2).deriv
    simp only [q_line]
    convert hh using 1
    ring
  unfold secondLine
  rw [he]
  have h0 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (frobNormSq v)).add_const
    (frobInner x v)).const_mul c).deriv
  simp [h0]

private lemma secondLine_convex (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : ConvexOn ℝ Set.univ f) (x v : E) :
    0 ≤ secondLine f x v := by
  let u : ℝ → ℝ := fun t => f (x + t • v)
  have hu : ContDiff ℝ ∞ u := hf.comp (by fun_prop)
  have hconv : ConvexOn ℝ Set.univ u := by
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ a b ha hb hab
    have he : x + (a • s + b • t) • v =
        a • (x + s • v) + b • (x + t • v) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
      simp only [smul_eq_mul]
      conv_lhs => lhs; rw [← one_smul ℝ x, ← hab, add_smul]
      abel
    unfold u
    rw [he]
    exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hm : Monotone (deriv u) :=
    monotoneOn_univ.mp
      (hconv.monotoneOn_deriv (fun t _ => hu.differentiable (by simp) t))
  exact hm.deriv_nonneg

private lemma smooth_real_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hc : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  exact hd.clm_apply hc

private lemma scaled_second_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) :
    deriv (deriv (fun t : ℝ => a * f (b * t))) 0 =
      a * b ^ 2 * deriv (deriv f) 0 := by
  have hdf : ContDiff ℝ ∞ (deriv f) := smooth_real_deriv f hf
  have he : deriv (fun t : ℝ => a * f (b * t)) =
      (fun t : ℝ => a * (deriv f (b * t) * b)) := by
    funext t
    have h := ((hf.differentiable (by simp)) (b * t)).hasDerivAt
    simpa [Function.comp_def] using
      ((h.comp t ((hasDerivAt_id' t).const_mul b)).const_mul a).deriv
  rw [he]
  have h := ((hdf.differentiable (by simp)) (b * 0)).hasDerivAt
  have hh₀ := (h.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul b)).mul_const b
  have hh := (hh₀.const_mul a).deriv
  simp only [Function.comp_def, mul_zero, mul_one] at hh
  rw [hh]
  ring

private lemma secondLine_add (f g : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x v : E) :
    secondLine (fun y => f y + g y) x v =
      secondLine f x v + secondLine g x v := by
  let u : ℝ → ℝ := fun t => f (x + t • v)
  let w : ℝ → ℝ := fun t => g (x + t • v)
  have hu : ContDiff ℝ ∞ u := hf.comp (by fun_prop)
  have hw : ContDiff ℝ ∞ w := hg.comp (by fun_prop)
  have hdu : ContDiff ℝ ∞ (deriv u) := smooth_real_deriv u hu
  have hdw : ContDiff ℝ ∞ (deriv w) := smooth_real_deriv w hw
  have he : deriv (fun t => u t + w t) = fun t => deriv u t + deriv w t := by
    funext t
    exact deriv_add ((hu.differentiable (by simp)) t)
      ((hw.differentiable (by simp)) t)
  change deriv (deriv (fun t => u t + w t)) 0 =
    deriv (deriv u) 0 + deriv (deriv w) 0
  rw [he]
  exact deriv_add ((hdu.differentiable (by simp)) 0)
    ((hdw.differentiable (by simp)) 0)

private lemma secondLine_slice (T : Z → ℝ) (x v : E) (s : ℝ) :
    secondLine (fun y : E => T (y, s)) x v =
      secondLine T (x, s) (v, 0) := by
  unfold secondLine
  have he : (fun t : ℝ => T ((x, s) + t • (v, (0 : ℝ)))) =
      (fun t : ℝ => T (x + t • v, s)) := by
    funext t
    congr 1
    apply Prod.ext
    · rfl
    · simp
  rw [he]

private lemma secondLine_parameter (J : ℝ × Z → ℝ)
    (d : ℝ) (z : Z) (v : E) :
    secondLine (fun y : E => J (d, (y, z.2))) z.1 v =
      secondLine J (d, z) (0, (v, 0)) := by
  unfold secondLine
  have he : (fun t : ℝ => J ((d, z) + t • ((0 : ℝ), (v, (0 : ℝ))))) =
      (fun t : ℝ => J (d, (z.1 + t • v, z.2))) := by
    funext t
    congr 1
    apply Prod.ext
    · simp
    · apply Prod.ext
      · rfl
      · simp
  rw [he]

private lemma uniform_parameter_lower (J : ℝ × Z → ℝ) (ε : ℝ)
    (hε : 0 < ε)
    (hJ : ∀ p : ℝ × Z, p.2 ≠ 0 → ContDiffAt ℝ ∞ J p)
    (hzero : ∀ z : Z, J (0, z) = ε * frobNormSq z.1 / 2) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ sphereZ, ∀ v ∈ sphereE,
      ε / 2 ≤ secondLine J (d, z) (0, (v, 0)) := by
  let S := sphereZ ×ˢ sphereE
  let k : ℝ × (Z × E) → ℝ := fun p =>
    hessian J (p.1, p.2.1) (0, (p.2.2, 0))
  let W := {p : ℝ × (Z × E) | ε / 2 < k p}
  have hS : IsCompact S := sphereZ_compact.prod sphereE_compact
  have hsub : ({0} : Set ℝ) ×ˢ S ⊆ interior W := by
    rintro ⟨d, z, v⟩ ⟨hd, hz, hv⟩
    change d = 0 at hd
    subst d
    have hn := sphereZ_ne_zero hz
    have hc : ContinuousAt k (0, z, v) := by
      exact hessian_continuousAt J
        (fun p : ℝ × (Z × E) => (p.1, p.2.1))
        (fun p : ℝ × (Z × E) => (0, (p.2.2, 0))) _
        (hJ _ hn) (by fun_prop) (by fun_prop)
    have hnear : ∀ᶠ p in 𝓝 ((0 : ℝ), z), ContDiffAt ℝ ∞ J p := by
      have hs : IsOpen {p : ℝ × Z | p.2 ≠ 0} :=
        isOpen_ne_fun continuous_snd continuous_const
      filter_upwards [hs.mem_nhds hn] with p hp
      exact hJ p hp
    have hk : k (0, z, v) = ε := by
      change hessian J (0, z) (0, (v, 0)) = ε
      rw [← secondLine_eq_hessian J _ _ hnear, ← secondLine_parameter]
      have he : (fun y : E => J (0, (y, z.2))) =
          (fun y : E => ε * frobNormSq y / 2) := by
        funext y
        exact hzero (y, z.2)
      rw [he, secondLine_q]
      change frobNormSq v = 1 at hv
      rw [hv, mul_one]
    apply mem_interior_iff_mem_nhds.mpr
    exact hc.preimage_mem_nhds (Ioi_mem_nhds (by rw [hk]; linarith))
  obtain ⟨u, w, hu, _, h0, hSw, huw⟩ :=
    generalized_tube_lemma isCompact_singleton hS isOpen_interior hsub
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp
    (hu.mem_nhds (h0 (Set.mem_singleton (0 : ℝ))))
  let d := r / 2
  have hd : 0 < d := by unfold d; linarith
  have hdu : d ∈ u := by
    apply hru
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
    unfold d
    linarith
  refine ⟨d, hd, ?_⟩
  intro z hz v hv
  have hn := sphereZ_ne_zero hz
  have hnear : ∀ᶠ p in 𝓝 (d, z), ContDiffAt ℝ ∞ J p := by
    have hs : IsOpen {p : ℝ × Z | p.2 ≠ 0} :=
      isOpen_ne_fun continuous_snd continuous_const
    filter_upwards [hs.mem_nhds hn] with p hp
    exact hJ p hp
  rw [secondLine_eq_hessian J _ _ hnear]
  exact le_of_lt (show ε / 2 < k (d, z, v) from
    interior_subset (huw ⟨hdu, hSw ⟨hz, hv⟩⟩))

private lemma uniform_upper (T : Z → ℝ)
    (hT : ∀ z : Z, z ≠ 0 → ContDiffAt ℝ ∞ T z) :
    ∃ C : ℝ, ∀ z ∈ sphereZ, ∀ v ∈ sphereE,
      secondLine T z (v, 0) ≤ C := by
  let k : Z × E → ℝ := fun p => hessian T p.1 (p.2, 0)
  have hc : ContinuousOn k (sphereZ ×ˢ sphereE) := by
    intro p hp
    exact (hessian_continuousAt T (fun p : Z × E => p.1)
      (fun p : Z × E => (p.2, 0)) p
      (hT _ (sphereZ_ne_zero hp.1)) (by fun_prop) (by fun_prop)).continuousWithinAt
  obtain ⟨C, hC⟩ := (sphereZ_compact.prod sphereE_compact).bddAbove_image hc
  refine ⟨C, ?_⟩
  intro z hz v hv
  have hnear : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ T y := by
    filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
      (sphereZ_ne_zero hz)] with y hy
    exact hT y hy
  rw [secondLine_eq_hessian T _ _ hnear]
  exact hC (Set.mem_image_of_mem k (show (z, v) ∈ sphereZ ×ˢ sphereE from
    ⟨hz, hv⟩))

private lemma normalized_secondLine (T : Z → ℝ)
    (hT : homogeneousZ T) (hs : ContDiff ℝ ∞ (slice T))
    (x v : E) (hv : v ≠ 0) :
    secondLine (slice T) x v =
      frobNormSq v *
        secondLine T ((radius (x, 1))⁻¹ • (x, 1))
          ((Real.sqrt (frobNormSq v))⁻¹ • v, 0) := by
  let r := radius (x, 1)
  let b := Real.sqrt (frobNormSq v)
  have hr : 0 < r := radius_pos_of_second x 1 one_ne_zero
  have hb : 0 < b := Real.sqrt_pos.mpr (q_pos v hv)
  let f : ℝ → ℝ := fun t => slice T (x + t • v)
  have hf : ContDiff ℝ ∞ f := hs.comp (by fun_prop)
  have he :
      (fun t : ℝ =>
        T (r⁻¹ • (x, (1 : ℝ)) + t • (b⁻¹ • v, (0 : ℝ)))) =
      (fun t : ℝ => (r⁻¹) ^ 2 * f ((r / b) * t)) := by
    funext t
    have hw : r⁻¹ • (x, (1 : ℝ)) + t • (b⁻¹ • v, (0 : ℝ)) =
        r⁻¹ • (x + ((r / b) * t) • v, (1 : ℝ)) := by
      apply Prod.ext
      · change r⁻¹ • x + t • (b⁻¹ • v) =
          r⁻¹ • (x + ((r / b) * t) • v)
        rw [smul_add, smul_smul, smul_smul]
        congr 2
        field_simp
      · simp
    rw [hw, hT _ (inv_pos.mpr hr)]
    rfl
  change deriv (deriv f) 0 = frobNormSq v *
    deriv (deriv (fun t : ℝ =>
      T (r⁻¹ • (x, (1 : ℝ)) + t • (b⁻¹ • v, (0 : ℝ))))) 0
  rw [he, scaled_second_deriv f hf]
  have hb2 : b ^ 2 = frobNormSq v := Real.sq_sqrt (q_nonneg v)
  rw [← hb2]
  field_simp

private lemma density_of_spherical_bounds (T : Z → ℝ)
    (hT : homogeneousZ T)
    (hs : ∀ z : Z, z ≠ 0 → ContDiffAt ℝ ∞ T z)
    (c : ℝ) (hc : 0 < c)
    (hlower : ∀ z ∈ sphereZ, z.2 ≠ 0 → ∀ v ∈ sphereE,
      c ≤ secondLine T z (v, 0)) :
    ∃ C : ℝ, IsUniformlyConvexDensity 43 5 (slice T) c C := by
  obtain ⟨C, hC⟩ := uniform_upper T hs
  have hf := slice_smooth T hs
  refine ⟨max c C, hc, le_max_left _ _, hf, ?_⟩
  intro x v
  by_cases hv : v = 0
  · subst v
    rw [← secondLine_eq_iterated _ hf]
    simp [secondLine, q_zero]
  let z : Z := (radius (x, 1))⁻¹ • (x, 1)
  let w : E := (Real.sqrt (frobNormSq v))⁻¹ • v
  have hz : z ∈ sphereZ := normalized_mem _ (by simp)
  have hw : w ∈ sphereE := normalized_vector_mem v hv
  have hn : z.2 ≠ 0 := by
    change (radius (x, 1))⁻¹ * 1 ≠ 0
    exact mul_ne_zero (inv_ne_zero (radius_pos_of_second x 1 one_ne_zero).ne')
      one_ne_zero
  have hlow := hlower z hz hn w hw
  have hupp := (hC z hz w hw).trans (le_max_right c C)
  rw [← secondLine_eq_iterated _ hf, normalized_secondLine T hT hf x v hv]
  change c * frobNormSq v ≤ frobNormSq v * secondLine T z (w, 0) ∧
    frobNormSq v * secondLine T z (w, 0) ≤ max c C * frobNormSq v
  constructor
  · rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left hlow (q_nonneg v)
  · rw [mul_comm (max c C)]
    exact mul_le_mul_of_nonneg_left hupp (q_nonneg v)

private lemma select_density (M : Z → ℝ) (J : ℝ × Z → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (hMc : ConvexOn ℝ Set.univ M)
    (hMe : ∀ x s, M (x, -s) = M (x, s))
    (hMh : homogeneousZ M)
    (hMs : ∀ z : Z, z.2 ≠ 0 → ContDiffAt ℝ ∞ M z)
    (hJh : ∀ d, homogeneousZ (fun z => J (d, z)))
    (hJs : ∀ p : ℝ × Z, p.2 ≠ 0 → ContDiffAt ℝ ∞ J p)
    (hJ0 : ∀ z : Z, J (0, z) = ε * frobNormSq z.1 / 2) :
    ∃ d C : ℝ, 0 < d ∧
      IsUniformlyConvexDensity 43 5 (slice (total M J d)) (ε / 2) C := by
  obtain ⟨d, hd, hlow⟩ := uniform_parameter_lower J ε hε hJs hJ0
  have hs := total_smooth M J hMs hJs d hd
  have hh := total_homogeneous M J hMh hJh d
  have hl : ∀ z ∈ sphereZ, z.2 ≠ 0 → ∀ v ∈ sphereE,
      ε / 2 ≤ secondLine (total M J d) z (v, 0) := by
    rintro ⟨x, s⟩ hz hn v hv
    change s ≠ 0 at hn
    let f : E → ℝ := fun y => base M d (y, s)
    let g : E → ℝ := fun y => J (d, (y, s))
    have hf : ContDiff ℝ ∞ f := by
      rw [contDiff_iff_contDiffAt]
      intro y
      have hne : (y, s) ≠ (0 : Z) := fun he => hn (congrArg Prod.snd he)
      exact (base_smooth M hMs d hd _ hne).comp y
        (contDiffAt_id.prodMk contDiffAt_const)
    have hg : ContDiff ℝ ∞ g := by
      rw [contDiff_iff_contDiffAt]
      intro y
      have hne : (y, s) ≠ (0 : Z) := fun he => hn (congrArg Prod.snd he)
      exact (hJs (d, (y, s)) hne).comp y
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    have hf0 := secondLine_convex f hf (base_convex M hMc hMe d hd s hn) x v
    have hg0 : ε / 2 ≤ secondLine g x v := by
      have h := hlow (x, s) hz v hv
      rw [← secondLine_parameter] at h
      exact h
    rw [← secondLine_slice]
    change ε / 2 ≤ secondLine (fun y => f y + g y) x v
    rw [secondLine_add f g hf hg]
    exact le_add_of_nonneg_of_le hf0 hg0
  obtain ⟨C, hC⟩ := density_of_spherical_bounds _ hh hs (ε / 2)
    (by positivity) hl
  exact ⟨d, C, hd, hC⟩

private lemma agrees_on_rays (H g : E → ℝ) (M : Z → ℝ) (χ : E → ℝ)
    (L : Z →L[ℝ] ℝ) (ε d : ℝ)
    (hg : ∀ x, g x = H x - ε * frobNormSq x)
    (x : E) (hχ : (fun y : E => χ (direction (y, 1))) =ᶠ[𝓝 x]
      (fun _ => 1)) :
    slice (total M (correction g M χ L ε) d) =ᶠ[𝓝 x]
      (fun y => (1 / 2 : ℝ) * H y) := by
  filter_upwards [hχ] with y hy
  change χ (direction (y, 1)) = 1 at hy
  simp only [slice, total, base, correction, hy, hg]
  ring

private lemma flux_of_local_half (F H : E → ℝ)
    (hF : ContDiff ℝ ∞ F) (hH : homogeneous H)
    (x : E) (hx : ContDiffAt ℝ ∞ H x)
    (β : ℝ) (hβ : 0 < β)
    (he : F =ᶠ[𝓝 (β • x)] (fun y => (1 / 2 : ℝ) * H y)) :
    fluxOf F (β • x) = ((1 / 2 : ℝ) * β) • fluxOf H x := by
  have hcomp : (fun y : E => F (β • y)) =ᶠ[𝓝 x]
      (fun y : E => ((1 / 2 : ℝ) * β ^ 2) * H y) := by
    have hc : ContinuousAt (fun y : E => β • y) x := by fun_prop
    filter_upwards [he.comp_tendsto hc] with y hy
    change F (β • y) = (1 / 2 : ℝ) * H (β • y) at hy
    rw [hy, hH β hβ.le]
    ring
  have hlin : HasFDerivAt (fun y : E => β • y)
      (β • ContinuousLinearMap.id ℝ E) x := by
    exact (β • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have hf := ((hF.differentiable (by simp)) (β • x)).hasFDerivAt.comp x hlin
  have hh := (hx.differentiableAt (by simp)).hasFDerivAt.const_mul
    ((1 / 2 : ℝ) * β ^ 2)
  have hd := hf.unique (hh.congr_of_eventuallyEq hcomp)
  funext i j
  let v : E := Pi.single i (Pi.single j (1 : ℝ))
  have hv := DFunLike.congr_fun hd v
  change fderiv ℝ F (β • x) (β • v) =
    ((1 / 2 : ℝ) * β ^ 2) * fderiv ℝ H x v at hv
  rw [map_smul, smul_eq_mul] at hv
  change fderiv ℝ F (β • x) v =
    ((1 / 2 : ℝ) * β) * fderiv ℝ H x v
  apply mul_left_cancel₀ hβ.ne'
  rw [hv]
  ring

private lemma radius_at_origin : radius (0, 1) = 1 := by
  simp [radius, q_zero]

private lemma direction_at_origin : direction (0, 1) = 0 := by
  simp [direction]

private lemma radius_line_origin (v : E) :
    HasDerivAt (fun t : ℝ => radius (t • v, 1)) 0 0 := by
  have hq : HasDerivAt (fun t : ℝ => t ^ 2 * frobNormSq v + 1) 0 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const
      (frobNormSq v)).add_const 1)
  have hs := hq.sqrt (by norm_num)
  have he : (fun t : ℝ => radius (t • v, 1)) =
      (fun t : ℝ => Real.sqrt (t ^ 2 * frobNormSq v + 1)) := by
    funext t
    simp [radius, q_smul]
  rw [he]
  simpa using hs

private lemma flux_at_origin (g : E → ℝ) (M : Z → ℝ) (χ : E → ℝ)
    (ε d : ℝ) (hd : 0 < d)
    (hMh : homogeneousZ M)
    (hMs : ContDiffAt ℝ ∞ M (0, 1))
    (hχ : χ =ᶠ[𝓝 0] (fun _ => 0))
    (hF : ContDiff ℝ ∞
      (slice (total M (correction g M χ (fderiv ℝ M (0, 1)) ε) d))) :
    fluxOf (slice (total M (correction g M χ (fderiv ℝ M (0, 1)) ε) d)) 0 = 0 := by
  let L := fderiv ℝ M (0, 1)
  let F := slice (total M (correction g M χ L ε) d)
  have hdir : Tendsto (fun x : E => direction (x, 1)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, direction_at_origin] using
      direction_slice_continuousAt (0 : E)
  have he : F =ᶠ[𝓝 0] (fun y : E =>
      (d ^ 2 * M (d⁻¹ • y, radius (y, 1)) +
        ε * frobNormSq y - d * L (y, 0)) / 2) := by
    filter_upwards [hχ.comp_tendsto hdir] with y hy
    change χ (direction (y, 1)) = 0 at hy
    have hw : (y, d * radius (y, 1)) =
        d • (d⁻¹ • y, radius (y, 1)) := by
      apply Prod.ext
      · exact (smul_inv_smul₀ hd.ne' y).symm
      · rfl
    simp only [F, slice, total, base, correction, hy, zero_mul, add_zero, mul_one]
    rw [hw, hMh d hd]
    ring
  have hzero : ∀ v : E, fderiv ℝ F 0 v = 0 := by
    intro v
    have htv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt] using htv.continuousAt
    have hline : (fun t : ℝ => F (t • v)) =ᶠ[𝓝 0]
        (fun t : ℝ =>
          (d ^ 2 * M (t • (d⁻¹ • v), radius (t • v, 1)) +
            ε * (t ^ 2 * frobNormSq v) - d * (t * L (v, 0))) / 2) := by
      filter_upwards [he.comp_tendsto ht] with t ht'
      simp only [Function.comp_apply] at ht'
      rw [ht', q_smul, smul_comm d⁻¹ t]
      have hw : (t • v, (0 : ℝ)) = t • (v, (0 : ℝ)) := by
        apply Prod.ext
        · rfl
        · simp
      rw [hw, map_smul, smul_eq_mul]
    have hp : HasDerivAt (fun t : ℝ =>
        (t • (d⁻¹ • v), radius (t • v, 1))) (d⁻¹ • v, (0 : ℝ)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • (d⁻¹ • v)) (d⁻¹ • v) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (d⁻¹ • v)
      exact h1.prodMk (radius_line_origin v)
    have hm : HasFDerivAt M L
        ((0 : ℝ) • (d⁻¹ • v), radius ((0 : ℝ) • v, 1)) := by
      simpa [L, radius_at_origin] using
        (hMs.differentiableAt (by simp)).hasFDerivAt
    have hm' := hm.comp_hasDerivAt 0 hp
    have hq : HasDerivAt (fun t : ℝ => t ^ 2 * frobNormSq v) 0 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (frobNormSq v)
    have hl := ((hasDerivAt_id' (0 : ℝ)).mul_const (L (v, 0))).const_mul d
    have hsum := ((((hm'.const_mul (d ^ 2)).add
      (hq.const_mul ε)).sub hl).div_const 2)
    have hw : (d⁻¹ • v, (0 : ℝ)) = d⁻¹ • (v, (0 : ℝ)) := by
      apply Prod.ext
      · rfl
      · simp
    have hval : (d ^ 2 * L (d⁻¹ • v, 0) + ε * 0 -
        d * (1 * L (v, 0))) / 2 = 0 := by
      rw [hw, map_smul, smul_eq_mul]
      field_simp
      ring
    have hsum' : HasDerivAt (fun t : ℝ => F (t • v)) 0 0 := by
      nth_rw 1 [← hval]
      exact hsum.congr_of_eventuallyEq hline
    have hFd : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • v) := by
      simpa using ((hF.differentiable (by simp)) (0 : E)).hasFDerivAt
    have hcomp := hFd.comp_hasDerivAt 0 htv
    change HasDerivAt (fun t : ℝ => F (t • v)) (fderiv ℝ F 0 v) 0 at hcomp
    exact hcomp.unique hsum'
  funext i j
  exact hzero (Pi.single i (Pi.single j (1 : ℝ)))

end

/-- Uniformly convex smoothing (§4.4) for positively 2-homogeneous $H$, smooth near compact $K$ away
from zero. Assume a quadratic bound, convexity after subtracting $ε‖X‖²$ for $ε>0$, and $β_0>0$.
The smooth density $F_0$ has uniform positive lower and finite upper Hessian bounds,
zero flux at zero, and flux $β DH(X)/2$ at $βX$ for $X$ in $K$ and $β ≥ β_0$. -/
theorem exists_global_uniformly_convex_smoothing
    (H : Mat 43 5 → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (h_homog : ∀ (t : ℝ), 0 ≤ t → ∀ X : Mat 43 5, H (t • X) = t ^ 2 * H X)
    (h_conv : ConvexOn ℝ Set.univ (fun X : Mat 43 5 => H X - ε * frobNormSq X))
    (_h_bdd : ∃ C : ℝ, ∀ X : Mat 43 5, |H X| ≤ C * frobNormSq X)
    (K : Set (Mat 43 5)) (hK_compact : IsCompact K)
    (hK_nonzero : ∀ X ∈ K, 0 < frobNormSq X)
    (U : Set (Mat 43 5)) (hU_open : IsOpen U) (hKU : K ⊆ U)
    (hH_smooth : ContDiffOn ℝ ∞ H U)
    (β₀ : ℝ) (hβ₀ : 0 < β₀) :
    ∃ (lam Lam : ℝ) (F₀ : Mat 43 5 → ℝ),
      IsUniformlyConvexDensity 43 5 F₀ lam Lam ∧
      fluxOf F₀ 0 = 0 ∧
      ∀ X ∈ K, ∀ β : ℝ, β₀ ≤ β →
        fluxOf F₀ (β • X) = ((1 / 2 : ℝ) * β) • fluxOf H X := by
  let g : E → ℝ := fun x => H x - ε * frobNormSq x
  have hgc : ConvexOn ℝ Set.univ g := h_conv
  have hgh : homogeneous g := by
    intro t ht x
    unfold g
    rw [h_homog t ht, q_smul]
    ring
  have hgcont : Continuous g := by
    exact continuousOn_univ.mp (hgc.continuousOn isOpen_univ)
  have hgs : ContDiffOn ℝ ∞ g U :=
    hH_smooth.sub (contDiffOn_const.mul q_smooth.contDiffOn)
  have hgood : ∀ x ∈ K, smoothNear g x := by
    intro x hx
    exact smoothNear_of_open g U hU_open hgs (hKU hx)
  obtain ⟨χ, hχ, hχ0, hχsupp, hχray⟩ :=
    radial_cutoff g hgh K hK_compact hK_nonzero hgood β₀ hβ₀
  obtain ⟨μ, hprob, hint, hreg⟩ := smoothing_kernel g hgcont
  let _ : IsProbabilityMeasure μ := hprob
  let M := averaged μ g
  let L := fderiv ℝ M (0, 1)
  let J := correction g M χ L ε
  have hMh : homogeneousZ M := averaged_homogeneous μ g hgh
  have hMc : ConvexOn ℝ Set.univ M := averaged_convex μ hint g hgcont hgc
  have hMe : ∀ x s, M (x, -s) = M (x, s) := averaged_even μ g
  have hMs : ∀ z : Z, z.2 ≠ 0 → ContDiffAt ℝ ∞ M z :=
    fun z hz => hreg z (Or.inl hz)
  have hJh : ∀ d, homogeneousZ (fun z => J (d, z)) :=
    correction_homogeneous g M χ L ε hgh hMh
  have hJs : ∀ p : ℝ × Z, p.2 ≠ 0 → ContDiffAt ℝ ∞ J p :=
    correction_smooth g M χ L ε hgh hreg hχ hχsupp
  have hJ0 : ∀ z : Z, J (0, z) = ε * frobNormSq z.1 / 2 :=
    correction_zero g M χ L ε (averaged_zero μ g)
  obtain ⟨d, C, hd, hden⟩ :=
    select_density M J ε hε hMc hMe hMh hMs hJh hJs hJ0
  refine ⟨ε / 2, C, slice (total M J d), hden, ?_, ?_⟩
  · exact flux_at_origin g M χ ε d hd hMh (hMs (0, 1) one_ne_zero)
      hχ0 hden.2.2.1
  · intro x hx β hβ
    have hlocal := agrees_on_rays H g M χ L ε d (fun _ => rfl)
      (β • x) (hχray x hx β hβ)
    exact flux_of_local_half _ H hden.2.2.1 h_homog x
      (hH_smooth.contDiffAt (hU_open.mem_nhds (hKU hx))) β
      (lt_of_lt_of_le hβ₀ hβ) hlocal

end GradientFlowBlowup5D
