module

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import TorusGradFlow.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 3.1 (Part 1): Smooth Periodic Poisson Inversion on `𝕋³ × [a, b]`

Given a smooth `2π`-periodic function `g : ℝ³ × [a, b] → ℝ` with zero spatial mean at every
`t ∈ [a, b]`, constructs a smooth `2π`-periodic function `u : ℝ³ × [a, b]` → ℝ solving
`-Δ u(·, t) = g(·, t)` via rapidly decaying 3D Fourier series.
-/

@[expose] public section

open scoped ContDiff BigOperators Topology Classical
open MeasureTheory Set Filter

namespace TorusGradFlow.Proofs

noncomputable section

private abbrev Freq := Fin 3 → ℤ

private abbrev ST := Vec 3 × ℝ

private def closedCube : Set (Vec 3) :=
  Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)

private abbrev Box := ↥closedCube

private instance : CompactSpace Box :=
  isCompact_iff_compactSpace.mp (show IsCompact closedCube from isCompact_Icc)

private lemma cube_subset_closedCube :
    torusCube 3 ⊆ closedCube := by
  intro x hx
  constructor
  · intro j
    exact (hx j (Set.mem_univ j)).1.le
  · intro j
    exact (hx j (Set.mem_univ j)).2.le

private lemma cube_measurable :
    MeasurableSet (torusCube 3) := by
  unfold torusCube
  exact (measurableSet_pi Set.countable_univ).mpr
    (Or.inl (fun _ _ => measurableSet_Ioo))

private lemma cube_finite :
    volume (torusCube 3) < ⊤ :=
  lt_of_le_of_lt (measure_mono cube_subset_closedCube)
    (show IsCompact closedCube from isCompact_Icc).measure_lt_top

private def pack (f : Vec 3 → ℝ) (x : Vec 3) : C(Box, ℝ) :=
  if h : Continuous f then
    ⟨fun y => f (x + y.val),
      h.comp (continuous_const.add continuous_subtypeVal)⟩
  else 0

private lemma pack_apply {f : Vec 3 → ℝ} (hf : Continuous f)
    (x : Vec 3) (y : Box) :
    pack f x y = f (x + y.val) := by
  simp [pack, hf]

private lemma pack_periodic {f : Vec 3 → ℝ}
    (hf : Continuous f) (hp : IsPeriodic f) :
    IsPeriodic (pack f) := by
  intro x k
  ext y
  rw [pack_apply hf, pack_apply hf]
  have h :
      (fun i => x i + 2 * Real.pi * (k i : ℝ)) + y.val =
        (fun i => (x + y.val) i + 2 * Real.pi * (k i : ℝ)) := by
    funext i
    simp only [Pi.add_apply]
    ring
  rw [h]
  exact hp (x + y.val) k

private lemma smooth_slice {s : Set ℝ} {f : Vec 3 → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ s))
    {t : ℝ} (ht : t ∈ s) :
    ContDiff ℝ ∞ (fun x => f x t) := by
  have hi : ContDiff ℝ ∞ (fun x : Vec 3 => (x, t)) :=
    contDiff_id.prodMk contDiff_const
  have hm : Set.MapsTo (fun x : Vec 3 => (x, t))
      Set.univ (Set.univ ×ˢ s) :=
    fun _ _ => ⟨Set.mem_univ _, ht⟩
  exact contDiffOn_univ.mp (hf.comp hi.contDiffOn hm)

private def bundleApply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : C(Box, ST →L[ℝ] E)) : ST →L[ℝ] C(Box, E) :=
  let L : ST →ₗ[ℝ] C(Box, E) :=
    { toFun := fun v =>
        ⟨fun y => A y v, A.continuous.clm_apply continuous_const⟩
      map_add' := by
        intro v w
        ext y
        simp
      map_smul' := by
        intro c v
        ext y
        simp }
  L.mkContinuous ‖A‖ (by
    intro v
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    change ‖A y v‖ ≤ ‖A‖ * ‖v‖
    exact (A y).le_of_opNorm_le (A.norm_coe_le_norm y) v)

private lemma bundleApply_apply {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : C(Box, ST →L[ℝ] E)) (v : ST) (y : Box) :
    bundleApply A v y = A y v := rfl

private def boundedBoxMap (F G : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : C(Box, F) →ₗ[ℝ] G)
    (hL : ∀ A : C(Box, F), ‖L A‖ ≤ (1 : ℝ) * ‖A‖) :
    C(Box, F) →L[ℝ] G := by
  refine L.mkContinuous (1 : ℝ) ?_
  exact hL

set_option maxHeartbeats 1000000 in
private def bundleFlip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(Box, ST →L[ℝ] E) →L[ℝ] (ST →L[ℝ] C(Box, E)) := by
  let L : C(Box, ST →L[ℝ] E) →ₗ[ℝ] (ST →L[ℝ] C(Box, E)) :=
    { toFun := bundleApply
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        apply ContinuousMap.ext
        intro y
        rfl
      map_smul' := by
        intro c A
        apply ContinuousLinearMap.ext
        intro v
        apply ContinuousMap.ext
        intro y
        rfl }
  have hL : ∀ A : C(Box, ST →L[ℝ] E),
      ‖L A‖ ≤ (1 : ℝ) * ‖A‖ := by
    intro A
    rw [one_mul]
    apply (bundleApply A).opNorm_le_bound (norm_nonneg A)
    intro v
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    change ‖A y v‖ ≤ ‖A‖ * ‖v‖
    exact (A y).le_of_opNorm_le (A.norm_coe_le_norm y) v
  refine boundedBoxMap (ST →L[ℝ] E) (ST →L[ℝ] C(Box, E)) L ?_
  exact hL

private lemma bundleFlip_apply {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : C(Box, ST →L[ℝ] E)) (v : ST) (y : Box) :
    bundleFlip A v y = A y v := rfl

private lemma bundle_close {F : Type} [NormedAddCommGroup F]
    {D : Set ST} {A : ST → C(Box, F)} {p : ST}
    (ha : ContinuousWithinAt A D p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ D, dist r p < δ →
      ∀ y : Box, ‖A r y - A p y‖ ≤ ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp ha ε hε
  refine ⟨δ, hδ, ?_⟩
  intro r hr hr' y
  have h := hclose hr hr'
  rw [dist_eq_norm] at h
  exact ((A r - A p).norm_coe_le_norm y).trans h.le

private lemma bundle_hasFDerivWithinAt {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set ST} (hc : Convex ℝ D)
    {H : ST → C(Box, E)} {A : ST → C(Box, ST →L[ℝ] E)}
    (ha : ContinuousOn A D)
    (hd : ∀ y : Box, ∀ p ∈ D,
      HasFDerivWithinAt (fun q => H q y) (A p y) D p)
    (p : ST) (hp : p ∈ D) :
    HasFDerivWithinAt H (bundleFlip (A p)) D p := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound ?_
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ :=
    bundle_close (F := ST →L[ℝ] E) (ha p hp) hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ)] with q hq hq'
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  let S := D ∩ Metric.ball p δ
  have hS : Convex ℝ S := hc.inter (convex_ball p δ)
  have hder : ∀ r ∈ S,
      HasFDerivWithinAt (fun z => H z y - A p y z)
        (A r y - A p y) S r := by
    intro r hr
    exact ((hd y r hr.1).mono Set.inter_subset_left).sub
      (A p y).hasFDerivAt.hasFDerivWithinAt
  have hb : ∀ r ∈ S, ‖A r y - A p y‖ ≤ ε := by
    intro r hr
    exact hclose r hr.1 hr.2 y
  have hm := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => H z y - A p y z)
    (f' := fun r => A r y - A p y)
    hder hb (show p ∈ S from ⟨hp, Metric.mem_ball_self hδ⟩)
    (show q ∈ S from ⟨hq, hq'⟩)
  simp only [sub_apply, bundleFlip_apply]
  rw [map_sub]
  have he :
      H q y - H p y - (A p y q - A p y p) =
        (H q y - A p y q) - (H p y - A p y p) := by abel
  rw [he]
  exact hm

private lemma shift_mem {s : Set ℝ} {p : ST}
    (hp : p ∈ Set.univ ×ˢ s) (y : Box) :
    p + ((y.val, 0) : ST) ∈ Set.univ ×ˢ s := by
  refine ⟨Set.mem_univ _, ?_⟩
  change p.2 + 0 ∈ s
  simpa using hp.2

private def shiftFamily {E : Type} [NormedAddCommGroup E]
    {s : Set ℝ} {f : ST → E}
    (hf : ContinuousOn f (Set.univ ×ˢ s)) (p : ST) : C(Box, E) :=
  if hp : p ∈ Set.univ ×ˢ s then
    ⟨fun y => f (p + ((y.val, 0) : ST)), by
      have hi : Continuous (fun y : Box => p + ((y.val, 0) : ST)) :=
        continuous_const.add (continuous_subtypeVal.prodMk continuous_const)
      exact continuousOn_univ.mp
        (hf.comp hi.continuousOn (fun y _ => shift_mem hp y))⟩
  else 0

private lemma shiftFamily_apply {E : Type} [NormedAddCommGroup E]
    {s : Set ℝ} {f : ST → E}
    (hf : ContinuousOn f (Set.univ ×ˢ s))
    {p : ST} (hp : p ∈ Set.univ ×ˢ s) (y : Box) :
    shiftFamily hf p y = f (p + ((y.val, 0) : ST)) := by
  simp [shiftFamily, hp]

private lemma shiftFamily_continuous {E : Type} [NormedAddCommGroup E]
    {s : Set ℝ} {f : ST → E}
    (hf : ContinuousOn f (Set.univ ×ˢ s)) :
    ContinuousOn (shiftFamily hf) (Set.univ ×ˢ s) := by
  let D : Set ST := Set.univ ×ˢ s
  let K : C(↥D × Box, E) :=
    ⟨fun z => f (z.1.val + ((z.2.val, 0) : ST)), by
      have hi : Continuous (fun z : ↥D × Box =>
          z.1.val + ((z.2.val, 0) : ST)) :=
        (continuous_subtypeVal.comp continuous_fst).add
          ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_const)
      exact continuousOn_univ.mp
        (hf.comp hi.continuousOn (fun z _ => shift_mem z.1.property z.2))⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have he : D.domRestrict (shiftFamily hf) = ⇑K.curry := by
    funext p
    ext y
    exact shiftFamily_apply hf p.property y
  rw [he]
  exact K.curry.continuous

private lemma shiftFamily_smooth_nat {s : Set ℝ}
    (hc : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ST → E} (hf : ContDiffOn ℝ ∞ f (Set.univ ×ˢ s)) :
    ContDiffOn ℝ n (shiftFamily hf.continuousOn) (Set.univ ×ˢ s) := by
  induction n generalizing E with
  | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact shiftFamily_continuous _
  | succ n ih =>
      let D : Set ST := Set.univ ×ˢ s
      have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod hu
      have hconv : Convex ℝ D := convex_univ.prod hc
      have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f D) D :=
        hf.fderivWithin hD (by simp)
      let H := shiftFamily hf.continuousOn
      let A := shiftFamily hd.continuousOn
      have hev : ∀ y : Box, ∀ p ∈ D,
          HasFDerivWithinAt (fun q => H q y) (A p y) D p := by
        intro y p hp
        let v : ST := (y.val, 0)
        have hi : HasFDerivWithinAt (fun q : ST => q + v)
            (ContinuousLinearMap.id ℝ ST) D p :=
          ((hasFDerivAt_id p).add_const v).hasFDerivWithinAt
        have hm : Set.MapsTo (fun q : ST => q + v) D D :=
          fun _ hq => shift_mem hq y
        have h := ((hf.differentiableOn (by simp) (p + v)
          (shift_mem hp y)).hasFDerivWithinAt).comp p hi hm
        change HasFDerivWithinAt (fun q => H q y)
          (shiftFamily hd.continuousOn p y) D p
        rw [shiftFamily_apply hd.continuousOn hp]
        exact h.congr (fun q hq => shiftFamily_apply hf.continuousOn hq y)
          (shiftFamily_apply hf.continuousOn hp y)
      have hder : ∀ p ∈ D, HasFDerivWithinAt H (bundleFlip (A p)) D p :=
        bundle_hasFDerivWithinAt hconv (shiftFamily_continuous hd.continuousOn) hev
      have hdiff : DifferentiableOn ℝ H D :=
        fun p hp => (hder p hp).differentiableWithinAt
      have hcd : ContDiffOn ℝ n (fderivWithin ℝ H D) D := by
        have ha : ContDiffOn ℝ n A D := ih hd
        apply (bundleFlip.contDiff.comp_contDiffOn ha).congr
        intro p hp
        exact (hder p hp).fderivWithin (hD p hp)
      change ContDiffOn ℝ (↑(n + 1 : ℕ)) H D
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hD]
      simp [hdiff, hcd]

private lemma smooth_pack {s : Set ℝ}
    (hc : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    {f : Vec 3 → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ s)) :
    ContDiffOn ℝ ∞
      (fun p : ST => pack (fun y => f y p.2) p.1)
      (Set.univ ×ˢ s) := by
  have h : ContDiffOn ℝ ∞ (shiftFamily hf.continuousOn) (Set.univ ×ˢ s) := by
    rw [contDiffOn_infty]
    intro n
    exact shiftFamily_smooth_nat hc hu n hf
  apply h.congr
  intro p hp
  ext y
  rw [pack_apply (smooth_slice hf hp.2).continuous,
    shiftFamily_apply hf.continuousOn hp]
  change f (p.1 + y.val) p.2 = f (p.1 + y.val) (p.2 + 0)
  rw [add_zero]

private lemma smooth_pack_spatial {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pack f) := by
  have h : ContDiffOn ℝ ∞
      (Function.uncurry (fun (x : Vec 3) (_ : ℝ) => f x))
      (Set.univ ×ˢ (Set.univ : Set ℝ)) :=
    (hf.comp contDiff_fst).contDiffOn
  have H := smooth_pack (s := (Set.univ : Set ℝ))
    convex_univ uniqueDiffOn_univ h
  have hi : ContDiff ℝ ∞ (fun x : Vec 3 => (x, (0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hm : Set.MapsTo (fun x : Vec 3 => (x, (0 : ℝ)))
      Set.univ (Set.univ ×ˢ (Set.univ : Set ℝ)) :=
    fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  exact contDiffOn_univ.mp (H.comp hi.contDiffOn hm)

private lemma smooth_pd {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : Fin 3) :
    ContDiff ℝ ∞ (pderiv j f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) :=
    hf.fderiv_right (by simp)
  exact hd.clm_apply contDiff_const

private lemma pd_translate {f : Vec 3 → ℝ}
    (hf : Differentiable ℝ f) (j : Fin 3) (v x : Vec 3) :
    pderiv j (fun y => f (y + v)) x = pderiv j f (x + v) := by
  have h₁ : HasFDerivAt (fun y : Vec 3 => y + v)
      (ContinuousLinearMap.id ℝ (Vec 3)) x :=
    (hasFDerivAt_id x).add_const v
  have h₂ := (hf (x + v)).hasFDerivAt.comp x h₁
  unfold pderiv
  change fderiv ℝ (f ∘ (fun y => y + v)) x _ = _
  rw [h₂.fderiv]
  rfl

private lemma periodic_pd {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f) (j : Fin 3) :
    IsPeriodic (pderiv j f) := by
  intro x k
  let v : Vec 3 := fun i => 2 * Real.pi * (k i : ℝ)
  have he : (fun y => f (y + v)) = f := by
    funext y
    exact hp y k
  change pderiv j f (x + v) = pderiv j f x
  rw [← pd_translate (hf.differentiable (by simp)) j v x, he]

private lemma smooth_pd_joint {s : Set ℝ} (hu : UniqueDiffOn ℝ s)
    {f : Vec 3 → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ s))
    (j : Fin 3) :
    ContDiffOn ℝ ∞
      (Function.uncurry (fun x t => pderiv j (fun y => f y t) x))
      (Set.univ ×ˢ s) := by
  let D : Set ST := Set.univ ×ˢ s
  let e : Vec 3 := Pi.single j (1 : ℝ)
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod hu
  have hd : ContDiffOn ℝ ∞
      (fderivWithin ℝ (Function.uncurry f) D) D :=
    hf.fderivWithin hD (by simp)
  have hA : ContDiffOn ℝ ∞
      (fun p => fderivWithin ℝ (Function.uncurry f) D p (e, 0)) D :=
    hd.clm_apply contDiffOn_const
  apply hA.congr
  intro p hp
  let i : Vec 3 →L[ℝ] ST :=
    (ContinuousLinearMap.id ℝ (Vec 3)).prod
      (0 : Vec 3 →L[ℝ] ℝ)
  have hi : HasFDerivAt (fun y : Vec 3 => (y, p.2)) i p.1 := by
    simpa [i] using
      (i.hasFDerivAt (x := p.1)).add_const ((0, p.2) : ST)
  have hm : Set.MapsTo (fun y : Vec 3 => (y, p.2)) Set.univ D :=
    fun _ _ => ⟨Set.mem_univ _, hp.2⟩
  have hc := ((hf.differentiableOn (by simp) p hp).hasFDerivWithinAt).comp
    p.1 (hi.hasFDerivWithinAt (s := Set.univ)) hm
  have hc' := hasFDerivWithinAt_univ.mp hc
  change fderiv ℝ ((Function.uncurry f) ∘ (fun y : Vec 3 => (y, p.2))) p.1 e =
    fderivWithin ℝ (Function.uncurry f) D p (e, 0)
  rw [hc'.fderiv]
  rfl

private def negLap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Vec 3 → E) (x : Vec 3) : E :=
  -(∑ j : Fin 3, pderiv j (pderiv j f) x)

private def raiseOrder (f : Vec 3 → ℝ) (x : Vec 3) : ℝ :=
  f x + negLap f x

private def raiseThree (f : Vec 3 → ℝ) : Vec 3 → ℝ :=
  raiseOrder (raiseOrder (raiseOrder f))

private lemma smooth_negLap {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (negLap f) := by
  have h := fun j => smooth_pd (smooth_pd hf j) j
  change ContDiff ℝ ∞
    (fun x => -(∑ j : Fin 3, pderiv j (pderiv j f) x))
  simp only [Fin.sum_univ_three]
  exact (((h 0).add (h 1)).add (h 2)).neg

private lemma smooth_raiseOrder {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (raiseOrder f) :=
  hf.add (smooth_negLap hf)

private lemma smooth_raiseThree {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (raiseThree f) :=
  smooth_raiseOrder (smooth_raiseOrder (smooth_raiseOrder hf))

private lemma periodic_negLap {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f) :
    IsPeriodic (negLap f) := by
  intro x k
  unfold negLap
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact periodic_pd (smooth_pd hf j) (periodic_pd hf hp j) j x k

private lemma periodic_raiseOrder {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f) :
    IsPeriodic (raiseOrder f) := by
  intro x k
  unfold raiseOrder
  rw [hp x k, periodic_negLap hf hp x k]

private lemma periodic_raiseThree {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f) :
    IsPeriodic (raiseThree f) :=
  periodic_raiseOrder (smooth_raiseOrder (smooth_raiseOrder hf))
    (periodic_raiseOrder (smooth_raiseOrder hf) (periodic_raiseOrder hf hp))

private lemma smooth_raiseOrder_joint {s : Set ℝ}
    (hu : UniqueDiffOn ℝ s) {f : Vec 3 → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ s)) :
    ContDiffOn ℝ ∞
      (Function.uncurry (fun x t => raiseOrder (fun y => f y t) x))
      (Set.univ ×ˢ s) := by
  have h := fun j => smooth_pd_joint hu (smooth_pd_joint hu hf j) j
  simp only [raiseOrder, negLap, Fin.sum_univ_three] at h ⊢
  exact hf.add ((((h 0).add (h 1)).add (h 2)).neg)

private lemma smooth_raiseThree_joint {s : Set ℝ}
    (hu : UniqueDiffOn ℝ s) {f : Vec 3 → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ s)) :
    ContDiffOn ℝ ∞
      (Function.uncurry (fun x t => raiseThree (fun y => f y t) x))
      (Set.univ ×ˢ s) :=
  smooth_raiseOrder_joint hu
    (smooth_raiseOrder_joint hu (smooth_raiseOrder_joint hu hf))

private lemma pd_post {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec 3 → E} (L : E →L[ℝ] F)
    (hf : Differentiable ℝ f) (j : Fin 3) (x : Vec 3) :
    pderiv j (fun y => L (f y)) x = L (pderiv j f x) := by
  have h := L.hasFDerivAt.comp x (hf x).hasFDerivAt
  unfold pderiv
  change fderiv ℝ (L ∘ f) x _ = _
  rw [h.fderiv]
  rfl

private lemma pd_pack {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : Fin 3) (x : Vec 3) :
    pderiv j (pack f) x = pack (pderiv j f) x := by
  ext y
  let L : C(Box, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ y
  have hd := (smooth_pack_spatial hf).differentiable (by simp)
  have he : (fun z => L (pack f z)) = (fun z => f (z + y.val)) := by
    funext z
    exact pack_apply hf.continuous z y
  change L (pderiv j (pack f) x) = pack (pderiv j f) x y
  rw [← pd_post L hd, he, pack_apply (smooth_pd hf j).continuous]
  exact pd_translate (hf.differentiable (by simp)) j y.val x

private lemma pd_linear_pack {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : C(Box, ℝ) →L[ℝ] E)
    {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    pderiv j (fun x => L (pack f x)) =
      (fun x => L (pack (pderiv j f) x)) := by
  funext x
  rw [pd_post L ((smooth_pack_spatial hf).differentiable (by simp)),
    pd_pack hf]

private lemma negLap_linear_pack {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : C(Box, ℝ) →L[ℝ] E)
    {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : Vec 3) :
    negLap (fun y => L (pack f y)) x = L (pack (negLap f) x) := by
  have he (j : Fin 3) :
      pderiv j (pderiv j (fun y => L (pack f y))) x =
        L (pack (pderiv j (pderiv j f)) x) := by
    rw [pd_linear_pack L hf j, pd_linear_pack L (smooth_pd hf j) j]
  change -(∑ j : Fin 3, pderiv j (pderiv j (fun y => L (pack f y))) x) =
    L (pack (negLap f) x)
  simp only [he]
  rw [← map_sum, ← map_neg]
  congr 1
  ext y
  rw [pack_apply (smooth_negLap hf).continuous]
  simp only [neg_apply, sum_apply, negLap]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  exact pack_apply (smooth_pd (smooth_pd hf j) j).continuous x y

private def freqSq (k : Freq) : ℝ :=
  ∑ j : Fin 3, (k j : ℝ) ^ 2

private lemma freqSq_nonneg (k : Freq) :
    0 ≤ freqSq k :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma freqSq_ge_one {k : Freq} (hk : k ≠ 0) :
    1 ≤ freqSq k := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have h₁ : (1 : ℤ) ≤ (k j) ^ 2 := by
    have h₂ : (0 : ℤ) < (k j) ^ 2 := sq_pos_of_ne_zero hj
    omega
  have h₃ : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
    exact_mod_cast h₁
  exact h₃.trans (Finset.single_le_sum
    (f := fun i : Fin 3 => (k i : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

private lemma freqSq_pos {k : Freq} (hk : k ≠ 0) :
    0 < freqSq k :=
  lt_of_lt_of_le zero_lt_one (freqSq_ge_one hk)

private def realPhase (k : Freq) : Vec 3 →L[ℝ] ℝ :=
  ∑ j : Fin 3, (k j : ℝ) •
    (ContinuousLinearMap.proj j : Vec 3 →L[ℝ] ℝ)

private def phase (k : Freq) : Vec 3 →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (realPhase k))

private def wave (k : Freq) (x : Vec 3) : ℂ :=
  Complex.exp (phase k x)

private lemma realPhase_apply (k : Freq) (x : Vec 3) :
    realPhase k x = ∑ j : Fin 3, (k j : ℝ) * x j := by
  simp [realPhase, Fin.sum_univ_three]

private lemma phase_single (k : Freq) (j : Fin 3) :
    phase k (Pi.single j (1 : ℝ)) = Complex.I * (k j : ℂ) := by
  simp [phase, realPhase_apply, Pi.single_apply]

private lemma wave_norm (k : Freq) (x : Vec 3) :
    ‖wave k x‖ = 1 := by
  rw [wave, Complex.norm_exp]
  simp [phase]

private lemma wave_zero (x : Vec 3) :
    wave 0 x = 1 := by
  simp [wave, phase, realPhase_apply]

private lemma wave_continuous (k : Freq) :
    Continuous (wave k) :=
  Complex.continuous_exp.comp (phase k).continuous

private lemma pd_wave (k : Freq) (z : ℂ) (j : Fin 3) :
    pderiv j (fun x => z * wave k x) =
      (fun x => (z * (Complex.I * (k j : ℂ))) * wave k x) := by
  funext x
  have h := ((phase k).hasFDerivAt (x := x)).cexp.const_smul z
  unfold pderiv
  change fderiv ℝ (z • (fun y : Vec 3 => Complex.exp (phase k y))) x
    (Pi.single j (1 : ℝ)) = _
  rw [h.fderiv]
  change z * (Complex.exp (phase k x) *
    phase k (Pi.single j (1 : ℝ))) = _
  rw [phase_single, wave]
  ring

private lemma negLap_wave (k : Freq) (z : ℂ) (x : Vec 3) :
    negLap (fun y => z * wave k y) x =
      freqSq k • (z * wave k x) := by
  simp only [negLap, pd_wave]
  rw [Complex.real_smul, freqSq, Complex.ofReal_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  linear_combination
    -(z * (k j : ℂ) ^ 2 * wave k x) * Complex.I_sq

private def normalization : ℝ :=
  ((2 * Real.pi) ^ 3)⁻¹

private def coefficient (k : Freq) (f : Vec 3 → ℝ) : ℂ :=
  normalization • ∫ y in torusCube 3, f y • wave (-k) y

private lemma coefficient_zero {f : Vec 3 → ℝ}
    (hm : ∫ y in torusCube 3, f y = 0) :
    coefficient 0 f = 0 := by
  simp only [coefficient, neg_zero, wave_zero, integral_smul_const, hm,
    zero_smul, smul_zero]

private def extendBox (q : C(Box, ℝ)) (x : Vec 3) : ℝ :=
  if h : x ∈ closedCube then q ⟨x, h⟩ else 0

private lemma extendBox_val (q : C(Box, ℝ)) (x : Vec 3)
    (hx : x ∈ closedCube) :
    extendBox q x = q ⟨x, hx⟩ := by
  simp [extendBox, hx]

private lemma extendBox_continuous (q : C(Box, ℝ)) :
    ContinuousOn (extendBox q) closedCube := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : closedCube.domRestrict (extendBox q) = (fun y : Box => q y) := by
    funext y
    exact extendBox_val q y.val y.property
  rw [he]
  exact q.continuous

private lemma extendBox_add (q r : C(Box, ℝ)) :
    extendBox (q + r) = fun x => extendBox q x + extendBox r x := by
  funext x
  by_cases h : x ∈ closedCube <;> simp [extendBox, h]

private lemma extendBox_smul (a : ℝ) (q : C(Box, ℝ)) :
    extendBox (a • q) = fun x => a * extendBox q x := by
  funext x
  by_cases h : x ∈ closedCube <;> simp [extendBox, h]

private lemma mode_integrable (k : Freq) (q : C(Box, ℝ)) :
    IntegrableOn (fun y => extendBox q y • wave (-k) y) (torusCube 3) := by
  have h : ContinuousOn (fun y => extendBox q y • wave (-k) y) closedCube :=
    (extendBox_continuous q).smul (wave_continuous (-k)).continuousOn
  exact (h.integrableOn_compact
    (show IsCompact closedCube from isCompact_Icc)).mono_set cube_subset_closedCube

private def modeLinear (k : Freq) : C(Box, ℝ) →ₗ[ℝ] ℂ where
  toFun q := coefficient k (extendBox q)
  map_add' q r := by
    simp only [coefficient, extendBox_add, add_smul]
    rw [integral_add (mode_integrable k q) (mode_integrable k r), smul_add]
  map_smul' a q := by
    simp only [coefficient, extendBox_smul, mul_smul, integral_smul,
      RingHom.id_apply]
    exact smul_comm _ _ _

private def modeBound : ℝ :=
  ‖normalization‖ * (volume (torusCube 3)).toReal

private lemma modeBound_nonneg : 0 ≤ modeBound := by
  unfold modeBound
  positivity

private lemma modeLinear_bound (k : Freq) (q : C(Box, ℝ)) :
    ‖modeLinear k q‖ ≤ modeBound * ‖q‖ := by
  have hb : ∀ y ∈ torusCube 3, ‖extendBox q y • wave (-k) y‖ ≤ ‖q‖ := by
    intro y hy
    have hy' := cube_subset_closedCube hy
    rw [norm_smul, wave_norm, mul_one, extendBox_val q y hy']
    exact q.norm_coe_le_norm ⟨y, hy'⟩
  have hi : ‖∫ y in torusCube 3, extendBox q y • wave (-k) y‖ ≤
      ‖q‖ * (volume (torusCube 3)).toReal :=
    norm_setIntegral_le_of_norm_le_const cube_finite hb
  change ‖normalization •
    ∫ y in torusCube 3, extendBox q y • wave (-k) y‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ ‖normalization‖ * (‖q‖ * (volume (torusCube 3)).toReal) :=
      mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    _ = modeBound * ‖q‖ := by unfold modeBound; ring

private def mode (k : Freq) : C(Box, ℝ) →L[ℝ] ℂ :=
  (modeLinear k).mkContinuous modeBound (modeLinear_bound k)

private lemma mode_norm_le (k : Freq) :
    ‖mode k‖ ≤ modeBound :=
  (mode k).opNorm_le_bound modeBound_nonneg (modeLinear_bound k)

private lemma mode_pack {f : Vec 3 → ℝ}
    (hf : Continuous f) (k : Freq) (x : Vec 3) :
    mode k (pack f x) = coefficient k (fun y => f (x + y)) := by
  change coefficient k (extendBox (pack f x)) = _
  unfold coefficient
  congr 1
  apply setIntegral_congr_fun
  · exact cube_measurable
  · intro y hy
    change extendBox (pack f x) y • wave (-k) y = f (x + y) • wave (-k) y
    rw [extendBox_val _ _ (cube_subset_closedCube hy), pack_apply hf]

section TorusFourier

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev T3 := UnitAddTorus (Fin 3)

private def torusPoint (x : Vec 3) : T3 :=
  fun i => ↑(x i / (2 * Real.pi))

private lemma torusPoint_add (x y : Vec 3) :
    torusPoint (x + y) = torusPoint x + torusPoint y := by
  funext i
  simp [torusPoint, add_div]

private lemma torus_wave (k : Freq) (x : Vec 3) :
    UnitAddTorus.mFourier k (torusPoint x) = wave k x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusPoint,
    AddCircle.fourier_coe_apply, ← Complex.exp_sum]
  unfold wave
  congr 1
  change _ = Complex.I * (realPhase k x : ℂ)
  rw [realPhase_apply, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

private lemma wave_cancel (k : Freq) (x y : Vec 3) :
    wave (-k) (x + y) * wave k x = wave (-k) y := by
  have he : phase (-k) x = -phase k x := by
    simp [phase, realPhase_apply, Finset.sum_neg_distrib]
  unfold wave
  rw [← Complex.exp_add, map_add, he]
  congr 1
  ring

private lemma unit_fiber (x y : ℝ) :
    (y : UnitAddCircle) = (x : UnitAddCircle) ↔
      ∃ n : ℤ, y = x + (n : ℝ) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub]
  change ((↑(y - x) : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) = 0) ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    linarith

private lemma unit_rep (z : UnitAddCircle) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, (x : UnitAddCircle) = z := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (x : UnitAddCircle) = z :=
    Quotient.exists_rep z
  refine ⟨x - (⌊x⌋ : ℝ), ⟨sub_nonneg.mpr (Int.floor_le x), ?_⟩, ?_⟩
  · linarith [Int.lt_floor_add_one x]
  · rw [← hx, unit_fiber]
    refine ⟨-⌊x⌋, ?_⟩
    push_cast
    ring

private lemma torus_lift {f : Vec 3 → ℝ}
    (hf : Continuous f) (hp : IsPeriodic f) :
    ∃ F : C(T3, ℂ), ∀ x : Vec 3, F (torusPoint x) = (f x : ℂ) := by
  let P : Vec 3 → T3 := fun x i => ↑(x i)
  let K : Set (Vec 3) := Set.Icc 0 (fun _ => 1)
  let G : Vec 3 → ℂ := fun x => ↑(f ((2 * Real.pi) • x))
  have hK : IsCompact K := isCompact_Icc
  have hc : Continuous ((↑) : ℝ → UnitAddCircle) := by
    exact continuous_def.mpr (fun _ h => h)
  have hP : Continuous P :=
    continuous_pi (fun i => hc.comp (continuous_apply i))
  have hG : Continuous G := by
    let S : Vec 3 →L[ℝ] Vec 3 :=
      (2 * Real.pi) • ContinuousLinearMap.id ℝ (Vec 3)
    have hS := hf.comp S.continuous
    exact Complex.continuous_ofReal.comp hS
  have hsur : ∀ z : T3, ∃ x ∈ K, P x = z := by
    intro z
    choose x hx he using fun i => unit_rep (z i)
    exact ⟨x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, funext he⟩
  choose r hr he using hsur
  let F : T3 → ℂ := fun z => G (r z)
  have hFP (x : Vec 3) : F (P x) = G x := by
    have h : ∀ i : Fin 3, ∃ n : ℤ,
        r (P x) i = x i + (n : ℝ) := by
      intro i
      apply (unit_fiber _ _).mp
      exact congrFun (he (P x)) i
    choose n hn using h
    have hv : (2 * Real.pi) • r (P x) =
        (fun i => ((2 * Real.pi) • x) i +
          2 * Real.pi * (n i : ℝ)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, hn]
      ring
    change (f ((2 * Real.pi) • r (P x)) : ℂ) =
      (f ((2 * Real.pi) • x) : ℂ)
    rw [hv, hp ((2 * Real.pi) • x) n]
  have hF : Continuous F := by
    rw [continuous_iff_isClosed]
    intro s hs
    have hset : F ⁻¹' s = P '' (K ∩ G ⁻¹' s) := by
      ext z
      constructor
      · intro hz
        exact ⟨r z, ⟨hr z, hz⟩, he z⟩
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩
        change F (P x) ∈ s
        rw [hFP]
        exact hx
    rw [hset]
    exact ((hK.inter_right (hs.preimage hG)).image hP).isClosed
  refine ⟨⟨F, hF⟩, ?_⟩
  intro x
  change F (P (fun i => x i / (2 * Real.pi))) = (f x : ℂ)
  rw [hFP]
  have hv : (2 * Real.pi) • (fun i => x i / (2 * Real.pi)) = x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  unfold G
  rw [hv]

open MeasureTheory.Measure in
private lemma cube_ae_half_open :
    torusCube 3 =ᵐ[volume]
      Set.pi Set.univ (fun _ => Set.Ioc (-Real.pi) Real.pi) := by
  unfold torusCube
  exact ae_eq_set_pi (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    (fun _ _ => Ioo_ae_eq_Ioc)

open scoped Pointwise in
private lemma unit_cube_image :
    (2 * Real.pi) • {x : Vec 3 | ∀ i, x i ∈
      Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} =
      Set.pi Set.univ (fun _ => Set.Ioc (-Real.pi) Real.pi) := by
  have hR : 0 < 2 * Real.pi := by positivity
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    intro i _
    change -Real.pi < 2 * Real.pi * x i ∧
      2 * Real.pi * x i ≤ Real.pi
    have hl := mul_lt_mul_of_pos_left (hx i).1 hR
    have hu := mul_le_mul_of_nonneg_left (hx i).2 hR.le
    constructor <;> linarith
  · intro hy
    refine ⟨fun i => y i / (2 * Real.pi), ?_, ?_⟩
    · intro i
      have hi := hy i (Set.mem_univ i)
      change -Real.pi < y i ∧ y i ≤ Real.pi at hi
      change -(1 / 2 : ℝ) < y i / (2 * Real.pi) ∧
        y i / (2 * Real.pi) ≤ -(1 / 2 : ℝ) + 1
      rw [lt_div_iff₀ hR, div_le_iff₀ hR]
      constructor <;> linarith [hi.1, hi.2]
    · funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [Real.pi_ne_zero]

open MeasureTheory.Measure in
open scoped Pointwise in
private lemma unit_cube_rescale (h : Vec 3 → ℂ) :
    (∫ x in {x : Vec 3 | ∀ i, x i ∈
      Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}, h x) =
      normalization • ∫ y in torusCube 3,
        h (fun i => y i / (2 * Real.pi)) := by
  let s := {x : Vec 3 | ∀ i, x i ∈
    Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}
  let g : Vec 3 → ℂ := fun y => h (fun i => y i / (2 * Real.pi))
  have hR : 0 < 2 * Real.pi := by positivity
  have hcomp : (fun x : Vec 3 => g ((2 * Real.pi) • x)) = h := by
    funext x
    unfold g
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  have himage : (2 * Real.pi) • s =
      Set.pi Set.univ (fun _ => Set.Ioc (-Real.pi) Real.pi) :=
    unit_cube_image
  have hd : Module.finrank ℝ (Vec 3) = 3 := by
    simp [Vec]
  have hscale := setIntegral_comp_smul_of_pos
    (μ := (volume : Measure (Vec 3))) g s hR
  rw [hcomp, himage, ← setIntegral_congr_set cube_ae_half_open] at hscale
  simpa only [hd, inv_pow, normalization, s, g] using hscale

private lemma torus_integral (H : T3 → ℂ) :
    (∫ z : T3, H z) =
      normalization • ∫ y in torusCube 3, H (torusPoint y) := by
  rw [UnitAddTorus.integral_preimage H (fun _ => -(1 / 2 : ℝ))]
  exact unit_cube_rescale (fun x => H (fun i => ↑(x i)))

private lemma coefficient_eq_torus {f : Vec 3 → ℝ}
    {F : C(T3, ℂ)} (hF : ∀ x : Vec 3, F (torusPoint x) = (f x : ℂ))
    (k : Freq) :
    coefficient k f = UnitAddTorus.mFourierCoeff F k := by
  rw [UnitAddTorus.mFourierCoeff, torus_integral, coefficient]
  congr 1
  apply setIntegral_congr_fun cube_measurable
  intro y _
  change f y • wave (-k) y =
    UnitAddTorus.mFourier (-k) (torusPoint y) • F (torusPoint y)
  rw [torus_wave, hF, Complex.real_smul, smul_eq_mul, mul_comm]

private lemma coefficient_translate {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (k : Freq) (x : Vec 3) :
    coefficient k (fun y => f (x + y)) =
      coefficient k f * wave k x := by
  obtain ⟨F, hF⟩ := torus_lift hf.continuous hp
  let H : T3 → ℂ := fun z => UnitAddTorus.mFourier (-k) z • F z
  have hs : (∫ z : T3, H (torusPoint x + z)) = ∫ z : T3, H z :=
    integral_add_left_eq_self H (torusPoint x)
  calc
    coefficient k (fun y => f (x + y)) =
        (∫ z : T3, H (torusPoint x + z)) * wave k x := by
      rw [torus_integral, coefficient, smul_mul_assoc, ← integral_mul_const]
      congr 1
      apply setIntegral_congr_fun cube_measurable
      intro y _
      change f (x + y) • wave (-k) y =
        H (torusPoint x + torusPoint y) * wave k x
      rw [← torusPoint_add]
      unfold H
      rw [torus_wave, hF, Complex.real_smul, smul_eq_mul,
        mul_right_comm, wave_cancel, mul_comm]
    _ = coefficient k f * wave k x := by
      rw [hs, coefficient_eq_torus hF]
      rfl

private lemma coefficient_inversion {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (hs : Summable (fun k : Freq => coefficient k f))
    (x : Vec 3) :
    HasSum (fun k : Freq => coefficient k f * wave k x) (f x : ℂ) := by
  obtain ⟨F, hF⟩ := torus_lift hf.continuous hp
  have he : (fun k : Freq => coefficient k f) =
      UnitAddTorus.mFourierCoeff F :=
    funext (coefficient_eq_torus hF)
  rw [he] at hs
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (f := F) hs (torusPoint x)
  simpa only [torus_wave, hF, smul_eq_mul, coefficient_eq_torus hF] using h

end TorusFourier

private lemma mode_pack_wave {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (k : Freq) (x : Vec 3) :
    mode k (pack f x) = coefficient k f * wave k x := by
  rw [mode_pack hf.continuous, coefficient_translate hf hp]

private lemma mode_negLap {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (k : Freq) (x : Vec 3) :
    mode k (pack (negLap f) x) = freqSq k • mode k (pack f x) := by
  have he : (fun y => mode k (pack f y)) =
      (fun y => coefficient k f * wave k y) :=
    funext (mode_pack_wave hf hp k)
  rw [← negLap_linear_pack (mode k) hf, he, negLap_wave,
    mode_pack_wave hf hp]

private lemma pack_raiseOrder {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Vec 3) :
    pack (raiseOrder f) x = pack f x + pack (negLap f) x := by
  ext y
  rw [add_apply, pack_apply (smooth_raiseOrder hf).continuous,
    pack_apply hf.continuous, pack_apply (smooth_negLap hf).continuous]
  rfl

private lemma mode_raiseOrder {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (k : Freq) (x : Vec 3) :
    mode k (pack (raiseOrder f) x) =
      (1 + freqSq k) • mode k (pack f x) := by
  rw [pack_raiseOrder hf, map_add, mode_negLap hf hp, add_smul, one_smul]

private lemma mode_raiseThree {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (k : Freq) (x : Vec 3) :
    mode k (pack (raiseThree f) x) =
      ((1 + freqSq k) ^ 3) • mode k (pack f x) := by
  have hf₁ := smooth_raiseOrder hf
  have hp₁ := periodic_raiseOrder hf hp
  have hf₂ := smooth_raiseOrder hf₁
  have hp₂ := periodic_raiseOrder hf₁ hp₁
  unfold raiseThree
  rw [mode_raiseOrder hf₂ hp₂, mode_raiseOrder hf₁ hp₁,
    mode_raiseOrder hf hp, ← mul_smul, ← mul_smul]
  congr 1
  ring

private def weight (k : Freq) : ℝ :=
  (freqSq k * (1 + freqSq k) ^ 3)⁻¹

private lemma weight_nonneg (k : Freq) :
    0 ≤ weight k := by
  have h := freqSq_nonneg k
  unfold weight
  positivity

private def oneWeight (n : ℤ) : ℝ :=
  (1 + (n : ℝ) ^ 2)⁻¹

private lemma oneWeight_nonneg (n : ℤ) :
    0 ≤ oneWeight n := by
  unfold oneWeight
  positivity

private lemma oneWeight_summable :
    Summable oneWeight := by
  have hp : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  have hz := (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le oneWeight_nonneg ?_ (hz.add hp)
  intro n
  by_cases hn : n = 0
  · subst n
    simp [oneWeight]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have h := one_div_le_one_div_of_le
      (sq_pos_of_ne_zero hn') (le_add_of_nonneg_left zero_le_one)
    simpa [oneWeight, hn, Ne.symm hn, one_div] using h

private def freqTriple (k : Freq) : (ℤ × ℤ) × ℤ :=
  ((k 0, k 1), k 2)

private lemma freqTriple_injective : Function.Injective freqTriple := by
  intro k l h
  simp only [freqTriple, Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

private lemma pairWeight_summable :
    Summable (fun p : ℤ × ℤ => oneWeight p.1 * oneWeight p.2) :=
  oneWeight_summable.mul_of_nonneg oneWeight_summable
    oneWeight_nonneg oneWeight_nonneg

private lemma tripleWeight_summable :
    Summable (fun p : (ℤ × ℤ) × ℤ =>
      oneWeight p.1.1 * oneWeight p.1.2 * oneWeight p.2) :=
  pairWeight_summable.mul_of_nonneg oneWeight_summable
    (fun p => mul_nonneg (oneWeight_nonneg p.1) (oneWeight_nonneg p.2))
    oneWeight_nonneg

set_option maxHeartbeats 1000000 in
private lemma productWeight_summable :
    Summable (fun k : Freq =>
      oneWeight (k 0) * oneWeight (k 1) * oneWeight (k 2)) := by
  change Summable ((fun p : (ℤ × ℤ) × ℤ =>
    oneWeight p.1.1 * oneWeight p.1.2 * oneWeight p.2) ∘ freqTriple)
  exact tripleWeight_summable.comp_injective freqTriple_injective

private lemma weight_le_product (k : Freq) :
    weight k ≤ oneWeight (k 0) * oneWeight (k 1) * oneWeight (k 2) := by
  by_cases hk : k = 0
  · subst k
    simp [weight, freqSq, oneWeight]
  have h₀ := freqSq_ge_one hk
  have h₁ : ∀ j : Fin 3, 1 + (k j : ℝ) ^ 2 ≤ 1 + freqSq k := by
    intro j
    exact add_le_add_right (Finset.single_le_sum
      (f := fun i : Fin 3 => (k i : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) _
  have h₂ :
      (1 + (k 0 : ℝ) ^ 2) * (1 + (k 1 : ℝ) ^ 2) *
        (1 + (k 2 : ℝ) ^ 2) ≤ (1 + freqSq k) ^ 3 := by
    have hf := freqSq_pos hk
    rw [show (1 + freqSq k) ^ 3 =
      (1 + freqSq k) * (1 + freqSq k) * (1 + freqSq k) by ring]
    exact mul_le_mul
      (mul_le_mul (h₁ 0) (h₁ 1) (by positivity) (by positivity))
      (h₁ 2) (by positivity) (by positivity)
  have hf := freqSq_pos hk
  have h₃ : (1 + freqSq k) ^ 3 ≤ freqSq k * (1 + freqSq k) ^ 3 :=
    le_mul_of_one_le_left (by positivity) h₀
  unfold weight oneWeight
  rw [← mul_inv, ← mul_inv]
  simpa only [one_div] using
    one_div_le_one_div_of_le (by positivity) (h₂.trans h₃)

private lemma weight_summable :
    Summable weight := by
  apply Summable.of_nonneg_of_le weight_nonneg weight_le_product
  exact productWeight_summable

private lemma weighted_summable_aux {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : Freq → E) (hm : ∀ k, ‖m k‖ ≤ modeBound) :
    Summable (fun k : Freq => weight k • m k) := by
  refine Summable.of_norm_bounded (weight_summable.mul_right modeBound) ?_
  intro k
  change ‖weight k • m k‖ ≤ weight k * modeBound
  rw [norm_smul, Real.norm_of_nonneg (weight_nonneg k)]
  exact mul_le_mul_of_nonneg_left (hm k) (weight_nonneg k)

set_option maxHeartbeats 2000000 in
private lemma weighted_mode_summable :
    Summable (fun k : Freq => weight k • mode k) := by
  have h := weighted_summable_aux mode mode_norm_le
  exact h

private def inverseFunctional : C(Box, ℝ) →L[ℝ] ℂ :=
  ∑' k : Freq, weight k • mode k

private def realInverseFunctional : C(Box, ℝ) →L[ℝ] ℝ :=
  Complex.reCLM.comp inverseFunctional

private lemma inverseFunctional_hasSum (q : C(Box, ℝ)) :
    HasSum (fun k : Freq => weight k • mode k q) (inverseFunctional q) := by
  let L : (C(Box, ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ q
  have h := L.hasSum weighted_mode_summable.hasSum
  exact h

private lemma cancel_multiplier {k : Freq} (hk : k ≠ 0) (z : ℂ) :
    weight k • (freqSq k • (((1 + freqSq k) ^ 3) • z)) = z := by
  have h := freqSq_pos hk
  have hn : freqSq k * (1 + freqSq k) ^ 3 ≠ 0 := by positivity
  rw [← mul_smul, ← mul_smul]
  have he : weight k * freqSq k * (1 + freqSq k) ^ 3 = 1 := by
    unfold weight
    rw [mul_assoc, inv_mul_cancel₀ hn]
  rw [he, one_smul]

private lemma mode_recover {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (hm : ∫ y in torusCube 3, f y = 0)
    (k : Freq) (x : Vec 3) :
    weight k • mode k (pack (negLap (raiseThree f)) x) =
      coefficient k f * wave k x := by
  rw [mode_negLap (smooth_raiseThree hf) (periodic_raiseThree hf hp),
    mode_raiseThree hf hp, mode_pack_wave hf hp]
  by_cases hk : k = 0
  · subst k
    rw [coefficient_zero hm]
    simp
  · exact cancel_multiplier hk _

private lemma recovered_hasSum {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (hm : ∫ y in torusCube 3, f y = 0)
    (x : Vec 3) :
    HasSum (fun k : Freq => coefficient k f * wave k x)
      (inverseFunctional (pack (negLap (raiseThree f)) x)) := by
  have he :
      (fun k : Freq => weight k • mode k (pack (negLap (raiseThree f)) x)) =
        (fun k : Freq => coefficient k f * wave k x) :=
    funext (fun k => mode_recover hf hp hm k x)
  rw [← he]
  exact inverseFunctional_hasSum _

private lemma coefficient_summable {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (hm : ∫ y in torusCube 3, f y = 0) :
    Summable (fun k : Freq => coefficient k f) := by
  have hs := (recovered_hasSum hf hp hm 0).summable
  simpa [wave] using hs

private lemma inverseFunctional_recovers {f : Vec 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (hm : ∫ y in torusCube 3, f y = 0)
    (x : Vec 3) :
    inverseFunctional (pack (negLap (raiseThree f)) x) = (f x : ℂ) :=
  (recovered_hasSum hf hp hm x).unique
    (coefficient_inversion hf hp (coefficient_summable hf hp hm) x)

private def poissonSolution (g : Vec 3 → ℝ → ℝ)
    (x : Vec 3) (t : ℝ) : ℝ :=
  realInverseFunctional (pack (raiseThree (fun y => g y t)) x)

private lemma poissonSolution_smooth
    {a b : ℝ} (hab : a < b) {g : Vec 3 → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Set.univ ×ˢ Set.Icc a b)) :
    ContDiffOn ℝ ∞ (Function.uncurry (poissonSolution g))
      (Set.univ ×ˢ Set.Icc a b) := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hr := smooth_raiseThree_joint hu hg
  have hP := smooth_pack (convex_Icc a b) hu hr
  exact realInverseFunctional.contDiff.comp_contDiffOn hP

private lemma poissonSolution_periodic
    {g : Vec 3 → ℝ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ (fun x => g x t))
    (hp : IsPeriodic (fun x => g x t)) :
    IsPeriodic (fun x => poissonSolution g x t) := by
  have hP := pack_periodic (smooth_raiseThree hf).continuous
    (periodic_raiseThree hf hp)
  intro x k
  exact congrArg realInverseFunctional (hP x k)

private lemma poissonSolution_equation
    {g : Vec 3 → ℝ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ (fun x => g x t))
    (hp : IsPeriodic (fun x => g x t))
    (hm : ∫ x in torusCube 3, g x t = 0)
    (x : Vec 3) :
    negLap (fun y => poissonSolution g y t) x = g x t := by
  let f := fun y => g y t
  change negLap (fun y => realInverseFunctional (pack (raiseThree f) y)) x =
    f x
  rw [negLap_linear_pack realInverseFunctional (smooth_raiseThree hf)]
  change (inverseFunctional (pack (negLap (raiseThree f)) x)).re = f x
  rw [inverseFunctional_recovers hf hp hm]
  rfl

end

theorem exists_periodic_poisson_inv
    (a b : ℝ) (hab : a < b)
    (g : Vec 3 → ℝ → ℝ)
    (hsmooth : ContDiffOn ℝ ∞ (Function.uncurry g) (Set.univ ×ˢ Set.Icc a b))
    (hper : ∀ t ∈ Set.Icc a b, IsPeriodic (fun x => g x t))
    (hmean : ∀ t ∈ Set.Icc a b, ∫ x in torusCube 3, g x t = 0) :
    ∃ u : Vec 3 → ℝ → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry u) (Set.univ ×ˢ Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, IsPeriodic (fun x => u x t)) ∧
      (∀ x : Vec 3, ∀ t ∈ Set.Icc a b,
        - (∑ j : Fin 3, pderiv j (fun y => pderiv j (fun z => u z t) y) x) = g x t) := by
  refine ⟨poissonSolution g, poissonSolution_smooth hab hsmooth, ?_, ?_⟩
  · intro t ht
    exact poissonSolution_periodic (smooth_slice hsmooth ht) (hper t ht)
  · intro x t ht
    exact poissonSolution_equation (smooth_slice hsmooth ht)
      (hper t ht) (hmean t ht) x

end TorusGradFlow.Proofs
