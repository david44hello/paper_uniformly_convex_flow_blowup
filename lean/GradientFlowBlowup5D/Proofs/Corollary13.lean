-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import GradientFlowBlowup5D.Proofs.EnergyUniqueness
public import GradientFlowBlowup5D.Proofs.BlowupAndHigherDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Corollary 1.3 (`\label{sharp}`): The Two Dimension Thresholds

This module proves Corollary 1.3 of the paper (version 1):
- **(i)** Smooth-data energy solution on `[-1, 0]` smooth for `t < 0` whose trace at `t = 0`
  has no differentiable periodic representative exists iff `n ≥ 3`.
- **(ii)** Smooth-data energy solution on `[-1, 0]` smooth for `t < 0` and unbounded on
  `𝕋ⁿ × [-1, 0)` exists iff `n ≥ 5`.

Forward directions (`n ≥ 3` and `n ≥ 5`) are unconditional (from Theorems 1.1 and 1.2,
using continuity of the `t = 0` trace in Theorem 1.1 to rule out any differentiable `=ᵐ`
representative). Converse directions (`n ≤ 2` and `n ≤ 4`) follow from the explicit typed
hypotheses `EnergyContinuationHypothesis` (Section 5.2) and `NecasSverakRegularity`
(Nečas–Šverák 1991, Cor. to Thm 1, p. 9, parts (i) & (iii)), with `n = 1` proved explicitly
from `n = 2` by adjoining an inactive spatial coordinate with quadratic energy.
-/

@[expose] public section

open scoped ContDiff BigOperators
open MeasureTheory Set Filter Topology

namespace GradientFlowBlowup5D

namespace Proofs

/-! ### Elementary geometric and measure-theoretic helpers -/

private lemma vecNormSq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecNormSq v := by
  unfold vecNormSq vecInner
  exact Finset.sum_nonneg fun a _ => mul_self_nonneg (v a)

private lemma continuous_vecNormSq (m : ℕ) : Continuous (vecNormSq (m := m)) := by
  unfold vecNormSq vecInner
  fun_prop

private lemma continuous_vecNorm (m : ℕ) : Continuous (vecNorm (m := m)) :=
  Real.continuous_sqrt.comp (continuous_vecNormSq m)

private lemma continuous_vecInner (m : ℕ) :
    Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) => vecInner p.1 p.2) := by
  unfold vecInner
  fun_prop

private lemma continuous_frobNormSq (m n : ℕ) : Continuous (frobNormSq (m := m) (n := n)) := by
  unfold frobNormSq frobInner
  fun_prop

private lemma continuous_frobInner (m n : ℕ) :
    Continuous (fun p : Mat m n × Mat m n => frobInner p.1 p.2) := by
  unfold frobInner
  fun_prop

private lemma ae_ae_swap_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {p : α × β → Prop}
    (h : ∀ᵐ z ∂μ.prod ν, p z) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

private lemma vecNormSq_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) :
    vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext a
    have ha : v a * v a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) =>
        mul_self_nonneg (v i)).1 h a (Finset.mem_univ a)
    exact mul_self_eq_zero.1 ha
  · intro h
    subst h
    simp [vecNormSq, vecInner]

private lemma vecNormSq_sub_le_two {m : ℕ} (a b c : Fin m → ℝ) :
    vecNormSq (a - c) ≤ 2 * vecNormSq (a - b) + 2 * vecNormSq (b - c) := by
  have h : ∀ i : Fin m, (a i - c i) * (a i - c i) ≤
      2 * ((a i - b i) * (a i - b i)) + 2 * ((b i - c i) * (b i - c i)) := fun i => by
    nlinarith [sq_nonneg ((a i - b i) - (b i - c i))]
  calc vecNormSq (a - c)
      = ∑ i : Fin m, (a i - c i) * (a i - c i) := rfl
    _ ≤ ∑ i : Fin m, (2 * ((a i - b i) * (a i - b i)) + 2 * ((b i - c i) * (b i - c i))) :=
        Finset.sum_le_sum fun i _ => h i
    _ = 2 * vecNormSq (a - b) + 2 * vecNormSq (b - c) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

private lemma vecNormSq_sub_le_two_zero {m : ℕ} (a c : Fin m → ℝ) :
    vecNormSq (a - c) ≤ 2 * vecNormSq a + 2 * vecNormSq c := by
  have h := vecNormSq_sub_le_two a 0 c
  simp only [sub_zero, zero_sub] at h
  have hneg : vecNormSq (-c) = vecNormSq c := by
    unfold vecNormSq vecInner
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  linarith

private lemma vecNormSq_sub_comm {m : ℕ} (a b : Fin m → ℝ) :
    vecNormSq (a - b) = vecNormSq (b - a) := by
  unfold vecNormSq vecInner
  refine Finset.sum_congr rfl fun i _ => ?_
  change (a i - b i) * (a i - b i) = (b i - a i) * (b i - a i)
  ring

private lemma openCube_subset_torusCell (n : ℕ) :
    Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-Real.pi) Real.pi) ⊆ torusCell n :=
  fun _ hx i _ => Set.Ioo_subset_Ioc_self (hx i (Set.mem_univ i))

private lemma isOpen_openCube (n : ℕ) :
    IsOpen (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-Real.pi) Real.pi)) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

private lemma torusCell_subset_closedCube (n : ℕ) :
    torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
  fun _ hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))

private lemma isCompact_closedCube (n : ℕ) :
    IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi)) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma volume_torusCell_lt_top (n : ℕ) :
    volume (torusCell n) < ⊤ :=
  lt_of_le_of_lt (measure_mono (torusCell_subset_closedCube n))
    (isCompact_closedCube n).measure_lt_top

private lemma exists_shift_to_closedCube {n : ℕ} (x : Fin n → ℝ) :
    ∃ k : Fin n → ℤ,
      (fun i => x i + 2 * Real.pi * (k i : ℝ)) ∈
        Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨fun i => -⌊(x i + Real.pi) / (2 * Real.pi)⌋, fun i _ => ?_⟩
  set m : ℤ := ⌊(x i + Real.pi) / (2 * Real.pi)⌋
  have h1 : (m : ℝ) ≤ (x i + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have h2 : (x i + Real.pi) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' : (m : ℝ) * (2 * Real.pi) ≤ x i + Real.pi := (le_div_iff₀ hpi).1 h1
  have h2' : x i + Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi).1 h2
  push_cast
  constructor <;> linarith

/-- If `u(·, 0)` is continuous on `ℝⁿ` and not differentiable at `0`, then NO `=ᵐ`
representative of `u(·, 0)` on `𝕋ⁿ` is differentiable on `ℝⁿ`. -/
theorem no_diff_rep_of_continuous_not_diff_at_zero {m n : ℕ}
    {u0 : (Fin n → ℝ) → (Fin m → ℝ)}
    (hcont : Continuous u0)
    (hnd : ¬ DifferentiableAt ℝ u0 0) :
    ¬ ∃ v : (Fin n → ℝ) → (Fin m → ℝ),
      (v =ᵐ[volume.restrict (torusCell n)] u0) ∧ Differentiable ℝ v := by
  rintro ⟨v, hae, hdiff⟩
  let U : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n => Set.Ioo (-Real.pi) Real.pi
  have hU_open : IsOpen U := isOpen_openCube n
  have haeU : v =ᵐ[volume.restrict U] u0 :=
    ae_restrict_of_ae_restrict_of_subset (openCube_subset_torusCell n) hae
  have heqU : Set.EqOn v u0 U :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq haeU hU_open
      hdiff.continuous.continuousOn hcont.continuousOn
  have h0U : (0 : Fin n → ℝ) ∈ U := fun _ _ => ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩
  have hev : v =ᶠ[nhds (0 : Fin n → ℝ)] u0 :=
    Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU_open.mem_nhds h0U, heqU⟩
  exact hnd ((hdiff 0).congr_of_eventuallyEq hev.symm)

/-! ### Restriction of energy solutions from `[-1, 1]` to `[-1, 0]` -/

private lemma isEnergySolution_of_on_neg_one_one {m n : ℕ} {F : Mat m n → ℝ}
    {u₀ : (Fin n → ℝ) → (Fin m → ℝ)} {u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)}
    (h : IsEnergySolutionOn m n F (-1) 1 u₀ u) :
    IsEnergySolution m n F u₀ u := by
  obtain ⟨Du, hper_u, hper_Du, hu_L2, hu_cont, hu_meas, hu_int, hDu_meas, hDu_int,
    hdist_grad, hinit, hpde⟩ := h
  have hIcc : Set.Icc (-1 : ℝ) 0 ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨ht.1, ht.2.trans zero_le_one⟩
  have hIoo : Set.Ioo (-1 : ℝ) 0 ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun t ht => ⟨ht.1, ht.2.trans zero_lt_one⟩
  have hprod : torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆ torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    Set.prod_mono Subset.rfl hIoo
  refine ⟨Du,
    fun t ht => hper_u t (hIcc ht),
    fun t ht => hper_Du t (hIcc ht),
    fun t ht => hu_L2 t (hIcc ht),
    fun t ht ε hε => by
      obtain ⟨δ, hδ, hclose⟩ := hu_cont t (hIcc ht) ε hε
      exact ⟨δ, hδ, fun s hs hst => hclose s (hIcc hs) hst⟩,
    hu_meas.mono_measure (Measure.restrict_mono hprod le_rfl),
    hu_int.mono_set hprod,
    hDu_meas.mono_measure (Measure.restrict_mono hprod le_rfl),
    hDu_int.mono_set hprod,
    ae_restrict_of_ae_restrict_of_subset hIoo hdist_grad,
    hinit,
    fun φ hφ_sm hφ_per ⟨a, b, ha, hab, hb, hsupp⟩ => ?_⟩
  have hpde1 := hpde φ hφ_sm hφ_per ⟨a, b, ha, hab, hb.trans zero_lt_one, hsupp⟩
  have hderiv_zero : ∀ p ∈ (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1) \ (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0),
      vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) = 0 := by
    rintro ⟨x, t⟩ ⟨⟨hx, ht1⟩, ht0⟩
    have ht_ge : 0 ≤ t := by
      by_contra hlt
      exact ht0 ⟨hx, ht1.1, lt_of_not_ge hlt⟩
    have hnb : Set.Ioi b ∈ nhds t := isOpen_Ioi.mem_nhds (lt_of_lt_of_le hb ht_ge)
    have hzero : (fun s => φ (x, s)) =ᶠ[nhds t] (fun _ => (0 : Fin m → ℝ)) :=
      Filter.eventually_of_mem hnb fun s hs => hsupp x s (fun hmem => not_lt_of_ge hmem.2 hs)
    rw [hzero.deriv_eq, deriv_const]
    simp [vecInner]
  have hgrad_zero : ∀ p ∈ (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1) \ (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0),
      frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) = 0 := by
    rintro ⟨x, t⟩ ⟨⟨hx, ht1⟩, ht0⟩
    have ht_ge : 0 ≤ t := by
      by_contra hlt
      exact ht0 ⟨hx, ht1.1, lt_of_not_ge hlt⟩
    have ht_not : t ∉ Set.Icc a b := fun hmem => not_lt_of_ge ht_ge (lt_of_le_of_lt hmem.2 hb)
    have hfun : (fun y => φ (y, t)) = (fun _ => (0 : Fin m → ℝ)) := funext fun y => hsupp y t ht_not
    have hsg : spatialGradAt (fun y => φ (y, t)) x = 0 := by
      funext k j
      change fderiv ℝ (fun y => φ (y, t) k) x (Pi.single j 1) = 0
      have hfk : (fun y => φ (y, t) k) = fun _ => (0 : ℝ) := funext fun y => congrFun (congrFun hfun y) k
      rw [hfk]
      simp
    rw [hsg]
    simp [frobInner]
  have hms : NullMeasurableSet (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1) volume :=
    (MeasurableSet.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
      measurableSet_Ioo).nullMeasurableSet
  have hL : ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
      vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
      ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1,
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) :=
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hms hprod
      (Filter.Eventually.of_forall hderiv_zero)).symm
  have hR : ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
      frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) =
      ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1,
        frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) :=
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hms hprod
      (Filter.Eventually.of_forall hgrad_zero)).symm
  rw [hL, hR, hpde1]

/-! ### Continuous interior representative agrees pointwise and at `t = 0` -/

private lemma continuousOn_ae_eq_spacetime {m n : ℕ}
    {v u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)}
    (hv_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0))
    (hu_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0))
    (hv_per : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, IsPeriodic2Pi n (fun x => v x t))
    (hu_per : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, IsPeriodic2Pi n (fun x => u x t))
    (hae : (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2)
      =ᵐ[volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)]
      (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)) :
    ∀ (x : Fin n → ℝ), ∀ t ∈ Set.Ioo (-1 : ℝ) 0, v x t = u x t := by
  let U : Set ((Fin n → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ : Fin n => Set.Ioo (-Real.pi) Real.pi) ×ˢ Set.Ioo (-1 : ℝ) 0
  have hU_open : IsOpen U := (isOpen_openCube n).prod isOpen_Ioo
  have hU_sub : U ⊆ torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0 :=
    Set.prod_mono (openCube_subset_torusCell n) Subset.rfl
  have hU_sub' : U ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 :=
    Set.prod_mono (Set.subset_univ _) Subset.rfl
  have heqU : Set.EqOn (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2)
      (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2) U :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset hU_sub hae) hU_open
      (hv_cont.mono hU_sub') (hu_cont.mono hU_sub')
  have hclosed : ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
      ∀ x ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi), v x t = u x t := by
    intro t ht
    have hv_t : Continuous (fun x => v x t) :=
      continuousOn_univ.1 <|
        hv_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x _ => ⟨Set.mem_univ _, ht⟩)
    have hu_t : Continuous (fun x => u x t) :=
      continuousOn_univ.1 <|
        hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x _ => ⟨Set.mem_univ _, ht⟩)
    have heq_open : Set.EqOn (fun x => v x t) (fun x => u x t)
        (Set.pi Set.univ fun _ : Fin n => Set.Ioo (-Real.pi) Real.pi) :=
      fun x hx => heqU (show (x, t) ∈ U from ⟨hx, ht⟩)
    have hcl_eq : closure (Set.pi Set.univ fun _ : Fin n => Set.Ioo (-Real.pi) Real.pi) =
        Set.pi Set.univ fun _ : Fin n => Set.Icc (-Real.pi) Real.pi := by
      rw [closure_pi_set]
      ext y
      simp only [Set.mem_univ_pi, closure_Ioo (neg_lt_self Real.pi_pos).ne]
    rw [← hcl_eq]
    exact heq_open.closure hv_t hu_t
  intro x t ht
  obtain ⟨k, hk⟩ := exists_shift_to_closedCube x
  have h1 : v (fun i => x i + 2 * Real.pi * (k i : ℝ)) t = v x t := hv_per t ht x k
  have h2 : u (fun i => x i + 2 * Real.pi * (k i : ℝ)) t = u x t := hu_per t ht x k
  rw [← h1, ← h2]
  exact hclosed t ht _ hk

private lemma trace_zero_ae_eq_of_continuous_rep {m n : ℕ} {F : Mat m n → ℝ}
    {u₀ : (Fin n → ℝ) → (Fin m → ℝ)} {u v : (Fin n → ℝ) → ℝ → (Fin m → ℝ)}
    (hu : IsEnergySolutionOn m n F (-1) 1 u₀ u)
    (hv_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
    (hae : (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2)
      =ᵐ[volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1)]
      (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)) :
    (fun x => v x 0) =ᵐ[volume.restrict (torusCell n)] (fun x => u x 0) := by
  obtain ⟨_, _, _, hu_L2, hu_cont, _, _, _, _, _, _, _⟩ := hu
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hv0_cont : Continuous (fun x => v x 0) :=
    continuousOn_univ.1 <|
      hv_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨Set.mem_univ _, by norm_num, by norm_num⟩)
  have hmeas_diff : AEStronglyMeasurable (fun x => vecNormSq (v x 0 - u x 0))
      (volume.restrict (torusCell n)) :=
    (continuous_vecNormSq m).comp_aestronglyMeasurable
      (hv0_cont.aestronglyMeasurable.sub (hu_L2 0 h0_mem).1)
  have hint_v0 : IntegrableOn (fun x => vecNormSq (v x 0)) (torusCell n) volume := by
    have hsq_cont : Continuous (fun x => vecNormSq (v x 0)) :=
      (continuous_vecNormSq m).comp hv0_cont
    exact (hsq_cont.continuousOn.integrableOn_compact (isCompact_closedCube n)).mono_set
      (torusCell_subset_closedCube n)
  have hint_diff : IntegrableOn (fun x => vecNormSq (v x 0 - u x 0)) (torusCell n) volume := by
    refine Integrable.mono' ((hint_v0.const_mul 2).add ((hu_L2 0 h0_mem).2.const_mul 2))
      hmeas_diff (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    exact vecNormSq_sub_le_two_zero (v x 0) (u x 0)
  have hint_zero : ∫ x in torusCell n, vecNormSq (v x 0 - u x 0) = 0 := by
    apply le_antisymm _ (integral_nonneg fun x => vecNormSq_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hu_cont 0 h0_mem (ε / 4) (by linarith)
    let K : Set ((Fin n → ℝ) × ℝ) :=
      (Set.pi Set.univ fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    have hK_comp : IsCompact K := (isCompact_closedCube n).prod isCompact_Icc
    have hK_sub : K ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
      fun p hp => ⟨Set.mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hv_unif : UniformContinuousOn (fun p : (Fin n → ℝ) × ℝ => vecNormSq (v p.1 p.2 - v p.1 0)) K := by
      have hcont_d : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => vecNormSq (v p.1 p.2 - v p.1 0)) K := by
        have h1 : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2) K := hv_cont.mono hK_sub
        have h2 : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => v p.1 0) K :=
          hv0_cont.continuousOn.comp continuous_fst.continuousOn (fun _ _ => Set.mem_univ _)
        exact (continuous_vecNormSq m).continuousOn.comp (h1.sub h2) (fun _ _ => Set.mem_univ _)
      exact hK_comp.uniformContinuousOn_of_continuous hcont_d
    set η : ℝ := ε / (4 * ((volume (torusCell n)).toReal + 1))
    have hη_pos : 0 < η := by positivity
    rw [Metric.uniformContinuousOn_iff] at hv_unif
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hv_unif η hη_pos
    set δ : ℝ := min (min δ₁ δ₂) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by norm_num)
    have hprod_eq : (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1)) =
        (volume.restrict (torusCell n)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hprod_eq] at hae
    have hae_swap : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        (fun x => v x t) =ᵐ[volume.restrict (torusCell n)] (fun x => u x t) :=
      ae_ae_swap_of_ae_prod hae
    have hsub_δ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-1 : ℝ) 1 := by
      intro t ht
      have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hae_δ : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-δ) δ)),
        (fun x => v x t) =ᵐ[volume.restrict (torusCell n)] (fun x => u x t) :=
      ae_restrict_of_ae_restrict_of_subset hsub_δ hae_swap
    have hne : (volume.restrict (Set.Ioo (-δ) δ)) ≠ 0 := by
      intro h0
      have hpos : 0 < volume (Set.Ioo (-δ) δ) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.2 (by linarith)
      have := congrArg (fun μ : Measure ℝ => μ Set.univ) h0
      simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at this
      exact hpos.ne' this
    have : NeZero (volume.restrict (Set.Ioo (-δ) δ)) := ⟨hne⟩
    have hae_mem : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-δ) δ)),
        t ∈ Set.Ioo (-δ) δ ∧ (fun x => v x t) =ᵐ[volume.restrict (torusCell n)] (fun x => u x t) :=
      (ae_restrict_mem measurableSet_Ioo).and hae_δ
    obtain ⟨t, ht_mem, ht_ae⟩ := hae_mem.exists
    have ht_abs : |t| < δ := abs_lt.2 ht_mem
    have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(hsub_δ ht_mem).1], by linarith [(hsub_δ ht_mem).2]⟩
    have ht_half : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
      exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    have h_u_bound : ∫ x in torusCell n, vecNormSq (u x t - u x 0) < ε / 4 := by
      have hlt : |t - 0| < δ₁ := by
        simpa using lt_of_lt_of_le ht_abs ((min_le_left _ _).trans (min_le_left _ _))
      exact hδ₁ t ht_Icc hlt
    have h_v_pointwise : ∀ x ∈ torusCell n, vecNormSq (v x 0 - v x t) ≤ η := by
      intro x hx
      have hxK1 : (x, t) ∈ K := ⟨torusCell_subset_closedCube n hx, ht_half⟩
      have hxK0 : (x, (0 : ℝ)) ∈ K := ⟨torusCell_subset_closedCube n hx, by norm_num, by norm_num⟩
      have hdist : dist (x, t) (x, (0 : ℝ)) < δ₂ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg t)]
        exact lt_of_lt_of_le ht_abs ((min_le_left _ _).trans (min_le_right _ _))
      have hcl := hδ₂ (x, t) hxK1 (x, 0) hxK0 hdist
      simp only [sub_self, vecNormSq, vecInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        Real.dist_eq, sub_zero] at hcl
      rw [vecNormSq_sub_comm]
      exact (le_abs_self _).trans hcl.le
    have hbound_ae : (fun x => vecNormSq (v x 0 - u x 0)) ≤ᵐ[volume.restrict (torusCell n)]
        (fun x => 2 * η + 2 * vecNormSq (u x t - u x 0)) := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc), ht_ae]
        with x hx hvt
      have htri := vecNormSq_sub_le_two (v x 0) (v x t) (u x 0)
      have hvx := h_v_pointwise x hx
      change v x t = u x t at hvt
      rw [hvt] at htri hvx
      linarith
    have hint_u_diff : IntegrableOn (fun x => vecNormSq (u x t - u x 0)) (torusCell n) volume := by
      have hm : AEStronglyMeasurable (fun x => vecNormSq (u x t - u x 0))
          (volume.restrict (torusCell n)) :=
        (continuous_vecNormSq m).comp_aestronglyMeasurable
          ((hu_L2 t ht_Icc).1.sub (hu_L2 0 h0_mem).1)
      refine Integrable.mono' (((hu_L2 t ht_Icc).2.const_mul 2).add ((hu_L2 0 h0_mem).2.const_mul 2))
        hm (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
      exact vecNormSq_sub_le_two_zero (u x t) (u x 0)
    have hint_rhs : IntegrableOn (fun x => 2 * η + 2 * vecNormSq (u x t - u x 0))
        (torusCell n) volume :=
      (integrableOn_const (hs := (volume_torusCell_lt_top n).ne)).add (hint_u_diff.const_mul 2)
    have hle : ∫ x in torusCell n, vecNormSq (v x 0 - u x 0) ≤
        ∫ x in torusCell n, (2 * η + 2 * vecNormSq (u x t - u x 0)) :=
      integral_mono_ae hint_diff hint_rhs hbound_ae
    have hadd_eq : ∫ x in torusCell n, (2 * η + 2 * vecNormSq (u x t - u x 0)) =
        (volume (torusCell n)).toReal * (2 * η) +
          2 * ∫ x in torusCell n, vecNormSq (u x t - u x 0) := by
      rw [integral_add (integrableOn_const (hs := (volume_torusCell_lt_top n).ne))
        (hint_u_diff.const_mul 2), setIntegral_const, smul_eq_mul, integral_const_mul]
      rfl
    rw [hadd_eq] at hle
    have hterm1 : (volume (torusCell n)).toReal * (2 * η) ≤ ε / 2 := by
      have hpos_den : 0 < (volume (torusCell n)).toReal + 1 := by
        have := ENNReal.toReal_nonneg (a := volume (torusCell n))
        linarith
      have hle_den : (volume (torusCell n)).toReal ≤ (volume (torusCell n)).toReal + 1 := by linarith
      calc (volume (torusCell n)).toReal * (2 * η)
          = (volume (torusCell n)).toReal * (2 * (ε / (4 * ((volume (torusCell n)).toReal + 1)))) := rfl
        _ = (ε / 2) * ((volume (torusCell n)).toReal / ((volume (torusCell n)).toReal + 1)) := by
            field_simp; ring
        _ ≤ (ε / 2) * 1 := by
            gcongr
            exact (div_le_one hpos_den).2 hle_den
        _ = ε / 2 := mul_one _
    linarith
  have hae_zero : (fun x => vecNormSq (v x 0 - u x 0)) =ᵐ[volume.restrict (torusCell n)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _)
      hint_diff).1 hint_zero
  filter_upwards [hae_zero] with x hx
  exact sub_eq_zero.1 ((vecNormSq_eq_zero_iff _).1 hx)

/-! ### Converse directions for `2 ≤ n ≤ 4` (boundedness) and `n = 2` (smooth trace) -/

private lemma bounded_of_dim_two_to_four {m n : ℕ} {lam Lam : ℝ} {F : Mat m n → ℝ}
    {u₀ : (Fin n → ℝ) → (Fin m → ℝ)} {u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)}
    (hm : 1 ≤ m) (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (hCont : EnergyContinuationHypothesis) (hNS : NecasSverakRegularity)
    (hF : IsUniformlyConvexDensity m n F lam Lam)
    (hu : IsEnergySolution m n F u₀ u)
    (hu_sm : ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
      (Set.univ ×ˢ Set.Ico (-1 : ℝ) 0)) :
    ∃ M : ℝ, ∀ x : Fin n → ℝ, ∀ t ∈ Set.Ico (-1 : ℝ) 0, vecNorm (u x t) ≤ M := by
  obtain ⟨uExt, huExt⟩ := hCont m n lam Lam F u₀ u hm (by omega) hF hu
  have huExt_rest : IsEnergySolution m n F u₀ uExt := isEnergySolution_of_on_neg_one_one huExt
  have huniq : ∀ t ∈ Set.Icc (-1 : ℝ) 0,
      ∫ x in torusCell n, vecNormSq (uExt x t - u x t) = 0 :=
    energy_solution_unique hF huExt_rest hu
  obtain ⟨v, hv_cont, hv_per, hv_ae⟩ := hNS.1 m n lam Lam F u₀ uExt hm hn2 hn4 hF huExt
  have hprod_sub : torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆ torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    Set.prod_mono Subset.rfl fun t ht => ⟨ht.1, ht.2.trans zero_lt_one⟩
  have hv_ae0 : (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2)
      =ᵐ[volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)]
      (fun p : (Fin n → ℝ) × ℝ => uExt p.1 p.2) :=
    ae_restrict_of_ae_restrict_of_subset hprod_sub hv_ae
  have huExt_ae_u : (fun p : (Fin n → ℝ) × ℝ => uExt p.1 p.2)
      =ᵐ[volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)]
      (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2) := by
    obtain ⟨_, _, _, _, _, huE_meas, huE_int, _, _, _, _, _⟩ := huExt_rest
    obtain ⟨_, _, _, _, _, hu_meas, hu_int, _, _, _, _, _⟩ := hu
    have hdiff_meas : AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => vecNormSq (uExt p.1 p.2 - u p.1 p.2))
        (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) :=
      (continuous_vecNormSq m).comp_aestronglyMeasurable (huE_meas.sub hu_meas)
    have hdiff_int : IntegrableOn (fun p : (Fin n → ℝ) × ℝ => vecNormSq (uExt p.1 p.2 - u p.1 p.2))
        (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
      refine Integrable.mono' ((huE_int.const_mul 2).add (hu_int.const_mul 2)) hdiff_meas
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
      exact vecNormSq_sub_le_two_zero (uExt p.1 p.2) (u p.1 p.2)
    have hint_zero : ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
        vecNormSq (uExt p.1 p.2 - u p.1 p.2) = 0 := by
      have hdiff_prod : Integrable (fun p : (Fin n → ℝ) × ℝ => vecNormSq (uExt p.1 p.2 - u p.1 p.2))
          ((volume.restrict (torusCell n)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 0))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hdiff_int
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hdiff_prod]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact huniq t ⟨ht.1.le, ht.2.le⟩
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _) hdiff_int).1 hint_zero
    filter_upwards [hae_zero] with p hp
    exact sub_eq_zero.1 ((vecNormSq_eq_zero_iff _).1 hp)
  have hv_ae_u : (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2)
      =ᵐ[volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)]
      (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2) := hv_ae0.trans huExt_ae_u
  obtain ⟨_, hper_u, _, _, _, _, _, _, _, _, _, _⟩ := hu
  have hv_eq_u : ∀ x, ∀ t ∈ Set.Ioo (-1 : ℝ) 0, v x t = u x t :=
    continuousOn_ae_eq_spacetime
      (hv_cont.mono (Set.prod_mono Subset.rfl fun t ht => ⟨ht.1, ht.2.trans zero_lt_one⟩))
      (hu_sm.continuousOn.mono (Set.prod_mono Subset.rfl fun t ht => ⟨ht.1.le, ht.2⟩))
      (fun t ht => hv_per t ⟨ht.1, ht.2.trans zero_lt_one⟩)
      (fun t ht => hper_u t ⟨ht.1.le, ht.2.le⟩)
      hv_ae_u
  let K₁ : Set ((Fin n → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) ×ˢ Set.Icc (-1 : ℝ) (-(1 / 2))
  have hK₁_comp : IsCompact K₁ := (isCompact_closedCube n).prod isCompact_Icc
  have hK₁_sub : K₁ ⊆ Set.univ ×ˢ Set.Ico (-1 : ℝ) 0 :=
    fun p hp => ⟨Set.mem_univ _, hp.2.1, by linarith [hp.2.2]⟩
  obtain ⟨M₁, hM₁⟩ := (hK₁_comp.image_of_continuousOn
    ((continuous_vecNorm m).continuousOn.comp (hu_sm.continuousOn.mono hK₁_sub)
      (fun _ _ => Set.mem_univ _))).bddAbove
  let K₂ : Set ((Fin n → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) ×ˢ Set.Icc (-(1 / 2 : ℝ)) 0
  have hK₂_comp : IsCompact K₂ := (isCompact_closedCube n).prod isCompact_Icc
  have hK₂_sub : K₂ ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    fun p hp => ⟨Set.mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨M₂, hM₂⟩ := (hK₂_comp.image_of_continuousOn
    ((continuous_vecNorm m).continuousOn.comp (hv_cont.mono hK₂_sub)
      (fun _ _ => Set.mem_univ _))).bddAbove
  refine ⟨max M₁ M₂, fun x t ht => ?_⟩
  obtain ⟨k, hk⟩ := exists_shift_to_closedCube x
  have hper_eq : u (fun i => x i + 2 * Real.pi * (k i : ℝ)) t = u x t :=
    hper_u t ⟨ht.1, ht.2.le⟩ x k
  rw [← hper_eq]
  by_cases hle : t ≤ -(1 / 2 : ℝ)
  · exact le_trans (hM₁ ⟨(_, t), ⟨hk, ht.1, hle⟩, rfl⟩) (le_max_left M₁ M₂)
  · push Not at hle
    have ht_oo : t ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith, ht.2⟩
    rw [← hv_eq_u _ t ht_oo]
    exact le_trans (hM₂ ⟨(_, t), ⟨hk, hle.le, ht.2.le⟩, rfl⟩) (le_max_right M₁ M₂)

private lemma diff_trace_of_dim_two {m : ℕ} {lam Lam : ℝ} {F : Mat m 2 → ℝ}
    {u₀ : (Fin 2 → ℝ) → (Fin m → ℝ)} {u : (Fin 2 → ℝ) → ℝ → (Fin m → ℝ)}
    (hm : 1 ≤ m) (hCont : EnergyContinuationHypothesis) (hNS : NecasSverakRegularity)
    (hF : IsUniformlyConvexDensity m 2 F lam Lam)
    (hu : IsEnergySolution m 2 F u₀ u) :
    ∃ v : (Fin 2 → ℝ) → (Fin m → ℝ),
      IsPeriodic2Pi 2 v ∧ Differentiable ℝ v ∧
      (v =ᵐ[volume.restrict (torusCell 2)] fun x => u x 0) := by
  obtain ⟨uExt, huExt⟩ := hCont m 2 lam Lam F u₀ u hm (by omega) hF hu
  have huExt_rest : IsEnergySolution m 2 F u₀ uExt := isEnergySolution_of_on_neg_one_one huExt
  have huniq0 : ∫ x in torusCell 2, vecNormSq (uExt x 0 - u x 0) = 0 :=
    energy_solution_unique hF huExt_rest hu 0 ⟨by norm_num, le_refl 0⟩
  have huE_ae_u0 : (fun x => uExt x 0) =ᵐ[volume.restrict (torusCell 2)] (fun x => u x 0) := by
    obtain ⟨_, _, _, huE_L2, _, _, _, _, _, _, _, _⟩ := huExt
    obtain ⟨_, _, _, hu_L2, _, _, _, _, _, _, _, _⟩ := hu
    have h01 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h00 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_refl 0⟩
    have hm : AEStronglyMeasurable (fun x => vecNormSq (uExt x 0 - u x 0))
        (volume.restrict (torusCell 2)) :=
      (continuous_vecNormSq m).comp_aestronglyMeasurable
        ((huE_L2 0 h01).1.sub (hu_L2 0 h00).1)
    have hint : IntegrableOn (fun x => vecNormSq (uExt x 0 - u x 0)) (torusCell 2) volume := by
      refine Integrable.mono' (((huE_L2 0 h01).2.const_mul 2).add ((hu_L2 0 h00).2.const_mul 2))
        hm (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
      exact vecNormSq_sub_le_two_zero (uExt x 0) (u x 0)
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _) hint).1 huniq0
    filter_upwards [hz] with x hx
    exact sub_eq_zero.1 ((vecNormSq_eq_zero_iff _).1 hx)
  obtain ⟨v, hv_sm, hv_per, hv_ae⟩ := hNS.2 m lam Lam F u₀ uExt hm hF huExt
  have hv0_ae_uE : (fun x => v x 0) =ᵐ[volume.restrict (torusCell 2)] (fun x => uExt x 0) :=
    trace_zero_ae_eq_of_continuous_rep huExt hv_sm.continuousOn hv_ae
  refine ⟨fun x => v x 0, hv_per 0 ⟨by norm_num, by norm_num⟩, ?_, hv0_ae_uE.trans huE_ae_u0⟩
  intro x
  have hopen : IsOpen (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 : Set ((Fin 2 → ℝ) × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hmem : (x, (0 : ℝ)) ∈ (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 : Set ((Fin 2 → ℝ) × ℝ)) :=
    ⟨Set.mem_univ _, by norm_num, by norm_num⟩
  have hdiff_pt : DifferentiableAt ℝ (fun p : (Fin 2 → ℝ) × ℝ => v p.1 p.2) (x, 0) :=
    (hv_sm.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  exact hdiff_pt.comp x (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))

/-! ### Exact `n = 1 → n = 2` reduction by adjoining an inactive spatial variable -/

private noncomputable def liftDensity1To2 {m : ℕ} (F : Mat m 1 → ℝ) : Mat m 2 → ℝ :=
  fun P => F (fun a _ => P a 0) + (1 / 2 : ℝ) * ∑ a : Fin m, (P a 1) ^ 2

private noncomputable def projMat2To1 (m : ℕ) : Mat m 2 →L[ℝ] Mat m 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P a _ => P a 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def projEntry2 (m : ℕ) (a : Fin m) (j : Fin 2) : Mat m 2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => P a j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma liftDensity1To2_uniformly_convex {m : ℕ} {lam Lam : ℝ} {F : Mat m 1 → ℝ}
    (hF : IsUniformlyConvexDensity m 1 F lam Lam) :
    IsUniformlyConvexDensity m 2 (liftDensity1To2 F) (min lam 1) (max Lam 1) := by
  obtain ⟨hlam, hle, hF_sm, hF_hess⟩ := hF
  have hq_sm : ContDiff ℝ ∞ (fun P : Mat m 2 => (1 / 2 : ℝ) * ∑ a : Fin m, (P a 1) ^ 2) :=
    contDiff_const.mul (ContDiff.sum fun a _ => (projEntry2 m a 1).contDiff.pow 2)
  have hL_sm : ContDiff ℝ ∞ (liftDensity1To2 F) :=
    (hF_sm.comp (projMat2To1 m).contDiff).add hq_sm
  refine ⟨lt_min hlam zero_lt_one, le_trans (min_le_left _ _) (hle.trans (le_max_left _ _)),
    hL_sm, fun P V => ?_⟩
  have h1 : iteratedFDeriv ℝ 2 (fun Q : Mat m 2 => F (projMat2To1 m Q)) P ![V, V] =
      iteratedFDeriv ℝ 2 F (projMat2To1 m P) ![projMat2To1 m V, projMat2To1 m V] := by
    have hc := ContinuousLinearMap.iteratedFDeriv_comp_right (projMat2To1 m) hF_sm P
      (i := 2) (by simp)
    change iteratedFDeriv ℝ 2 (F ∘ projMat2To1 m) P ![V, V] = _
    rw [hc]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i; fin_cases i <;> rfl
  have h2 : iteratedFDeriv ℝ 2 (fun Q : Mat m 2 => (1 / 2 : ℝ) * ∑ a : Fin m, (Q a 1) ^ 2)
      P ![V, V] = ∑ a : Fin m, (V a 1) * (V a 1) := by
    let g : Mat m 2 → ℝ := fun Q => (1 / 2 : ℝ) * ∑ a : Fin m, (Q a 1) ^ 2
    have hfd1 : ∀ Q : Mat m 2,
        HasFDerivAt g (∑ a : Fin m, (Q a 1) • projEntry2 m a 1) Q := by
      intro Q
      have hterm : ∀ a : Fin m, HasFDerivAt (fun X : Mat m 2 => (X a 1) ^ 2)
          ((2 * Q a 1) • projEntry2 m a 1) Q := by
        intro a
        have hp := (projEntry2 m a 1).hasFDerivAt (x := Q) |>.pow 2
        simpa [projEntry2, pow_one, mul_comm, mul_assoc] using hp
      have hcm := (HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => hterm a).const_mul (1 / 2 : ℝ)
      convert hcm using 1
      ext X
      simp [projEntry2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hfg : fderiv ℝ g = fun Q => ∑ a : Fin m, (Q a 1) • projEntry2 m a 1 :=
      funext fun Q => (hfd1 Q).fderiv
    have hlin : IsLinearMap ℝ (fderiv ℝ g) := by
      rw [hfg]
      exact
        { map_add := fun X Y => by ext W; simp [projEntry2, Finset.sum_add_distrib, add_mul]
          map_smul := fun c X => by ext W; simp [projEntry2, Finset.mul_sum, mul_assoc] }
    let L : Mat m 2 →L[ℝ] (Mat m 2 →L[ℝ] ℝ) := (hlin.mk' (fderiv ℝ g)).toContinuousLinearMap
    have hL_eq : fderiv ℝ g = fun Q => L Q := rfl
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
    have hfd2 : fderiv ℝ (fderiv ℝ g) P = L := by
      rw [hL_eq]
      exact L.hasFDerivAt.fderiv
    rw [hfd2]
    change fderiv ℝ g V V = ∑ a : Fin m, V a 1 * V a 1
    rw [hfg]
    simp [projEntry2]
  have hadd : iteratedFDeriv ℝ 2 (liftDensity1To2 F) P ![V, V] =
      iteratedFDeriv ℝ 2 F (projMat2To1 m P) ![projMat2To1 m V, projMat2To1 m V] +
        ∑ a : Fin m, (V a 1) * (V a 1) := by
    have hsum := iteratedFDeriv_add_apply (i := 2) (x := P) (f := fun Q => F (projMat2To1 m Q))
      (g := fun Q => (1 / 2 : ℝ) * ∑ a : Fin m, (Q a 1) ^ 2)
      ((hF_sm.comp (projMat2To1 m).contDiff).contDiffAt.of_le (by simp))
      (hq_sm.contDiffAt.of_le (by simp))
    have hsum' := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Mat m 2) ℝ =>
      M ![V, V]) hsum
    simp only [add_apply] at hsum'
    have hf_eq : liftDensity1To2 F = (fun Q => F (projMat2To1 m Q)) +
        (fun Q => (1 / 2 : ℝ) * ∑ a : Fin m, (Q a 1) ^ 2) := funext fun _ => rfl
    rw [hf_eq, hsum', h1, h2]
  have hfrob : frobNormSq V = frobNormSq (projMat2To1 m V) + ∑ a : Fin m, V a 1 * V a 1 := by
    simp only [frobNormSq, frobInner, Fin.sum_univ_two, Fin.sum_univ_one, projMat2To1]
    rw [Finset.sum_add_distrib]
    rfl
  have hF_b := hF_hess (projMat2To1 m P) (projMat2To1 m V)
  have hnn1 : 0 ≤ frobNormSq (projMat2To1 m V) := by
    unfold frobNormSq frobInner
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hnn2 : 0 ≤ ∑ a : Fin m, V a 1 * V a 1 := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  rw [hadd, hfrob]
  constructor
  · have h1' : min lam 1 * frobNormSq (projMat2To1 m V) ≤ lam * frobNormSq (projMat2To1 m V) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hnn1
    have h2' : min lam 1 * (∑ a : Fin m, V a 1 * V a 1) ≤ 1 * (∑ a : Fin m, V a 1 * V a 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hnn2
    linarith
  · have h1' : Lam * frobNormSq (projMat2To1 m V) ≤ max Lam 1 * frobNormSq (projMat2To1 m V) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hnn1
    have h2' : 1 * (∑ a : Fin m, V a 1 * V a 1) ≤ max Lam 1 * (∑ a : Fin m, V a 1 * V a 1) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hnn2
    linarith

private lemma fluxOf_liftDensity1To2 {m : ℕ} {F : Mat m 1 → ℝ}
    (hF : ContDiff ℝ ∞ F) (P : Mat m 2) :
    fluxOf (liftDensity1To2 F) P = fun a j =>
      if j = 0 then fluxOf F (projMat2To1 m P) a 0 else P a 1 := by
  have hfd_F : HasFDerivAt (fun Q : Mat m 2 => F (projMat2To1 m Q))
      ((fderiv ℝ F (projMat2To1 m P)).comp (projMat2To1 m)) P :=
    (hF.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp P (projMat2To1 m).hasFDerivAt
  have hfd_q : HasFDerivAt (fun Q : Mat m 2 => (1 / 2 : ℝ) * ∑ a : Fin m, (Q a 1) ^ 2)
      (∑ a : Fin m, (P a 1) • projEntry2 m a 1) P := by
    have hterm : ∀ a : Fin m, HasFDerivAt (fun X : Mat m 2 => (X a 1) ^ 2)
        ((2 * P a 1) • projEntry2 m a 1) P := by
      intro a
      simpa [projEntry2, pow_one, mul_comm, mul_assoc] using
        ((projEntry2 m a 1).hasFDerivAt (x := P)).pow 2
    have hcm := (HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => hterm a).const_mul (1 / 2 : ℝ)
    convert hcm using 1
    ext X
    simp [projEntry2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hfd := (hfd_F.fun_add hfd_q).fderiv
  funext a j
  show fderiv ℝ (liftDensity1To2 F) P (Pi.single a (Pi.single j (1 : ℝ))) = _
  rw [show liftDensity1To2 F = fun Q => F (projMat2To1 m Q) +
      (1 / 2 : ℝ) * ∑ b : Fin m, (Q b 1) ^ 2 from rfl, hfd]
  have heval : ∀ E : Mat m 2,
      (((fderiv ℝ F (projMat2To1 m P)).comp (projMat2To1 m)) +
        ∑ b : Fin m, (P b 1) • projEntry2 m b 1) E =
      fderiv ℝ F (projMat2To1 m P) (projMat2To1 m E) + ∑ b : Fin m, P b 1 * E b 1 := by
    intro E
    simp [projEntry2]
  rw [heval]
  fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · simp only [ite_true]
    have h0 : projMat2To1 m (Pi.single a (Pi.single (0 : Fin 2) (1 : ℝ))) =
        Pi.single a (Pi.single (0 : Fin 1) (1 : ℝ)) := by
      funext b k
      fin_cases k
      by_cases hba : b = a
      · subst hba; simp [projMat2To1]
      · simp [projMat2To1, hba]
    have hzero : ∑ b : Fin m, P b 1 *
        ((Pi.single a (Pi.single (0 : Fin 2) (1 : ℝ)) : Mat m 2) b 1) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hba : b = a
      · subst hba; simp
      · simp [hba]
    rw [h0, hzero, add_zero]
    rfl
  · simp only [Fin.reduceEq, ite_false]
    have h0 : projMat2To1 m (Pi.single a (Pi.single (1 : Fin 2) (1 : ℝ))) = 0 := by
      funext b k
      fin_cases k
      by_cases hba : b = a
      · subst hba; simp [projMat2To1]
      · simp [projMat2To1, hba]
    have h1 : ∑ b : Fin m, P b 1 *
        ((Pi.single a (Pi.single (1 : Fin 2) (1 : ℝ)) : Mat m 2) b 1) = P a 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [h0, map_zero, zero_add, h1]

private def equivFin2 : (Fin 2 → ℝ) ≃ᵐ (Fin 1 → ℝ) × ℝ where
  toFun := fun x => (fun _ => x 0, x 1)
  invFun := fun p => ![p.1 0, p.2]
  left_inv := fun x => by ext i; fin_cases i <;> rfl
  right_inv := fun p => by
    refine Prod.ext ?_ rfl
    funext i; fin_cases i; rfl
  measurable_toFun :=
    (measurable_pi_iff.2 fun _ => measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    · exact (measurable_pi_apply (0 : Fin 1)).comp (measurable_fst (α := Fin 1 → ℝ) (β := ℝ))
    · exact measurable_snd

private lemma measurePreserving_equivFin2 :
    MeasurePreserving equivFin2 (volume : Measure (Fin 2 → ℝ))
      ((volume : Measure (Fin 1 → ℝ)).prod (volume : Measure ℝ)) := by
  have h1 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have h2 := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.prod
    (MeasurePreserving.id (volume : Measure ℝ))
  have hcomp := h2.comp h1
  have heq : ⇑equivFin2 =
      Prod.map (⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm) id ∘ ⇑(MeasurableEquiv.finTwoArrow (α := ℝ)) := by
    funext x
    refine Prod.ext ?_ rfl
    funext i; fin_cases i; rfl
  rw [heq]
  exact hcomp

private lemma equivFin2_preimage_cell :
    equivFin2 ⁻¹' (torusCell 1 ×ˢ Set.Ioc (-Real.pi) Real.pi) = torusCell 2 := by
  ext x
  simp only [Set.mem_preimage, Set.mem_prod, torusCell, Set.mem_univ_pi, equivFin2,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0 0
    · exact h1
  · intro h
    exact ⟨fun _ => h 0, h 1⟩

private lemma integral_torusCell2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 2 → ℝ) → E) :
    ∫ x in torusCell 2, f x =
      ∫ p in torusCell 1 ×ˢ Set.Ioc (-Real.pi) Real.pi, f ![p.1 0, p.2] := by
  have hmp := measurePreserving_equivFin2
  have h := hmp.setIntegral_preimage_emb equivFin2.measurableEmbedding
    (fun p : (Fin 1 → ℝ) × ℝ => f ![p.1 0, p.2])
    (torusCell 1 ×ˢ Set.Ioc (-Real.pi) Real.pi)
  rw [equivFin2_preimage_cell] at h
  have hfun : (fun x : Fin 2 → ℝ => f ![(equivFin2 x).1 0, (equivFin2 x).2]) = f := by
    funext x
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hfun] at h
  exact h

private lemma integral_torusCell2_indep
    (f : (Fin 1 → ℝ) → ℝ) (hf : IntegrableOn f (torusCell 1) volume) :
    ∫ x in torusCell 2, f (fun _ => x 0) = (2 * Real.pi) * ∫ y in torusCell 1, f y := by
  rw [integral_torusCell2]
  have h1 : (fun p : (Fin 1 → ℝ) × ℝ => f (fun _ => (![p.1 0, p.2] : Fin 2 → ℝ) 0)) =
      fun p : (Fin 1 → ℝ) × ℝ => f p.1 := by
    funext p; congr 1; funext i; fin_cases i; rfl
  have hvol_Ioc : volume (Set.Ioc (-Real.pi) Real.pi) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by simp⟩
  have hprod : Integrable (fun p : (Fin 1 → ℝ) × ℝ => f p.1)
      ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
    hf.comp_fst (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod _ hprod]
  have hvol : (volume (Set.Ioc (-Real.pi) Real.pi)).toReal = 2 * Real.pi := by
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  simp only [setIntegral_const, smul_eq_mul, Measure.real, hvol, integral_const_mul]

private lemma partialX_slice0 {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (y : Fin 1 → ℝ) (s : ℝ) :
    partialX (fun z : Fin 1 → ℝ => ψ ![z 0, s]) 0 y = partialX ψ 0 ![y 0, s] := by
  let L : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => ![z 0, 0]
        map_add' := fun a b => by funext i; fin_cases i <;> simp
        map_smul' := fun c a => by funext i; fin_cases i <;> simp }
  have haff : HasFDerivAt (fun z : Fin 1 → ℝ => ![z 0, s]) L y := by
    have heq : (fun z : Fin 1 → ℝ => ![z 0, s]) = fun z => L z + ![0, s] := by
      funext z; funext i; fin_cases i <;> simp [L]
    rw [heq]
    exact L.hasFDerivAt.add_const _
  have hc := HasFDerivAt.comp (g := ψ) y
    (hψ.contDiffAt.differentiableAt (by simp)).hasFDerivAt haff
  have hL1 : L (Pi.single (0 : Fin 1) (1 : ℝ)) = Pi.single (0 : Fin 2) (1 : ℝ) := by
    funext i; fin_cases i <;> simp [L]
  change fderiv ℝ (ψ ∘ fun z : Fin 1 → ℝ => ![z 0, s]) y (Pi.single 0 1) =
      fderiv ℝ ψ ![y 0, s] (Pi.single 0 1)
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, hL1]

private lemma hasDerivAt_slice1 {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (y : Fin 1 → ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => ψ ![y 0, r]) (partialX ψ 1 ![y 0, s]) s := by
  let L : ℝ →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun r => ![0, r]
        map_add' := fun a b => by funext i; fin_cases i <;> simp
        map_smul' := fun c a => by funext i; fin_cases i <;> simp }
  have haff : HasFDerivAt (fun r : ℝ => ![y 0, r]) L s := by
    have heq : (fun r : ℝ => ![y 0, r]) = fun r => ![y 0, 0] + L r := by
      funext r; funext i; fin_cases i <;> simp [L]
    rw [heq]
    exact L.hasFDerivAt.const_add _
  have hc := HasFDerivAt.comp (g := ψ) s
    (hψ.contDiffAt.differentiableAt (by simp)).hasFDerivAt haff
  have hL1 : L 1 = Pi.single (1 : Fin 2) (1 : ℝ) := by
    funext i; fin_cases i <;> simp [L]
  have hd : HasDerivAt (fun r : ℝ => ψ ![y 0, r])
      ((fderiv ℝ ψ ![y 0, s]).comp L 1) s := hc.hasDerivAt
  rw [ContinuousLinearMap.comp_apply, hL1] at hd
  exact hd

private lemma integral_partialX1_eq_zero {ψ : (Fin 2 → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hper : IsPeriodic2Pi 2 ψ) (y : Fin 1 → ℝ) :
    ∫ s in Set.Ioc (-Real.pi) Real.pi, partialX ψ 1 ![y 0, s] = 0 := by
  have hcont : Continuous (fun s : ℝ => partialX ψ 1 ![y 0, s]) := by
    have hsm : ContDiff ℝ ∞ (partialX ψ 1) :=
      (hψ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hpath : Continuous (fun s : ℝ => (![y 0, s] : Fin 2 → ℝ)) :=
      continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_id
    exact hsm.continuous.comp hpath
  have hint : IntervalIntegrable (fun s : ℝ => partialX ψ 1 ![y 0, s]) volume (-Real.pi) Real.pi :=
    hcont.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_slice1 hψ y s) hint
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hftc
  have hper_eq : ψ ![y 0, Real.pi] = ψ ![y 0, -Real.pi] := by
    have hp := hper ![y 0, -Real.pi] ![0, 1]
    have harg : (fun i : Fin 2 => (![y 0, -Real.pi] : Fin 2 → ℝ) i +
        2 * Real.pi * ((![(0 : ℤ), 1] i : ℤ) : ℝ)) = ![y 0, Real.pi] := by
      funext i; fin_cases i
      · simp
      · simp; ring
    rw [harg] at hp
    exact hp
  rw [hftc, hper_eq, sub_self]

private def equivST12 : (Fin 2 → ℝ) × ℝ ≃ᵐ ((Fin 1 → ℝ) × ℝ) × ℝ where
  toFun := fun p => ((fun _ => p.1 0, p.2), p.1 1)
  invFun := fun q => (![q.1.1 0, q.2], q.1.2)
  left_inv := fun ⟨x, t⟩ => by
    refine Prod.ext ?_ rfl
    funext i; fin_cases i <;> rfl
  right_inv := fun ⟨⟨y, t⟩, s⟩ => by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext i; fin_cases i; rfl
  measurable_toFun :=
    (((measurable_pi_iff.2 fun _ => (measurable_pi_apply (0 : Fin 2)).comp measurable_fst).prodMk
      measurable_snd)).prodMk ((measurable_pi_apply (1 : Fin 2)).comp measurable_fst)
  measurable_invFun := by
    refine (measurable_pi_iff.2 fun i => ?_).prodMk (measurable_snd.comp measurable_fst)
    fin_cases i
    · exact (measurable_pi_apply (0 : Fin 1)).comp (measurable_fst.comp measurable_fst)
    · exact measurable_snd

private lemma measurePreserving_equivST12 :
    MeasurePreserving equivST12 (volume : Measure ((Fin 2 → ℝ) × ℝ))
      (((volume : Measure ((Fin 1 → ℝ) × ℝ)).prod (volume : Measure ℝ))) := by
  have h1 := measurePreserving_equivFin2.prod (MeasurePreserving.id (volume : Measure ℝ))
  have h2 := MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Fin 1 → ℝ))
    (volume : Measure ℝ) (volume : Measure ℝ)
  have h3 := (MeasurePreserving.id (volume : Measure (Fin 1 → ℝ))).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have h4 := (MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Fin 1 → ℝ))
    (volume : Measure ℝ) (volume : Measure ℝ)).symm
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  have heq : ⇑equivST12 =
      ⇑(MeasurableEquiv.prodAssoc (α := Fin 1 → ℝ) (β := ℝ) (γ := ℝ)).symm ∘
        Prod.map id Prod.swap ∘
          ⇑(MeasurableEquiv.prodAssoc (α := Fin 1 → ℝ) (β := ℝ) (γ := ℝ)) ∘
            Prod.map ⇑equivFin2 id := by
    funext ⟨x, t⟩
    rfl
  rw [heq]
  exact hcomp

set_option maxHeartbeats 1200000 in
/-- Lift a 1D energy solution to 2D by adjoining an inactive spatial variable with quadratic energy. -/
private lemma lift_energy_solution_1_to_2 {m : ℕ} {lam Lam : ℝ} {F : Mat m 1 → ℝ}
    {u₀ : (Fin 1 → ℝ) → (Fin m → ℝ)} {u : (Fin 1 → ℝ) → ℝ → (Fin m → ℝ)}
    (hF : IsUniformlyConvexDensity m 1 F lam Lam)
    (hu : IsEnergySolution m 1 F u₀ u) :
    IsEnergySolution m 2 (liftDensity1To2 F)
      (fun x => u₀ (fun _ => x 0)) (fun x t => u (fun _ => x 0) t) := by
  obtain ⟨Du, hper_u, hper_Du, hu_L2, hu_cont, hu_meas, hu_int, hDu_meas, hDu_int,
    hdist_grad, hinit, hpde⟩ := hu
  let u₂ : (Fin 2 → ℝ) → ℝ → (Fin m → ℝ) := fun x t => u (fun _ => x 0) t
  let Du₂ : (Fin 2 → ℝ) → ℝ → Mat m 2 :=
    fun x t a j => if j = 0 then Du (fun _ => x 0) t a 0 else 0
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hvol_Ioc : volume (Set.Ioc (-Real.pi) Real.pi) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by simp⟩
  have hvol_cell1 : volume (torusCell 1) < ⊤ := volume_torusCell_lt_top 1
  have lift_int_x : ∀ {g : (Fin 1 → ℝ) → ℝ},
      IntegrableOn g (torusCell 1) volume →
      IntegrableOn (fun x : Fin 2 → ℝ => g (fun _ => x 0)) (torusCell 2) volume := by
    intro g hg
    have hprod : Integrable (fun p : (Fin 1 → ℝ) × ℝ => g p.1)
        ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
      hg.comp_fst (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
    have hcomp := (measurePreserving_equivFin2.integrableOn_comp_preimage
      equivFin2.measurableEmbedding).2 hprod
    rw [equivFin2_preimage_cell] at hcomp
    exact hcomp
  have hmp_fst_x : MeasurePreserving (fun x : Fin 2 → ℝ => (equivFin2 x).1)
      (volume.restrict (torusCell 2))
      ((volume (Set.Ioc (-Real.pi) Real.pi)) • volume.restrict (torusCell 1)) := by
    have h1 : MeasurePreserving equivFin2 (volume.restrict (torusCell 2))
        (volume.restrict (torusCell 1 ×ˢ Set.Ioc (-Real.pi) Real.pi)) := by
      rw [← equivFin2_preimage_cell]
      exact measurePreserving_equivFin2.restrict_preimage_emb equivFin2.measurableEmbedding _
    have h2 : Measure.map Prod.fst (volume.restrict (torusCell 1 ×ˢ Set.Ioc (-Real.pi) Real.pi)) =
        volume (Set.Ioc (-Real.pi) Real.pi) • volume.restrict (torusCell 1) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.map_fst_prod]
      simp
    refine ⟨measurable_fst.comp equivFin2.measurable, ?_⟩
    change Measure.map (Prod.fst ∘ equivFin2) (volume.restrict (torusCell 2)) = _
    rw [← Measure.map_map measurable_fst equivFin2.measurable, h1.map_eq, h2]
  have hST_pre : equivST12 ⁻¹' ((torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ Set.Ioc (-Real.pi) Real.pi) =
      torusCell 2 ×ˢ Set.Ioo (-1 : ℝ) 0 := by
    ext ⟨x, t⟩
    simp only [Set.mem_preimage, Set.mem_prod, equivST12, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      torusCell, Set.mem_univ_pi]
    constructor
    · rintro ⟨⟨h0, ht⟩, h1⟩
      refine ⟨fun i => ?_, ht⟩
      fin_cases i
      · exact h0 0
      · exact h1
    · rintro ⟨hx, ht⟩
      exact ⟨⟨fun _ => hx 0, ht⟩, hx 1⟩
  have lift_int_st : ∀ {g : (Fin 1 → ℝ) × ℝ → ℝ},
      IntegrableOn g (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0) volume →
      IntegrableOn (fun p : (Fin 2 → ℝ) × ℝ => g (fun _ => p.1 0, p.2))
        (torusCell 2 ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
    intro g hg
    have hprod : Integrable (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ => g q.1)
        ((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
      hg.comp_fst (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
    have hcomp := (measurePreserving_equivST12.integrableOn_comp_preimage
      equivST12.measurableEmbedding).2 hprod
    rw [hST_pre] at hcomp
    exact hcomp
  have hmp_fst_st : MeasurePreserving (fun p : (Fin 2 → ℝ) × ℝ => (equivST12 p).1)
      (volume.restrict (torusCell 2 ×ˢ Set.Ioo (-1 : ℝ) 0))
      (volume (Set.Ioc (-Real.pi) Real.pi) • volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)) := by
    have h1 : MeasurePreserving equivST12 (volume.restrict (torusCell 2 ×ˢ Set.Ioo (-1 : ℝ) 0))
        (volume.restrict ((torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ Set.Ioc (-Real.pi) Real.pi)) := by
      rw [← hST_pre]
      exact measurePreserving_equivST12.restrict_preimage_emb equivST12.measurableEmbedding _
    have h2 : Measure.map Prod.fst
        (volume.restrict ((torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ Set.Ioc (-Real.pi) Real.pi)) =
        volume (Set.Ioc (-Real.pi) Real.pi) • volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.map_fst_prod]
      simp
    refine ⟨measurable_fst.comp equivST12.measurable, ?_⟩
    change Measure.map (Prod.fst ∘ equivST12) (volume.restrict (torusCell 2 ×ˢ Set.Ioo (-1 : ℝ) 0)) = _
    rw [← Measure.map_map measurable_fst equivST12.measurable, h1.map_eq, h2]
  have hDu₂_norm : ∀ p : (Fin 2 → ℝ) × ℝ,
      frobNormSq (Du₂ p.1 p.2) = frobNormSq (Du (fun _ => p.1 0) p.2) := by
    intro p
    simp [frobNormSq, frobInner, Du₂]
  have hDu₂_meas : AEStronglyMeasurable (fun p : (Fin 2 → ℝ) × ℝ => Du₂ p.1 p.2)
      (volume.restrict (torusCell 2 ×ˢ Set.Ioo (-1 : ℝ) 0)) := by
    let emb : Mat m 1 → Mat m 2 := fun M a j => if j = 0 then M a 0 else 0
    have hemb_cont : Continuous emb :=
      continuous_pi fun a => continuous_pi fun j => by
        by_cases hj : j = 0
        · simp only [emb, hj, ite_true]
          exact (continuous_apply 0).comp (continuous_apply a)
        · simp only [emb, hj, ite_false]
          exact continuous_const
    exact hemb_cont.comp_aestronglyMeasurable
      ((hDu_meas.smul_measure _).comp_quasiMeasurePreserving hmp_fst_st.quasiMeasurePreserving)
  have hDu_slice_int : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 0)),
      IntegrableOn (fun y => frobNormSq (Du y t)) (torusCell 1) volume ∧
      AEStronglyMeasurable (fun y => Du y t) (volume.restrict (torusCell 1)) := by
    have hprod_int : Integrable (fun p : (Fin 1 → ℝ) × ℝ => frobNormSq (Du p.1 p.2))
        ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 0))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hDu_int
    have hprod_m : AEStronglyMeasurable (fun p : (Fin 1 → ℝ) × ℝ => Du p.1 p.2)
        ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 0))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hDu_meas
    obtain ⟨g, hg_sm, hg_ae⟩ := hprod_m
    have hslice_m : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 0)),
        AEStronglyMeasurable (fun y => Du y t) (volume.restrict (torusCell 1)) := by
      filter_upwards [ae_ae_swap_of_ae_prod hg_ae] with t ht
      exact ⟨fun y => g (y, t), hg_sm.comp_measurable (measurable_id.prodMk measurable_const), ht⟩
    exact (hprod_int.prod_left_ae).and hslice_m
  refine ⟨Du₂, ?_, ?_, ?_, ?_,
    (hu_meas.smul_measure _).comp_quasiMeasurePreserving hmp_fst_st.quasiMeasurePreserving,
    lift_int_st hu_int, hDu₂_meas, ?_, ?_, ?_, ?_⟩
  -- 1. Periodicity of u₂
  · intro t ht x k
    simpa [u₂] using hper_u t ht (fun _ => x 0) (fun _ => k 0)
  -- 2. Periodicity of Du₂
  · intro t ht x k
    funext a j
    by_cases hj : j = 0
    · subst hj
      simp only [Du₂, ite_true]
      exact congrFun (congrFun (hper_Du t ht (fun _ => x 0) (fun _ => k 0)) a) 0
    · simp [Du₂, hj]
  -- 3. L^2 slice regularity
  · intro t ht
    exact ⟨((hu_L2 t ht).1.smul_measure _).comp_quasiMeasurePreserving hmp_fst_x.quasiMeasurePreserving,
      lift_int_x (hu_L2 t ht).2⟩
  -- 4. C([-1, 0]; L^2) continuity
  · intro t ht ε hε
    obtain ⟨δ, hδ, hclose⟩ := hu_cont t ht (ε / (2 * Real.pi)) (div_pos hε h2pi_pos)
    refine ⟨δ, hδ, fun s hs hst => ?_⟩
    have hdiff_int1 : IntegrableOn (fun y => vecNormSq (u y s - u y t)) (torusCell 1) volume := by
      have hm : AEStronglyMeasurable (fun y => vecNormSq (u y s - u y t))
          (volume.restrict (torusCell 1)) :=
        (continuous_vecNormSq m).comp_aestronglyMeasurable ((hu_L2 s hs).1.sub (hu_L2 t ht).1)
      refine Integrable.mono' (((hu_L2 s hs).2.const_mul 2).add ((hu_L2 t ht).2.const_mul 2))
        hm (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
      exact vecNormSq_sub_le_two_zero (u y s) (u y t)
    have heq : ∫ x in torusCell 2, vecNormSq (u₂ x s - u₂ x t) =
        (2 * Real.pi) * ∫ y in torusCell 1, vecNormSq (u y s - u y t) :=
      integral_torusCell2_indep (fun y => vecNormSq (u y s - u y t)) hdiff_int1
    rw [heq]
    have hlt := hclose s hs hst
    calc (2 * Real.pi) * ∫ y in torusCell 1, vecNormSq (u y s - u y t)
        < (2 * Real.pi) * (ε / (2 * Real.pi)) := mul_lt_mul_of_pos_left hlt h2pi_pos
      _ = ε := mul_div_cancel₀ ε h2pi_pos.ne'
  -- 5. L^2 integrability of Du₂
  · simpa [hDu₂_norm] using lift_int_st hDu_int
  -- 6. Distributional spatial gradient for a.e. t ∈ (-1, 0)
  · filter_upwards [hdist_grad, hDu_slice_int, ae_restrict_mem measurableSet_Ioo] with
      t ht ⟨hDu_t_int, hDu_t_meas⟩ ht_oo ψ hψ_sm hψ_per a j
    have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 0 := ⟨ht_oo.1.le, ht_oo.2.le⟩
    have hu_comp_int : IntegrableOn (fun y => u y t a) (torusCell 1) volume := by
      have hm : AEStronglyMeasurable (fun y => u y t a) (volume.restrict (torusCell 1)) :=
        (continuous_apply a).comp_aestronglyMeasurable (hu_L2 t ht_Icc).1
      refine Integrable.mono'
        ((hu_L2 t ht_Icc).2.add (integrableOn_const (C := (1 : ℝ)) (hs := hvol_cell1.ne))) hm
        (Filter.Eventually.of_forall fun y => ?_)
      have hsq : u y t a * u y t a ≤ vecNormSq (u y t) :=
        Finset.single_le_sum (f := fun b : Fin m => u y t b * u y t b)
          (fun b _ => mul_self_nonneg _) (Finset.mem_univ a)
      rw [Real.norm_eq_abs]
      have habs : |u y t a| * |u y t a| = u y t a * u y t a := by rw [← sq, sq_abs, sq]
      have hle1 : |u y t a| ≤ u y t a * u y t a + 1 := by
        nlinarith [mul_self_nonneg (|u y t a| - 1), habs]
      dsimp only [Pi.add_apply]
      linarith
    have hDu_comp_int : IntegrableOn (fun y => Du y t a 0) (torusCell 1) volume := by
      have hcomp_c : Continuous (fun M : Mat m 1 => M a 0) := by fun_prop
      have hm : AEStronglyMeasurable (fun y => Du y t a 0) (volume.restrict (torusCell 1)) :=
        hcomp_c.comp_aestronglyMeasurable hDu_t_meas
      refine Integrable.mono'
        (hDu_t_int.add (integrableOn_const (C := (1 : ℝ)) (hs := hvol_cell1.ne))) hm
        (Filter.Eventually.of_forall fun y => ?_)
      have hsq : Du y t a 0 * Du y t a 0 ≤ frobNormSq (Du y t) := by
        have h1 : Du y t a 0 * Du y t a 0 ≤ ∑ k : Fin 1, Du y t a k * Du y t a k := by simp
        exact h1.trans (Finset.single_le_sum
          (f := fun b : Fin m => ∑ k : Fin 1, Du y t b k * Du y t b k)
          (fun b _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _) (Finset.mem_univ a))
      rw [Real.norm_eq_abs]
      have habs : |Du y t a 0| * |Du y t a 0| = Du y t a 0 * Du y t a 0 := by rw [← sq, sq_abs, sq]
      have hle1 : |Du y t a 0| ≤ Du y t a 0 * Du y t a 0 + 1 := by
        nlinarith [mul_self_nonneg (|Du y t a 0| - 1), habs]
      dsimp only [Pi.add_apply]
      linarith
    have hψ_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |ψ x| ≤ C := by
      obtain ⟨C, hC⟩ := ((isCompact_closedCube 2).image_of_continuousOn
        (continuous_abs.comp hψ_sm.continuous).continuousOn).bddAbove
      refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
      obtain ⟨k, hk⟩ := exists_shift_to_closedCube x
      rw [← hψ_per x k]
      exact (hC ⟨_, hk, rfl⟩).trans (le_max_left _ _)
    have hdpsi_sm : ∀ k : Fin 2, ContDiff ℝ ∞ (partialX ψ k) := fun k =>
      (hψ_sm.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hdpsi_bdd : ∀ k : Fin 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |partialX ψ k x| ≤ C := by
      intro k
      obtain ⟨C, hC⟩ := ((isCompact_closedCube 2).image_of_continuousOn
        (continuous_abs.comp (hdpsi_sm k).continuous).continuousOn).bddAbove
      refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
      obtain ⟨m', hm'⟩ := exists_shift_to_closedCube x
      have hper_d : IsPeriodic2Pi 2 (partialX ψ k) := by
        intro y n'
        have htr : HasFDerivAt (fun z : Fin 2 → ℝ => fun i => z i + 2 * Real.pi * (n' i : ℝ))
            (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) y :=
          (hasFDerivAt_id y).add_const _
        have hc := HasFDerivAt.comp (g := ψ) y
          (hψ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt htr
        have heq : (ψ ∘ fun z : Fin 2 → ℝ => fun i => z i + 2 * Real.pi * (n' i : ℝ)) = ψ :=
          funext fun z => hψ_per z n'
        rw [heq] at hc
        exact (congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ => L (Pi.single k 1)) hc.fderiv).symm
      rw [← hper_d x m']
      exact (hC ⟨_, hm', rfl⟩).trans (le_max_left _ _)
    have hpack_cont : Continuous (fun p : (Fin 1 → ℝ) × ℝ => (![p.1 0, p.2] : Fin 2 → ℝ)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (continuous_apply (0 : Fin 1)).comp continuous_fst
      · exact continuous_snd
    have hfin1 : ∀ y : Fin 1 → ℝ, (fun _ : Fin 1 => y 0) = y := fun y =>
      funext fun i => by fin_cases i; rfl
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp only [Du₂, ite_true]
      rw [integral_torusCell2, integral_torusCell2]
      have hEq1 : (fun p : (Fin 1 → ℝ) × ℝ =>
            Du (fun _ => (![p.1 0, p.2] : Fin 2 → ℝ) 0) t a 0 * ψ ![p.1 0, p.2]) =
          fun p => Du p.1 t a 0 * ψ ![p.1 0, p.2] := by
        funext p; simp [hfin1]
      have hEq2 : (fun p : (Fin 1 → ℝ) × ℝ =>
            u₂ ![p.1 0, p.2] t a * partialX ψ 0 ![p.1 0, p.2]) =
          fun p => u p.1 t a * partialX ψ 0 ![p.1 0, p.2] := by
        funext p; simp [u₂, hfin1]
      rw [hEq1, hEq2, Measure.volume_eq_prod, ← Measure.prod_restrict]
      obtain ⟨C₁, _, hC₁⟩ := hψ_bdd
      obtain ⟨C₂, _, hC₂⟩ := hdpsi_bdd 0
      have hint1 : Integrable (fun p : (Fin 1 → ℝ) × ℝ => Du p.1 t a 0 * ψ ![p.1 0, p.2])
          ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
        have hm1 : AEStronglyMeasurable (fun p : (Fin 1 → ℝ) × ℝ => Du p.1 t a 0)
            ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
          ((continuous_apply 0).comp (continuous_apply a)).comp_aestronglyMeasurable
            hDu_t_meas.comp_fst
        have hm2 : AEStronglyMeasurable (fun p : (Fin 1 → ℝ) × ℝ => ψ ![p.1 0, p.2])
            ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
          (hψ_sm.continuous.comp hpack_cont).aestronglyMeasurable
        have hdom : Integrable (fun p : (Fin 1 → ℝ) × ℝ => C₁ * ‖Du p.1 t a 0‖)
            ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
          (hDu_comp_int.norm.const_mul C₁).comp_fst (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
        refine Integrable.mono' hdom (hm1.mul hm2) (Filter.Eventually.of_forall fun p => ?_)
        rw [norm_mul, Real.norm_eq_abs (ψ _), mul_comm C₁]
        exact mul_le_mul_of_nonneg_left (hC₁ _) (norm_nonneg _)
      have hint2 : Integrable (fun p : (Fin 1 → ℝ) × ℝ => u p.1 t a * partialX ψ 0 ![p.1 0, p.2])
          ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
        have hm1 : AEStronglyMeasurable (fun p : (Fin 1 → ℝ) × ℝ => u p.1 t a)
            ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
          (continuous_apply a).comp_aestronglyMeasurable (hu_L2 t ht_Icc).1.comp_fst
        have hm2 : AEStronglyMeasurable (fun p : (Fin 1 → ℝ) × ℝ => partialX ψ 0 ![p.1 0, p.2])
            ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
          ((hdpsi_sm 0).continuous.comp hpack_cont).aestronglyMeasurable
        have hdom : Integrable (fun p : (Fin 1 → ℝ) × ℝ => C₂ * ‖u p.1 t a‖)
            ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
          (hu_comp_int.norm.const_mul C₂).comp_fst (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
        refine Integrable.mono' hdom (hm1.mul hm2) (Filter.Eventually.of_forall fun p => ?_)
        rw [norm_mul, Real.norm_eq_abs (partialX ψ 0 _), mul_comm C₂]
        exact mul_le_mul_of_nonneg_left (hC₂ _) (norm_nonneg _)
      rw [MeasureTheory.integral_prod_symm _ hint1, MeasureTheory.integral_prod_symm _ hint2,
        ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      have hψs_sm : ContDiff ℝ ∞ (fun z : Fin 1 → ℝ => ψ ![z 0, s]) := by
        have hpath : ContDiff ℝ ∞ (fun z : Fin 1 → ℝ => (![z 0, s] : Fin 2 → ℝ)) :=
          contDiff_pi.2 fun i => by
            fin_cases i
            · exact contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)
            · exact contDiff_const
        exact hψ_sm.comp hpath
      have hψs_per : IsPeriodic2Pi 1 (fun z : Fin 1 → ℝ => ψ ![z 0, s]) := by
        intro z k
        have hp := hψ_per ![z 0, s] ![k 0, 0]
        have harg : (fun i : Fin 2 => (![z 0, s] : Fin 2 → ℝ) i +
            2 * Real.pi * ((![k 0, (0 : ℤ)] i : ℤ) : ℝ)) =
            ![z 0 + 2 * Real.pi * (k 0 : ℝ), s] := by
          funext i; fin_cases i <;> simp
        rw [harg] at hp
        exact hp
      have h1d := ht (fun z : Fin 1 → ℝ => ψ ![z 0, s]) hψs_sm hψs_per a 0
      dsimp only
      rw [h1d]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [partialX_slice0 hψ_sm y s]
    · simp only [Du₂, Fin.reduceEq, ite_false, zero_mul, integral_zero]
      rw [integral_torusCell2]
      have hEq2 : (fun p : (Fin 1 → ℝ) × ℝ =>
            u₂ ![p.1 0, p.2] t a * partialX ψ 1 ![p.1 0, p.2]) =
          fun p => u p.1 t a * partialX ψ 1 ![p.1 0, p.2] := by
        funext p; simp [u₂, hfin1]
      rw [hEq2, Measure.volume_eq_prod, ← Measure.prod_restrict]
      obtain ⟨C₂, _, hC₂⟩ := hdpsi_bdd 1
      have hint2 : Integrable (fun p : (Fin 1 → ℝ) × ℝ => u p.1 t a * partialX ψ 1 ![p.1 0, p.2])
          ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
        have hm1 : AEStronglyMeasurable (fun p : (Fin 1 → ℝ) × ℝ => u p.1 t a)
            ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
          (continuous_apply a).comp_aestronglyMeasurable (hu_L2 t ht_Icc).1.comp_fst
        have hm2 : AEStronglyMeasurable (fun p : (Fin 1 → ℝ) × ℝ => partialX ψ 1 ![p.1 0, p.2])
            ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
          ((hdpsi_sm 1).continuous.comp hpack_cont).aestronglyMeasurable
        have hdom : Integrable (fun p : (Fin 1 → ℝ) × ℝ => C₂ * ‖u p.1 t a‖)
            ((volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
          (hu_comp_int.norm.const_mul C₂).comp_fst (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
        refine Integrable.mono' hdom (hm1.mul hm2) (Filter.Eventually.of_forall fun p => ?_)
        rw [norm_mul, Real.norm_eq_abs (partialX ψ 1 _), mul_comm C₂]
        exact mul_le_mul_of_nonneg_left (hC₂ _) (norm_nonneg _)
      rw [MeasureTheory.integral_prod _ hint2]
      have hzero : ∫ y in torusCell 1, ∫ s in Set.Ioc (-Real.pi) Real.pi,
          u y t a * partialX ψ 1 ![y 0, s] = 0 := by
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only [Pi.zero_apply]
        rw [integral_const_mul, integral_partialX1_eq_zero hψ_sm hψ_per y, mul_zero]
      rw [hzero, neg_zero]
  -- 7. Initial trace
  · exact hmp_fst_x.quasiMeasurePreserving.ae_eq_comp (Measure.ae_smul_measure hinit _)
  -- 8. Distributional PDE on T^2 × (-1, 0) via Fubini over x₁
  · intro φ hφ_sm hφ_per ⟨a, b, ha, hab, hb, hsupp⟩
    have hfin1 : ∀ y : Fin 1 → ℝ, (fun _ : Fin 1 => y 0) = y := fun y =>
      funext fun i => by fin_cases i; rfl
    have hST_int : ∀ (g : (Fin 2 → ℝ) × ℝ → ℝ),
        ∫ p in torusCell 2 ×ˢ Set.Ioo (-1 : ℝ) 0, g p =
        ∫ q in (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ Set.Ioc (-Real.pi) Real.pi,
          g (equivST12.symm q) := by
      intro g
      have h := measurePreserving_equivST12.setIntegral_preimage_emb equivST12.measurableEmbedding
        (fun q => g (equivST12.symm q))
        ((torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ Set.Ioc (-Real.pi) Real.pi)
      rw [hST_pre, ← Measure.volume_eq_prod] at h
      simpa using h
    rw [hST_int, hST_int]
    have hsymm : ∀ q : ((Fin 1 → ℝ) × ℝ) × ℝ,
        equivST12.symm q = (![q.1.1 0, q.2], q.1.2) := fun _ => rfl
    have hvol_st1 : volume (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top hvol_cell1 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have hφ_t_cont : Continuous (fun p : (Fin 2 → ℝ) × ℝ => deriv (fun s => φ (p.1, s)) p.2) := by
      have heq : (fun p : (Fin 2 → ℝ) × ℝ => deriv (fun s => φ (p.1, s)) p.2) =
          fun p => fderiv ℝ φ p (0, 1) := by
        funext ⟨x, t⟩
        have hc := HasFDerivAt.comp (g := φ) t
          (hφ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
          ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))
        have hder : deriv (fun s => φ (x, s)) t = ((fderiv ℝ φ (x, t)).comp
            ((0 : ℝ →L[ℝ] (Fin 2 → ℝ)).prod (ContinuousLinearMap.id ℝ ℝ))) 1 :=
          hc.hasDerivAt.deriv
        simpa [ContinuousLinearMap.comp_apply] using hder
      rw [heq]
      exact ((hφ_sm.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous
    have hφ_t_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ Set.Ioo (-1 : ℝ) 0 →
        vecNorm (deriv (fun s => φ (x, s)) t) ≤ C := by
      obtain ⟨C, hC⟩ := (((isCompact_closedCube 2).prod isCompact_Icc).image_of_continuousOn
        ((continuous_vecNorm m).comp hφ_t_cont).continuousOn).bddAbove
      refine ⟨max C 0, le_max_right _ _, fun x t ht => ?_⟩
      obtain ⟨k, hk⟩ := exists_shift_to_closedCube x
      have hper_t : deriv (fun s => φ (fun i => x i + 2 * Real.pi * (k i : ℝ), s)) t =
          deriv (fun s => φ (x, s)) t := by
        congr 1; funext s; exact hφ_per s x k
      rw [← hper_t]
      exact (hC ⟨(_, t), ⟨hk, ht.1.le, ht.2.le⟩, rfl⟩).trans (le_max_left _ _)
    have hφ_x_cont : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        spatialGradAt (fun x => φ (x, p.2)) p.1) := by
      refine continuous_pi fun k => continuous_pi fun j => ?_
      have hφk : ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × ℝ => φ q k) := contDiff_pi.1 hφ_sm k
      have heq : (fun p : (Fin 2 → ℝ) × ℝ => partialX (fun x => φ (x, p.2) k) j p.1) =
          fun p => fderiv ℝ (fun q : (Fin 2 → ℝ) × ℝ => φ q k) p (Pi.single j 1, 0) := by
        funext ⟨x, t⟩
        have hc := HasFDerivAt.comp (g := fun q : (Fin 2 → ℝ) × ℝ => φ q k) x
          (hφk.contDiffAt.differentiableAt (by simp)).hasFDerivAt
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
        exact congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) hc.fderiv
      change Continuous (fun p : (Fin 2 → ℝ) × ℝ => partialX (fun x => φ (x, p.2) k) j p.1)
      rw [heq]
      exact ((hφk.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous
    have hφ_x_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ Set.Ioo (-1 : ℝ) 0 →
        frobNormSq (spatialGradAt (fun y => φ (y, t)) x) ≤ C := by
      obtain ⟨C, hC⟩ := (((isCompact_closedCube 2).prod isCompact_Icc).image_of_continuousOn
        ((continuous_frobNormSq m 2).comp hφ_x_cont).continuousOn).bddAbove
      refine ⟨max C 0, le_max_right _ _, fun x t ht => ?_⟩
      obtain ⟨k, hk⟩ := exists_shift_to_closedCube x
      have hper_g : spatialGradAt (fun y => φ (y, t)) (fun i => x i + 2 * Real.pi * (k i : ℝ)) =
          spatialGradAt (fun y => φ (y, t)) x := by
        funext c j
        have hφc : ContDiff ℝ ∞ (fun y => φ (y, t) c) :=
          (contDiff_pi.1 hφ_sm c).comp (contDiff_id.prodMk contDiff_const)
        have htr : HasFDerivAt (fun z : Fin 2 → ℝ => fun i => z i + 2 * Real.pi * (k i : ℝ))
            (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x :=
          (hasFDerivAt_id x).add_const _
        have hc := HasFDerivAt.comp (g := fun y => φ (y, t) c) x
          (hφc.contDiffAt.differentiableAt (by simp)).hasFDerivAt htr
        have heq : ((fun y => φ (y, t) c) ∘ fun z : Fin 2 → ℝ => fun i => z i + 2 * Real.pi * (k i : ℝ)) =
            fun z => φ (z, t) c := funext fun z => congrFun (hφ_per t z k) c
        rw [heq] at hc
        exact (congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) hc.fderiv).symm
      rw [← hper_g]
      exact (hC ⟨(_, t), ⟨hk, ht.1.le, ht.2.le⟩, rfl⟩).trans (le_max_left _ _)
    have hpackST_cont : Continuous (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ => equivST12.symm q) := by
      change Continuous (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ => ((![q.1.1 0, q.2] : Fin 2 → ℝ), q.1.2))
      refine (continuous_pi fun i => ?_).prodMk (continuous_snd.comp continuous_fst)
      fin_cases i
      · exact (continuous_apply (0 : Fin 1)).comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd
    have hL_int : Integrable (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ =>
        vecInner (u₂ (equivST12.symm q).1 (equivST12.symm q).2)
          (deriv (fun s => φ ((equivST12.symm q).1, s)) (equivST12.symm q).2))
        ((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      obtain ⟨C, _, hC⟩ := hφ_t_bdd
      have hm_u : AEStronglyMeasurable (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ => u q.1.1 q.1.2)
          ((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
            (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := hu_meas.comp_fst
      have hm_d : AEStronglyMeasurable (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ =>
          deriv (fun s => φ ((equivST12.symm q).1, s)) (equivST12.symm q).2)
          ((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
            (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
        (hφ_t_cont.comp hpackST_cont).aestronglyMeasurable
      have hm_all : AEStronglyMeasurable (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ =>
          vecInner (u₂ (equivST12.symm q).1 (equivST12.symm q).2)
            (deriv (fun s => φ ((equivST12.symm q).1, s)) (equivST12.symm q).2))
          ((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
            (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
        have heq_u : (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ =>
            vecInner (u₂ (equivST12.symm q).1 (equivST12.symm q).2)
              (deriv (fun s => φ ((equivST12.symm q).1, s)) (equivST12.symm q).2)) =
            fun q => vecInner (u q.1.1 q.1.2)
              (deriv (fun s => φ ((equivST12.symm q).1, s)) (equivST12.symm q).2) := by
          funext q; simp [u₂, equivST12, hfin1]
        rw [heq_u]
        exact (continuous_vecInner m).comp_aestronglyMeasurable (hm_u.prodMk hm_d)
      have hdom : Integrable (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ =>
          (1 / 2 : ℝ) * vecNormSq (u q.1.1 q.1.2) + (1 / 2 : ℝ) * C ^ 2)
          ((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
            (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
        ((hu_int.const_mul (1 / 2)).add
          (integrableOn_const (C := (1 / 2 : ℝ) * C ^ 2) (hs := hvol_st1.ne))).comp_fst
            (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      refine Integrable.mono' hdom hm_all ?_
      have hae_mem : ∀ᵐ q ∂((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))),
          q.1.2 ∈ Set.Ioo (-1 : ℝ) 0 := by
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem ((MeasurableSet.prod
          (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) measurableSet_Ioo).prod measurableSet_Ioc)]
          with q hq
        exact hq.1.2
      filter_upwards [hae_mem] with q hqt
      have harg : u₂ (equivST12.symm q).1 (equivST12.symm q).2 = u q.1.1 q.1.2 := by
        simp [u₂, equivST12, hfin1]
      rw [harg, Real.norm_eq_abs]
      have hcs : |vecInner (u q.1.1 q.1.2) (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2)| ≤
          (1 / 2 : ℝ) * vecNormSq (u q.1.1 q.1.2) +
            (1 / 2 : ℝ) * vecNormSq (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2) := by
        have h1 : ∀ k : Fin m, |u q.1.1 q.1.2 k * deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2 k| ≤
            (1 / 2 : ℝ) * (u q.1.1 q.1.2 k * u q.1.1 q.1.2 k) +
              (1 / 2 : ℝ) * (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2 k *
                deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2 k) := fun k => by
          rw [abs_mul]
          have hsq1 : |u q.1.1 q.1.2 k| * |u q.1.1 q.1.2 k| = u q.1.1 q.1.2 k * u q.1.1 q.1.2 k := by
            rw [← sq, sq_abs, sq]
          have hsq2 : |deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2 k| *
              |deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2 k| =
              deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2 k *
                deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2 k := by
            rw [← sq, sq_abs, sq]
          nlinarith [sq_nonneg (|u q.1.1 q.1.2 k| - |deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2 k|),
            hsq1, hsq2]
        calc |vecInner (u q.1.1 q.1.2) (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2)|
            ≤ ∑ k : Fin m, |u q.1.1 q.1.2 k * deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2 k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin m, ((1 / 2 : ℝ) * (u q.1.1 q.1.2 k * u q.1.1 q.1.2 k) +
              (1 / 2 : ℝ) * (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2 k *
                deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2 k)) :=
              Finset.sum_le_sum fun k _ => h1 k
          _ = (1 / 2 : ℝ) * vecNormSq (u q.1.1 q.1.2) +
              (1 / 2 : ℝ) * vecNormSq (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      have hsqC : vecNormSq (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2) ≤ C ^ 2 := by
        have hle := hC (equivST12.symm q).1 q.1.2 hqt
        have hnn := vecNormSq_nonneg (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2)
        have hsq := Real.sq_sqrt hnn
        have hsq_nn := Real.sqrt_nonneg (vecNormSq (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2))
        change Real.sqrt (vecNormSq (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2)) ≤ C at hle
        calc vecNormSq (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2)
            = (Real.sqrt (vecNormSq (deriv (fun s => φ ((equivST12.symm q).1, s)) q.1.2))) ^ 2 := hsq.symm
          _ ≤ C ^ 2 := sq_le_sq' (by linarith) hle
      have harg2 : (equivST12.symm q).2 = q.1.2 := rfl
      rw [harg2]
      linarith
    have hR_int : Integrable (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ =>
        frobInner (fluxOf (liftDensity1To2 F) (Du₂ (equivST12.symm q).1 (equivST12.symm q).2))
          (spatialGradAt (fun x => φ (x, (equivST12.symm q).2)) (equivST12.symm q).1))
        ((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      have hLip : ∀ A B : Mat m 1, frobNormSq (fluxOf F A - fluxOf F B) ≤ Lam ^ 2 * frobNormSq (A - B) :=
        fun A B => (flux_monotone_and_lipschitz hF A B).2
      obtain ⟨C, _, hC⟩ := hφ_x_bdd
      have hflux_cont : Continuous (fluxOf (liftDensity1To2 F)) :=
        continuous_pi fun k => continuous_pi fun j =>
          (((liftDensity1To2_uniformly_convex hF).2.2.1.fderiv_right (m := ∞) le_rfl).clm_apply
            contDiff_const).continuous
      have hDu₂_q_meas : AEStronglyMeasurable
          (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ => Du₂ (equivST12.symm q).1 (equivST12.symm q).2)
          ((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
            (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
        let emb : Mat m 1 → Mat m 2 := fun M k j => if j = 0 then M k 0 else 0
        have hemb : Continuous emb := continuous_pi fun k => continuous_pi fun j => by
          by_cases hj : j = 0
          · simp only [emb, hj, ite_true]; exact (continuous_apply 0).comp (continuous_apply k)
          · simp only [emb, hj, ite_false]; exact continuous_const
        have heq : (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ => Du₂ (equivST12.symm q).1 (equivST12.symm q).2) =
            fun q => emb (Du q.1.1 q.1.2) := by
          funext q k j
          by_cases hj : j = 0 <;> simp [Du₂, emb, equivST12, hj, hfin1]
        rw [heq]
        exact hemb.comp_aestronglyMeasurable hDu_meas.comp_fst
      have hm_all : AEStronglyMeasurable (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ =>
          frobInner (fluxOf (liftDensity1To2 F) (Du₂ (equivST12.symm q).1 (equivST12.symm q).2))
            (spatialGradAt (fun x => φ (x, (equivST12.symm q).2)) (equivST12.symm q).1))
          ((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
            (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
        (continuous_frobInner m 2).comp_aestronglyMeasurable
          ((hflux_cont.comp_aestronglyMeasurable hDu₂_q_meas).prodMk
            (hφ_x_cont.comp hpackST_cont).aestronglyMeasurable)
      set B₀ : ℝ := frobNormSq (fluxOf F 0)
      have hdom : Integrable (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ =>
          Lam ^ 2 * frobNormSq (Du q.1.1 q.1.2) + B₀ + (1 / 2 : ℝ) * C)
          ((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
            (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
        (((hDu_int.const_mul (Lam ^ 2)).add
          (integrableOn_const (C := B₀) (hs := hvol_st1.ne))).add
          (integrableOn_const (C := (1 / 2 : ℝ) * C) (hs := hvol_st1.ne))).comp_fst
            (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      refine Integrable.mono' hdom hm_all ?_
      have hae_mem : ∀ᵐ q ∂((volume.restrict (torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))),
          q.1.2 ∈ Set.Ioo (-1 : ℝ) 0 := by
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem ((MeasurableSet.prod
          (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) measurableSet_Ioo).prod measurableSet_Ioc)]
          with q hq
        exact hq.1.2
      filter_upwards [hae_mem] with q hqt
      rw [Real.norm_eq_abs]
      have hcs : |frobInner (fluxOf (liftDensity1To2 F) (Du₂ (equivST12.symm q).1 (equivST12.symm q).2))
          (spatialGradAt (fun x => φ (x, (equivST12.symm q).2)) (equivST12.symm q).1)| ≤
          (1 / 2 : ℝ) * frobNormSq (fluxOf (liftDensity1To2 F) (Du₂ (equivST12.symm q).1 (equivST12.symm q).2)) +
          (1 / 2 : ℝ) * frobNormSq (spatialGradAt (fun x => φ (x, (equivST12.symm q).2)) (equivST12.symm q).1) := by
        have hterm : ∀ (A B : Mat m 2), |frobInner A B| ≤ (1 / 2 : ℝ) * frobNormSq A + (1 / 2 : ℝ) * frobNormSq B := by
          intro A B
          calc |frobInner A B|
              ≤ ∑ k : Fin m, |∑ j : Fin 2, A k j * B k j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin m, ∑ j : Fin 2, |A k j * B k j| :=
                Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin m, ∑ j : Fin 2, ((1 / 2 : ℝ) * (A k j * A k j) + (1 / 2 : ℝ) * (B k j * B k j)) :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => by
                  rw [abs_mul]
                  nlinarith [sq_abs (A k j), sq_abs (B k j), sq_nonneg (|A k j| - |B k j|)]
            _ = (1 / 2 : ℝ) * frobNormSq A + (1 / 2 : ℝ) * frobNormSq B := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
        exact hterm _ _
      have hfl_eq : frobNormSq (fluxOf (liftDensity1To2 F) (Du₂ (equivST12.symm q).1 (equivST12.symm q).2)) =
          frobNormSq (fluxOf F (Du q.1.1 q.1.2)) := by
        rw [fluxOf_liftDensity1To2 hF.2.2.1]
        have hpj : projMat2To1 m (Du₂ (equivST12.symm q).1 (equivST12.symm q).2) = Du q.1.1 q.1.2 := by
          funext k j; fin_cases j
          simp [projMat2To1, Du₂, equivST12, hfin1]
        simp only [frobNormSq, frobInner, Fin.sum_univ_two, Fin.sum_univ_one, ite_true,
          Fin.reduceEq, ite_false, hpj]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Du₂]
      have hfl_bdd : frobNormSq (fluxOf F (Du q.1.1 q.1.2)) ≤
          2 * Lam ^ 2 * frobNormSq (Du q.1.1 q.1.2) + 2 * B₀ := by
        have hlip0 := hLip (Du q.1.1 q.1.2) 0
        simp only [sub_zero] at hlip0
        have htri : frobNormSq (fluxOf F (Du q.1.1 q.1.2)) ≤
            2 * frobNormSq (fluxOf F (Du q.1.1 q.1.2) - fluxOf F 0) + 2 * frobNormSq (fluxOf F 0) := by
          have h1 : ∀ (A B : Mat m 1), frobNormSq A ≤ 2 * frobNormSq (A - B) + 2 * frobNormSq B := by
            intro A B
            calc frobNormSq A
                = ∑ k : Fin m, ∑ j : Fin 1, A k j * A k j := rfl
              _ ≤ ∑ k : Fin m, ∑ j : Fin 1, (2 * ((A k j - B k j) * (A k j - B k j)) + 2 * (B k j * B k j)) :=
                  Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => by
                    nlinarith [sq_nonneg ((A k j - B k j) - B k j)]
              _ = 2 * frobNormSq (A - B) + 2 * frobNormSq B := by
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
          exact h1 _ _
        linarith
      have hφx := hC (equivST12.symm q).1 q.1.2 hqt
      have harg2 : (equivST12.symm q).2 = q.1.2 := rfl
      rw [harg2] at hcs hfl_eq ⊢
      linarith
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [MeasureTheory.integral_prod_symm _ hL_int, MeasureTheory.integral_prod_symm _ hR_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    let φs : (Fin 1 → ℝ) × ℝ → (Fin m → ℝ) := fun p => φ (![p.1 0, s], p.2)
    have hφs_sm : ContDiff ℝ ∞ φs := by
      let P : (Fin 1 → ℝ) × ℝ →L[ℝ] (Fin 2 → ℝ) × ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun p => (![p.1 0, 0], p.2)
            map_add' := fun a b => by
              refine Prod.ext ?_ rfl
              funext i; fin_cases i <;> simp
            map_smul' := fun c a => by
              refine Prod.ext ?_ rfl
              funext i; fin_cases i <;> simp }
      have hpath : ContDiff ℝ ∞ (fun p : (Fin 1 → ℝ) × ℝ => ((![p.1 0, s] : Fin 2 → ℝ), p.2)) := by
        have heq : (fun p : (Fin 1 → ℝ) × ℝ => ((![p.1 0, s] : Fin 2 → ℝ), p.2)) =
            fun p => P p + (![0, s], 0) := by
          funext p
          refine Prod.ext ?_ (by simp [P])
          funext i; fin_cases i <;> simp [P]
        rw [heq]
        exact P.contDiff.add contDiff_const
      exact hφ_sm.comp hpath
    have hφs_per : ∀ t : ℝ, IsPeriodic2Pi 1 (fun y => φs (y, t)) := by
      intro t y k
      have hp := hφ_per t ![y 0, s] ![k 0, 0]
      have harg : (fun i : Fin 2 => (![y 0, s] : Fin 2 → ℝ) i +
          2 * Real.pi * ((![k 0, (0 : ℤ)] i : ℤ) : ℝ)) =
          ![y 0 + 2 * Real.pi * (k 0 : ℝ), s] := by
        funext i; fin_cases i <;> simp
      rw [harg] at hp
      exact hp
    have hφs_supp : ∃ a' b' : ℝ, -1 < a' ∧ a' ≤ b' ∧ b' < 0 ∧
        ∀ y t, t ∉ Set.Icc a' b' → φs (y, t) = 0 :=
      ⟨a, b, ha, hab, hb, fun y t ht => hsupp ![y 0, s] t ht⟩
    have h1d := hpde φs hφs_sm hφs_per hφs_supp
    have hL_slice : (fun p : (Fin 1 → ℝ) × ℝ =>
        vecInner (u₂ (equivST12.symm (p, s)).1 (equivST12.symm (p, s)).2)
          (deriv (fun r => φ ((equivST12.symm (p, s)).1, r)) (equivST12.symm (p, s)).2)) =
        fun p : (Fin 1 → ℝ) × ℝ => vecInner (u p.1 p.2) (deriv (fun r => φs (p.1, r)) p.2) := by
      funext ⟨y, t⟩
      simp [u₂, equivST12, φs, hfin1]
    have hR_slice : (fun p : (Fin 1 → ℝ) × ℝ =>
        frobInner (fluxOf (liftDensity1To2 F) (Du₂ (equivST12.symm (p, s)).1 (equivST12.symm (p, s)).2))
          (spatialGradAt (fun x => φ (x, (equivST12.symm (p, s)).2)) (equivST12.symm (p, s)).1)) =
        fun p : (Fin 1 → ℝ) × ℝ =>
          frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun y => φs (y, p.2)) p.1) := by
      funext ⟨y, t⟩
      rw [fluxOf_liftDensity1To2 hF.2.2.1]
      have hpj : projMat2To1 m (Du₂ (![y 0, s]) t) = Du y t := by
        funext k j; fin_cases j
        simp only [projMat2To1, Du₂, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, ite_true]
        simp [hfin1]
      simp only [hsymm, frobInner, Fin.sum_univ_two, Fin.sum_univ_one, ite_true,
        Fin.reduceEq, ite_false, hpj, Du₂, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hφkt : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => φ (x, t) k) :=
        (contDiff_pi.1 hφ_sm k).comp (contDiff_id.prodMk contDiff_const)
      exact (partialX_slice0 hφkt y s).symm
    change ∫ p in torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0,
        vecInner (u₂ (equivST12.symm (p, s)).1 (equivST12.symm (p, s)).2)
          (deriv (fun r => φ ((equivST12.symm (p, s)).1, r)) (equivST12.symm (p, s)).2) =
      ∫ p in torusCell 1 ×ˢ Set.Ioo (-1 : ℝ) 0,
        frobInner (fluxOf (liftDensity1To2 F) (Du₂ (equivST12.symm (p, s)).1 (equivST12.symm (p, s)).2))
          (spatialGradAt (fun x => φ (x, (equivST12.symm (p, s)).2)) (equivST12.symm (p, s)).1)
    rw [hL_slice, hR_slice, h1d]

private lemma bounded_of_dim_one {m : ℕ} {lam Lam : ℝ} {F : Mat m 1 → ℝ}
    {u₀ : (Fin 1 → ℝ) → (Fin m → ℝ)} {u : (Fin 1 → ℝ) → ℝ → (Fin m → ℝ)}
    (hm : 1 ≤ m) (hCont : EnergyContinuationHypothesis) (hNS : NecasSverakRegularity)
    (hF : IsUniformlyConvexDensity m 1 F lam Lam)
    (hu : IsEnergySolution m 1 F u₀ u)
    (hu_sm : ContDiffOn ℝ ∞ (fun p : (Fin 1 → ℝ) × ℝ => u p.1 p.2)
      (Set.univ ×ˢ Set.Ico (-1 : ℝ) 0)) :
    ∃ M : ℝ, ∀ x : Fin 1 → ℝ, ∀ t ∈ Set.Ico (-1 : ℝ) 0, vecNorm (u x t) ≤ M := by
  have hF2 := liftDensity1To2_uniformly_convex hF
  have hu2 := lift_energy_solution_1_to_2 hF hu
  have hu2_sm : ContDiffOn ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ => u (fun _ => p.1 0) p.2)
      (Set.univ ×ˢ Set.Ico (-1 : ℝ) 0) := by
    let P : (Fin 2 → ℝ) × ℝ →L[ℝ] (Fin 1 → ℝ) × ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p => (fun _ => p.1 0, p.2)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    exact hu_sm.comp P.contDiff.contDiffOn (fun p hp => ⟨Set.mem_univ _, hp.2⟩)
  obtain ⟨M, hM⟩ := bounded_of_dim_two_to_four hm (le_refl 2) (by decide) hCont hNS hF2 hu2 hu2_sm
  refine ⟨M, fun x t ht => ?_⟩
  have h := hM ![x 0, 0] t ht
  have hx : (fun _ : Fin 1 => (![x 0, 0] : Fin 2 → ℝ) 0) = x := by
    funext i; fin_cases i; rfl
  rwa [hx] at h

private lemma diff_trace_of_dim_one {m : ℕ} {lam Lam : ℝ} {F : Mat m 1 → ℝ}
    {u₀ : (Fin 1 → ℝ) → (Fin m → ℝ)} {u : (Fin 1 → ℝ) → ℝ → (Fin m → ℝ)}
    (hm : 1 ≤ m) (hCont : EnergyContinuationHypothesis) (hNS : NecasSverakRegularity)
    (hF : IsUniformlyConvexDensity m 1 F lam Lam)
    (hu : IsEnergySolution m 1 F u₀ u) :
    ∃ v : (Fin 1 → ℝ) → (Fin m → ℝ),
      IsPeriodic2Pi 1 v ∧ Differentiable ℝ v ∧
      (v =ᵐ[volume.restrict (torusCell 1)] fun x => u x 0) := by
  have hF2 := liftDensity1To2_uniformly_convex hF
  have hu2 := lift_energy_solution_1_to_2 hF hu
  obtain ⟨v₂, hv₂_per, hv₂_diff, hv₂_ae⟩ := diff_trace_of_dim_two hm hCont hNS hF2 hu2
  have hmp : MeasurePreserving equivFin2.symm
      (volume.restrict (torusCell 1 ×ˢ Set.Ioc (-Real.pi) Real.pi))
      (volume.restrict (torusCell 2)) := by
    have h1 : MeasurePreserving equivFin2 (volume.restrict (torusCell 2))
        (volume.restrict (torusCell 1 ×ˢ Set.Ioc (-Real.pi) Real.pi)) := by
      rw [← equivFin2_preimage_cell]
      exact measurePreserving_equivFin2.restrict_preimage_emb equivFin2.measurableEmbedding _
    exact h1.symm equivFin2
  have hae_prod : (fun p : (Fin 1 → ℝ) × ℝ => v₂ ![p.1 0, p.2])
      =ᵐ[(volume.restrict (torusCell 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))]
      (fun p : (Fin 1 → ℝ) × ℝ => u p.1 0) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hv₂_ae
    filter_upwards [hcomp] with p hp
    have hx : (fun _ : Fin 1 => (![p.1 0, p.2] : Fin 2 → ℝ) 0) = p.1 := by
      funext i; fin_cases i; rfl
    change v₂ ![p.1 0, p.2] = u (fun _ => (![p.1 0, p.2] : Fin 2 → ℝ) 0) 0 at hp
    rwa [hx] at hp
  have hae_slice : ∀ᵐ s ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      (fun y : Fin 1 → ℝ => v₂ ![y 0, s]) =ᵐ[volume.restrict (torusCell 1)] (fun y => u y 0) :=
    ae_ae_swap_of_ae_prod hae_prod
  have hne : volume.restrict (Set.Ioc (-Real.pi) Real.pi) ≠ 0 := by
    intro h0
    have hpos : 0 < volume (Set.Ioc (-Real.pi) Real.pi) := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.2 (by linarith [Real.pi_pos])
    have := congrArg (fun μ : Measure ℝ => μ Set.univ) h0
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at this
    exact hpos.ne' this
  have : NeZero (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨hne⟩
  obtain ⟨s, hs⟩ := hae_slice.exists
  refine ⟨fun y => v₂ ![y 0, s], ?_, ?_, hs⟩
  · intro y k
    have hp := hv₂_per ![y 0, s] ![k 0, 0]
    have harg : (fun i : Fin 2 => (![y 0, s] : Fin 2 → ℝ) i +
        2 * Real.pi * ((![k 0, (0 : ℤ)] i : ℤ) : ℝ)) =
        ![y 0 + 2 * Real.pi * (k 0 : ℝ), s] := by
      funext i; fin_cases i <;> simp
    rw [harg] at hp
    exact hp
  · intro y
    have hpath : DifferentiableAt ℝ (fun z : Fin 1 → ℝ => (![z 0, s] : Fin 2 → ℝ)) y := by
      refine differentiableAt_pi.2 fun i => ?_
      fin_cases i
      · exact differentiableAt_apply (0 : Fin 1) y
      · exact differentiableAt_const s
    exact (hv₂_diff ![y 0, s]).comp y hpath

/-! ### Part (ii) forward direction (`n ≥ 5`) from Theorem 1.2 -/

theorem exists_unbounded_solution_of_ge_five (n : ℕ) (hn : 5 ≤ n) :
    ∃ (m : ℕ) (lam Lam : ℝ) (F : Mat m n → ℝ)
      (u₀ : (Fin n → ℝ) → (Fin m → ℝ))
      (u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)),
      1 ≤ m ∧
      IsUniformlyConvexDensity m n F lam Lam ∧
      ContDiff ℝ ∞ u₀ ∧
      IsPeriodic2Pi n u₀ ∧
      IsEnergySolution m n F u₀ u ∧
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
        (Set.univ ×ˢ Set.Ico (-1 : ℝ) 0) ∧
      ¬ ∃ M : ℝ, ∀ x : Fin n → ℝ, ∀ t ∈ Set.Ico (-1 : ℝ) 0, vecNorm (u x t) ≤ M := by
  obtain ⟨lam, Lam, F, u₀, u, hF, hu₀, hper, hsol, _, hsm,
    ⟨c₁, _, t₀, hc₁, _, ht₀, ht₀', htime⟩, _⟩ := theorem_1_proved n hn
  refine ⟨73, lam, Lam, F, u₀, u, by omega, hF, hu₀, hper, hsol, ?_, ?_⟩
  · exact hsm.mono fun p hp => ⟨⟨hp.2.1, hp.2.2.le⟩, fun h => hp.2.2.ne h.2⟩
  · rintro ⟨M, hM⟩
    set r : ℝ := max 1 (((max M 0 + 1) / c₁) ^ (200 : ℕ))
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set δ : ℝ := min ((-t₀) / 2) (r⁻¹)
    have hδ_pos : 0 < δ := lt_min (by linarith) (inv_pos.2 hr_pos)
    have ht_mem : -δ ∈ Set.Ioo t₀ 0 := ⟨by linarith [min_le_left ((-t₀) / 2) r⁻¹], by linarith⟩
    have ht_ico : -δ ∈ Set.Ico (-1 : ℝ) 0 := ⟨by linarith [ht_mem.1], by linarith⟩
    obtain ⟨x, hx⟩ := (htime (-δ) ht_mem).1
    have hbd := hM x (-δ) ht_ico
    have hpow_ge : (max M 0 + 1) / c₁ ≤ (-(-δ)) ^ (-(1 : ℝ) / 200) := by
      have hinv : r ≤ δ⁻¹ := by
        have hle : δ ≤ r⁻¹ := min_le_right _ _
        rw [← inv_inv r]
        exact inv_anti₀ hδ_pos hle
      have hbase : ((max M 0 + 1) / c₁) ^ (200 : ℕ) ≤ δ⁻¹ :=
        (le_max_right _ _).trans hinv
      have hpos_lhs : 0 ≤ (max M 0 + 1) / c₁ := by positivity
      have hrp : (-(-δ)) ^ (-(1 : ℝ) / 200) = (δ⁻¹) ^ ((1 : ℝ) / 200) := by
        rw [neg_neg, show -(1 : ℝ) / 200 = -((1 : ℝ) / 200) by ring,
          Real.rpow_neg hδ_pos.le, Real.inv_rpow hδ_pos.le]
      rw [hrp]
      have h1 : (((max M 0 + 1) / c₁) ^ (200 : ℕ)) ^ ((1 : ℝ) / 200) ≤ (δ⁻¹) ^ ((1 : ℝ) / 200) :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      have h2 : (((max M 0 + 1) / c₁) ^ (200 : ℕ)) ^ ((1 : ℝ) / 200) = (max M 0 + 1) / c₁ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_lhs]
        norm_num
      linarith
    have hbig : max M 0 + 1 ≤ c₁ * (-(-δ)) ^ (-(1 : ℝ) / 200) := by
      have hmul := mul_le_mul_of_nonneg_left hpow_ge hc₁.le
      rwa [mul_div_cancel₀ _ hc₁.ne'] at hmul
    linarith [le_max_left M 0]

/-- **Corollary 1.3 (`\label{sharp}`)**: Complete proof parameterized by Theorem 1.1 (`n ≥ 3`
existence of a continuous trace not differentiable at `0`), plus `EnergyContinuationHypothesis`
(§5.2) and `NecasSverakRegularity` (Nečas–Šverák 1991, Cor. to Thm 1, p. 9, (i) & (iii)). -/
theorem corollary_1_3_sharp_of_main3
    (hMain3 : ∀ (n : ℕ), 3 ≤ n →
      ∃ (m : ℕ) (lam Lam : ℝ) (F : Mat m n → ℝ)
        (u₀ : (Fin n → ℝ) → (Fin m → ℝ))
        (u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)),
        1 ≤ m ∧
        IsUniformlyConvexDensity m n F lam Lam ∧
        ContDiff ℝ ∞ u₀ ∧
        IsPeriodic2Pi n u₀ ∧
        IsEnergySolution m n F u₀ u ∧
        ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
          (Set.univ ×ˢ Set.Ico (-1 : ℝ) 0) ∧
        Continuous (fun x : Fin n → ℝ => u x 0) ∧
        ¬ DifferentiableAt ℝ (fun x : Fin n → ℝ => u x 0) 0)
    (hCont : EnergyContinuationHypothesis)
    (hNS : NecasSverakRegularity)
    (n : ℕ) (hn : 1 ≤ n) :
    ((∃ (m : ℕ) (lam Lam : ℝ) (F : Mat m n → ℝ)
        (u₀ : (Fin n → ℝ) → (Fin m → ℝ))
        (u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)),
        1 ≤ m ∧
        IsUniformlyConvexDensity m n F lam Lam ∧
        ContDiff ℝ ∞ u₀ ∧
        IsPeriodic2Pi n u₀ ∧
        IsEnergySolution m n F u₀ u ∧
        ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
          (Set.univ ×ˢ Set.Ico (-1 : ℝ) 0) ∧
        ¬ ∃ v : (Fin n → ℝ) → (Fin m → ℝ),
          IsPeriodic2Pi n v ∧ Differentiable ℝ v ∧
          (v =ᵐ[volume.restrict (torusCell n)] fun x => u x 0)) ↔ 3 ≤ n) ∧
    ((∃ (m : ℕ) (lam Lam : ℝ) (F : Mat m n → ℝ)
        (u₀ : (Fin n → ℝ) → (Fin m → ℝ))
        (u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)),
        1 ≤ m ∧
        IsUniformlyConvexDensity m n F lam Lam ∧
        ContDiff ℝ ∞ u₀ ∧
        IsPeriodic2Pi n u₀ ∧
        IsEnergySolution m n F u₀ u ∧
        ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
          (Set.univ ×ˢ Set.Ico (-1 : ℝ) 0) ∧
        ¬ ∃ M : ℝ, ∀ x : Fin n → ℝ, ∀ t ∈ Set.Ico (-1 : ℝ) 0, vecNorm (u x t) ≤ M) ↔ 5 ≤ n) := by
  constructor
  · constructor
    · rintro ⟨m, lam, Lam, F, u₀, u, hm, hF, _, _, hsol, _, hno_rep⟩
      by_contra hlt
      have hcases : n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl
      · exact hno_rep (diff_trace_of_dim_one hm hCont hNS hF hsol)
      · exact hno_rep (diff_trace_of_dim_two hm hCont hNS hF hsol)
    · intro hn3
      obtain ⟨m, lam, Lam, F, u₀, u, hm, hF, hu₀, hper, hsol, hsm, hcont0, hnd0⟩ := hMain3 n hn3
      refine ⟨m, lam, Lam, F, u₀, u, hm, hF, hu₀, hper, hsol, hsm, ?_⟩
      rintro ⟨v, _, hv_diff, hv_ae⟩
      exact no_diff_rep_of_continuous_not_diff_at_zero hcont0 hnd0 ⟨v, hv_ae, hv_diff⟩
  · constructor
    · rintro ⟨m, lam, Lam, F, u₀, u, hm, hF, _, _, hsol, hsm, hunbdd⟩
      by_contra hlt
      by_cases h1 : n = 1
      · subst h1
        exact hunbdd (bounded_of_dim_one hm hCont hNS hF hsol hsm)
      · exact hunbdd (bounded_of_dim_two_to_four hm (by omega) (by omega) hCont hNS hF hsol hsm)
    · exact exists_unbounded_solution_of_ge_five n

end Proofs
end GradientFlowBlowup5D
