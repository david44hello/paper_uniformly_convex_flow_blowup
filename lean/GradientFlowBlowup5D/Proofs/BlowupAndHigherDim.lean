-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import GradientFlowBlowup5D.Proofs.LocalProfile
public import GradientFlowBlowup5D.Proofs.BernsteinCertificate
public import GradientFlowBlowup5D.Proofs.ConvexEnvelope
public import GradientFlowBlowup5D.Proofs.GlobalSmoothing
public import GradientFlowBlowup5D.Proofs.AuxFlux
public import GradientFlowBlowup5D.Proofs.PeriodicLocalization
public import GradientFlowBlowup5D.Proofs.EnergyUniqueness
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib

/-!
# Assembly of Theorem 1.2. Energy Solution, Blowup Rates, Uniqueness, and Extension to $n > 5$ (§5.4)

Combines seven modules (`BernsteinCertificate`, `LocalProfile`, `ConvexEnvelope`,
`GlobalSmoothing`, `AuxFlux`, `PeriodicLocalization`, `EnergyUniqueness`) to establish
`theorem_1_proved` for every dimension $n \ge 5$ with $m = 73$.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Filter Topology

namespace GradientFlowBlowup5D

namespace BlowupAssembly

set_option maxHeartbeats 1600000

/-! ## 1. Basic norm, periodicity, and torus-cell helpers -/

private lemma vecNormSq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecNormSq v := by
  unfold vecNormSq vecInner
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma vecNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

private lemma vecNorm_sq {m : ℕ} (v : Fin m → ℝ) : (vecNorm v) ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

private lemma frobNormSq_nonneg {m n : ℕ} (A : Mat m n) : 0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma norm5Sq_nonneg (x : Fin 5 → ℝ) : 0 ≤ norm5Sq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm5_nonneg (x : Fin 5 → ℝ) : 0 ≤ norm5 x :=
  Real.sqrt_nonneg _

private lemma norm5_sq (x : Fin 5 → ℝ) : (norm5 x) ^ 2 = norm5Sq x :=
  Real.sq_sqrt (norm5Sq_nonneg x)

private lemma vecNormSq_sub_le {m : ℕ} (u v : Fin m → ℝ) :
    vecNormSq (u - v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
  unfold vecNormSq vecInner
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (u a + v a)]

private lemma vecNormSq_split73 (v : Fin 73 → ℝ) :
    vecNormSq v =
      vecNormSq (fun a : Fin 43 => v ⟨a.1, by omega⟩) +
      vecNormSq (fun a : Fin 30 => v ⟨43 + a.1, by omega⟩) := by
  unfold vecNormSq vecInner
  have h := Fin.sum_univ_add (f := fun a : Fin (43 + 30) => v a * v a)
  simpa only [Fin.castAdd, Fin.castLE, Fin.natAdd] using h

private lemma frobNormSq_split73 (A : Mat 73 5) :
    frobNormSq A =
      frobNormSq (fun (a : Fin 43) j => A ⟨a.1, by omega⟩ j) +
      frobNormSq (fun (a : Fin 30) j => A ⟨43 + a.1, by omega⟩ j) := by
  unfold frobNormSq frobInner
  have h := Fin.sum_univ_add (f := fun a : Fin (43 + 30) => ∑ j : Fin 5, A a j * A a j)
  simpa only [Fin.castAdd, Fin.castLE, Fin.natAdd] using h

private lemma vecNorm_le_add_of_sq_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c ^ 2 ≤ a ^ 2 + b ^ 2) : c ≤ a + b := by
  nlinarith [mul_nonneg ha hb]

private lemma periodic_shift_to_torusCell {n : ℕ} (x : Fin n → ℝ) :
    ∃ k : Fin n → ℤ, (fun i => x i + 2 * Real.pi * (k i : ℝ)) ∈ torusCell n := by
  refine ⟨fun i => ⌊(Real.pi - x i) / (2 * Real.pi)⌋, ?_⟩
  intro i _
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hle : (⌊(Real.pi - x i) / (2 * Real.pi)⌋ : ℝ) ≤ (Real.pi - x i) / (2 * Real.pi) :=
    Int.floor_le _
  have hlt : (Real.pi - x i) / (2 * Real.pi) < (⌊(Real.pi - x i) / (2 * Real.pi)⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have h1 : 2 * Real.pi * (⌊(Real.pi - x i) / (2 * Real.pi)⌋ : ℝ) ≤ Real.pi - x i := by
    have := mul_le_mul_of_nonneg_left hle h2pi.le
    rwa [mul_div_cancel₀ _ h2pi.ne'] at this
  have h2 : Real.pi - x i < 2 * Real.pi * ((⌊(Real.pi - x i) / (2 * Real.pi)⌋ : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_left hlt h2pi
    rwa [mul_div_cancel₀ _ h2pi.ne'] at this
  constructor <;> linarith

private lemma addCircle_coe_shift (x : ℝ) (k : ℤ) :
    ((x + 2 * Real.pi * (k : ℝ) : ℝ) : AddCircle (2 * Real.pi)) =
      (x : AddCircle (2 * Real.pi)) := by
  have h : x + 2 * Real.pi * (k : ℝ) = x + k • (2 * Real.pi) := by
    simp [zsmul_eq_mul, mul_comm]
  rw [h, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]

private lemma distToSingSet_periodic {n : ℕ} (hn : 5 ≤ n)
    (x : Fin n → ℝ) (k : Fin n → ℤ) :
    distToSingSet hn (fun i => x i + 2 * Real.pi * (k i : ℝ)) = distToSingSet hn x := by
  unfold distToSingSet
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [addCircle_coe_shift]

private lemma distToSingSet_eq_norm5_on_torusCell (x : Fin 5 → ℝ) (hx : x ∈ torusCell 5) :
    distToSingSet (le_refl 5) x = norm5 x := by
  unfold distToSingSet norm5 norm5Sq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxi : x i ∈ Set.Ioc (-Real.pi) Real.pi := hx i (Set.mem_univ i)
  have habs : |x i| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
    rw [abs_le]
    constructor <;> linarith [hxi.1, hxi.2]
  have hnorm : ‖(x i : AddCircle (2 * Real.pi))‖ = |x i| :=
    (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2 habs
  rw [hnorm, sq_abs]

private lemma distToSingSet_eq_zero_iff_on_torusCell (x : Fin 5 → ℝ) (hx : x ∈ torusCell 5) :
    distToSingSet (le_refl 5) x = 0 ↔ x = 0 := by
  rw [distToSingSet_eq_norm5_on_torusCell x hx]
  constructor
  · intro h
    have hsq : norm5Sq x = 0 := by
      have := congrArg (· ^ 2) h
      simpa [norm5_sq] using this
    funext i
    have hle : (x i) ^ 2 ≤ norm5Sq x :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    change x i = 0
    nlinarith [sq_nonneg (x i)]
  · intro h
    subst h
    simp [norm5, norm5Sq]

private lemma partialX_periodic {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsPeriodic2Pi n f) (j : Fin n) :
    IsPeriodic2Pi n (fun x => partialX f j x) := by
  intro x k
  unfold partialX
  let c : Fin n → ℝ := fun i => 2 * Real.pi * (k i : ℝ)
  have hshift : (fun y => f (y + c)) = f := by
    funext y
    exact hf y k
  have hfd : fderiv ℝ f (x + c) = fderiv ℝ (fun y => f (y + c)) x :=
    (fderiv_comp_add_right c).symm
  rw [hshift] at hfd
  change fderiv ℝ f (x + c) (Pi.single j 1) = fderiv ℝ f x (Pi.single j 1)
  rw [hfd]

private lemma spatialGradAt_periodic {m n : ℕ} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    (hu : IsPeriodic2Pi n u) :
    IsPeriodic2Pi n (spatialGradAt u) := by
  intro x k
  funext a j
  exact partialX_periodic (fun y l => congrFun (hu y l) a) j x k

private lemma measurableSet_torusCell (n : ℕ) : MeasurableSet (torusCell n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private lemma volume_torusCell_lt_top (n : ℕ) : volume (torusCell n) < ⊤ := by
  unfold torusCell
  rw [MeasureTheory.volume_pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Ioc]

/-! ## 2. 5D AM-GM integrability of `|x|^{-p}` for `0 < p < 5` on `torusCell 5` -/

private lemma integrableOn_abs_rpow_Ioc {q : ℝ} (hq : -1 < q) :
    IntegrableOn (fun y : ℝ => |y| ^ q) (Set.Ioc (-Real.pi) Real.pi) volume := by
  have hpos : IntegrableOn (fun y : ℝ => |y| ^ q) (Set.Ioc 0 Real.pi) volume := by
    have h1 : IntervalIntegrable (fun y : ℝ => y ^ q) volume 0 Real.pi :=
      intervalIntegral.intervalIntegrable_rpow' hq
    have h2 : IntegrableOn (fun y : ℝ => y ^ q) (Set.Ioc 0 Real.pi) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).1 h1
    refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioc
    rw [abs_of_pos hy.1]
  have hneg : IntegrableOn (fun y : ℝ => |y| ^ q) (Set.Ioc (-Real.pi) 0) volume := by
    have hmp : MeasurePreserving (fun y : ℝ => -y) volume volume :=
      Measure.measurePreserving_neg volume
    have hIco : IntegrableOn (fun y : ℝ => |y| ^ q) (Set.Ico 0 Real.pi) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact hpos
    have hpre : (fun y : ℝ => -y) ⁻¹' Set.Ico 0 Real.pi = Set.Ioc (-Real.pi) 0 := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (s := Set.Ico 0 Real.pi)).2 hIco
    rw [hpre] at hcomp
    refine hcomp.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [Function.comp_apply, abs_neg]
  have hunion : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) Real.pi_pos.le).symm
  rw [hunion]
  exact hneg.union hpos

private lemma integrableOn_torusCell_prod :
    ∀ (k : ℕ) (g : ℝ → ℝ),
      IntegrableOn g (Set.Ioc (-Real.pi) Real.pi) volume →
      IntegrableOn (fun x : Fin k → ℝ => ∏ i : Fin k, g (x i)) (torusCell k) volume
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact integrableOn_const (by exact (volume_torusCell_lt_top 0).ne)
  | k + 1, g, hg => by
      have ih := integrableOn_torusCell_prod k g hg
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hmp : MeasurePreserving e volume volume :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hprod : Integrable (fun z : ℝ × (Fin k → ℝ) => g z.1 * ∏ i : Fin k, g (z.2 i))
          ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod (volume.restrict (torusCell k))) :=
        hg.mul_prod ih
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
      have hpre : e ⁻¹' (Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell k) = torusCell (k + 1) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_prod, torusCell, Set.mem_univ_pi, e,
          MeasurableEquiv.piFinSuccAbove_apply]
        constructor
        · intro ⟨h0, htail⟩ i
          exact Fin.cases h0 htail i
        · intro hx
          exact ⟨hx 0, fun i => hx (Fin.succ i)⟩
      have hmp_restr : MeasurePreserving e (volume.restrict (torusCell (k + 1)))
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell k)) := by
        rw [← hpre]
        exact hmp.restrict_preimage (measurableSet_Ioc.prod (measurableSet_torusCell k))
      have hcomp := (hmp_restr.integrable_comp_emb e.measurableEmbedding).2 hprod
      refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
      rfl

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      rw [Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma norm5_rpow_le_prod {p : ℝ} (hp : 0 < p) (x : Fin 5 → ℝ)
    (hx : ∀ i : Fin 5, x i ≠ 0) :
    (norm5 x) ^ (-p) ≤ ∏ i : Fin 5, |x i| ^ (-p / 5) := by
  have hsq_pos : 0 < norm5Sq x := by
    have h0 : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero (hx 0)
    have hle : (x 0) ^ 2 ≤ norm5Sq x :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ 0)
    linarith
  have ham : ∏ i : Fin 5, ((x i) ^ 2) ^ ((1 : ℝ) / 5) ≤
      ∑ i : Fin 5, ((1 : ℝ) / 5) * (x i) ^ 2 :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / 5)
      (fun i => (x i) ^ 2) (fun _ _ => by norm_num) (by norm_num) (fun _ _ => sq_nonneg _)
  have hprod_eq : ∏ i : Fin 5, ((x i) ^ 2) ^ ((1 : ℝ) / 5) =
      ∏ i : Fin 5, |x i| ^ ((2 : ℝ) / 5) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← sq_abs (x i), ← Real.rpow_natCast |x i| 2, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hsum_le : ∑ i : Fin 5, ((1 : ℝ) / 5) * (x i) ^ 2 ≤ norm5Sq x := by
    rw [← Finset.mul_sum]
    change ((1 : ℝ) / 5) * norm5Sq x ≤ norm5Sq x
    linarith
  have hle1 : ∏ i : Fin 5, |x i| ^ ((2 : ℝ) / 5) ≤ norm5Sq x := by
    rw [← hprod_eq]
    exact ham.trans hsum_le
  have hprod_pos : 0 < ∏ i : Fin 5, |x i| ^ ((2 : ℝ) / 5) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (abs_pos.mpr (hx i)) _
  have hrpow : (norm5Sq x) ^ (-p / 2) ≤ (∏ i : Fin 5, |x i| ^ ((2 : ℝ) / 5)) ^ (-p / 2) :=
    Real.rpow_le_rpow_of_nonpos hprod_pos hle1 (by linarith)
  have hlhs : (norm5 x) ^ (-p) = (norm5Sq x) ^ (-p / 2) := by
    rw [norm5, Real.sqrt_eq_rpow, ← Real.rpow_mul hsq_pos.le]
    congr 1
    ring
  have hrhs : (∏ i : Fin 5, |x i| ^ ((2 : ℝ) / 5)) ^ (-p / 2) =
      ∏ i : Fin 5, |x i| ^ (-p / 5) := by
    rw [finset_prod_rpow_nonneg _ _ _ (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  rw [hlhs, ← hrhs]
  exact hrpow

private lemma volume_coord_zero_eq_zero {k : ℕ} (i : Fin (k + 1)) :
    volume {x : Fin (k + 1) → ℝ | x i = 0} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  have hpre : {x : Fin (k + 1) → ℝ | x i = 0} = e ⁻¹' ({(0 : ℝ)} ×ˢ Set.univ) := by
    ext x
    simp [e, MeasurableEquiv.piFinSuccAbove_apply]
  rw [hpre, hmp.measure_preimage
    (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma ae_coord_ne_zero_fin5 :
    ∀ᵐ x : Fin 5 → ℝ ∂volume, ∀ i : Fin 5, x i ≠ 0 := by
  rw [MeasureTheory.ae_all_iff]
  intro i
  rw [ae_iff]
  simpa using volume_coord_zero_eq_zero (k := 4) i

private lemma ae_ne_zero_fin5 :
    ∀ᵐ x : Fin 5 → ℝ ∂volume, x ≠ 0 := by
  filter_upwards [ae_coord_ne_zero_fin5] with x hx h0
  exact hx 0 (congrFun h0 0)

private lemma integrableOn_norm5_rpow_torusCell5 {p : ℝ} (hp0 : 0 < p) (hp5 : p < 5) :
    IntegrableOn (fun x : Fin 5 → ℝ => (norm5 x) ^ (-p)) (torusCell 5) volume := by
  have hg : IntegrableOn (fun y : ℝ => |y| ^ (-p / 5)) (Set.Ioc (-Real.pi) Real.pi) volume :=
    integrableOn_abs_rpow_Ioc (by linarith)
  have hdom : IntegrableOn (fun x : Fin 5 → ℝ => ∏ i : Fin 5, |x i| ^ (-p / 5)) (torusCell 5) volume :=
    integrableOn_torusCell_prod 5 (fun y => |y| ^ (-p / 5)) hg
  have hmeas : AEStronglyMeasurable (fun x : Fin 5 → ℝ => (norm5 x) ^ (-p))
      (volume.restrict (torusCell 5)) := by
    have hcont : Continuous (fun x : Fin 5 → ℝ => norm5 x) := by
      unfold norm5 norm5Sq; fun_prop
    exact (hcont.measurable.pow_const (-p)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_of_ae ae_coord_ne_zero_fin5] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm5_nonneg x) _)]
  exact norm5_rpow_le_prod hp0 x hx

/-! ## 3. Periodic spatial integration by parts & time integration by parts -/

private lemma hasDerivAt_insertNth {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : Fin (k + 1)) (y : Fin k → ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => f (j.insertNth (α := fun _ => ℝ) r y))
      (partialX f j (j.insertNth (α := fun _ => ℝ) s y)) s := by
  have hfd : HasFDerivAt f (fderiv ℝ f (j.insertNth (α := fun _ => ℝ) s y))
      (j.insertNth (α := fun _ => ℝ) s y) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  have hins : HasDerivAt (fun r : ℝ => j.insertNth (α := fun _ => ℝ) r y)
      (Pi.single j (1 : ℝ)) s := by
    rw [hasDerivAt_pi]
    intro i
    by_cases hij : i = j
    · subst hij
      simpa [Fin.insertNth_apply_same, Pi.single_eq_same] using hasDerivAt_id' s
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
      simpa [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne hij] using
        hasDerivAt_const s (y i')
  exact hfd.comp_hasDerivAt s hins

private lemma periodic_integral_partialX_eq_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hper : IsPeriodic2Pi n f) (j : Fin n) :
    ∫ x in torusCell n, partialX f j x = 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ k =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j
      have hmp : MeasurePreserving e volume volume :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j
      have hpre : e ⁻¹' (Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell k) = torusCell (k + 1) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_prod, torusCell, Set.mem_univ_pi, e,
          MeasurableEquiv.piFinSuccAbove_apply]
        constructor
        · intro ⟨hj, htail⟩ i
          by_cases hij : i = j
          · subst hij; exact hj
          · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
            exact htail i'
        · intro hx
          exact ⟨hx j, fun i => hx (j.succAbove i)⟩
      have hchg : ∫ x in torusCell (k + 1), partialX f j x =
          ∫ z in Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell k,
            partialX f j (e.symm z) := by
        rw [← hpre]
        simpa [e.symm_apply_apply] using
          hmp.setIntegral_preimage_emb e.measurableEmbedding
            (fun z => partialX f j (e.symm z)) (Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell k)
      rw [hchg]
      have hcont_p : Continuous (fun z : ℝ × (Fin k → ℝ) => partialX f j (e.symm z)) := by
        have hcont_fd : Continuous (fun x => partialX f j x) := by
          unfold partialX
          exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
        have hcont_esym : Continuous (e.symm : ℝ × (Fin k → ℝ) → (Fin (k + 1) → ℝ)) := by
          refine continuous_pi fun i => ?_
          change Continuous (fun z : ℝ × (Fin k → ℝ) =>
            j.insertNth (α := fun _ => ℝ) z.1 z.2 i)
          by_cases hij : i = j
          · subst hij; simpa [Fin.insertNth_apply_same] using continuous_fst
          · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
            simpa [Fin.insertNth_apply_succAbove, Function.comp_def] using
              (continuous_apply i').comp (continuous_snd : Continuous (Prod.snd : ℝ × (Fin k → ℝ) → Fin k → ℝ))
        exact hcont_fd.comp hcont_esym
      have hcomp_set : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ
          (Set.pi Set.univ fun _ : Fin k => Set.Icc (-Real.pi) Real.pi)) :=
        isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have hsub : Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell k ⊆
          Set.Icc (-Real.pi) Real.pi ×ˢ
            (Set.pi Set.univ fun _ : Fin k => Set.Icc (-Real.pi) Real.pi) :=
        Set.prod_mono Set.Ioc_subset_Icc_self
          (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
      have hint : IntegrableOn (fun z : ℝ × (Fin k → ℝ) => partialX f j (e.symm z))
          (Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell k) volume :=
        (hcont_p.continuousOn.integrableOn_compact hcomp_set).mono_set hsub
      have hint_prod : Integrable (fun z : ℝ × (Fin k → ℝ) => partialX f j (e.symm z))
          ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod (volume.restrict (torusCell k))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint
      change ∫ z, partialX f j (e.symm z) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell k)) = 0
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint_prod]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      rw [← intervalIntegral.integral_of_le hpi_le]
      have hftc : ∫ s in (-Real.pi)..Real.pi,
          partialX f j (j.insertNth (α := fun _ => ℝ) s y) =
          f (j.insertNth (α := fun _ => ℝ) Real.pi y) -
          f (j.insertNth (α := fun _ => ℝ) (-Real.pi) y) := by
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => f (j.insertNth (α := fun _ => ℝ) s y))
          (fun s _ => hasDerivAt_insertNth hf j y s)
          ((hcont_p.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      have heq_e : (fun s => partialX f j (e.symm (s, y))) =
          (fun s => partialX f j (j.insertNth (α := fun _ => ℝ) s y)) := rfl
      rw [heq_e, hftc]
      let k1 : Fin (k + 1) → ℤ := Pi.single j (1 : ℤ)
      have hshift : j.insertNth (α := fun _ => ℝ) Real.pi y =
          fun i => j.insertNth (α := fun _ => ℝ) (-Real.pi) y i +
            2 * Real.pi * (k1 i : ℝ) := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp [k1, Fin.insertNth_apply_same, Pi.single_eq_same]
          ring
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
          simp [k1, Fin.insertNth_apply_succAbove]
      rw [hshift, hper _ k1, sub_self]

private lemma partialX_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin n) (x : Fin n → ℝ) :
    partialX (fun y => f y * g y) j x = partialX f j x * g x + f x * partialX g j x := by
  unfold partialX
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.mul
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (f * g) x (Pi.single j 1) = _
  rw [h]
  simp [mul_comm]
  ring

private lemma periodic_ibp_spatial {n : ℕ} {f ψ : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hψ : ContDiff ℝ ∞ ψ)
    (hf_per : IsPeriodic2Pi n f) (hψ_per : IsPeriodic2Pi n ψ) (j : Fin n) :
    ∫ x in torusCell n, partialX f j x * ψ x =
      -(∫ x in torusCell n, f x * partialX ψ j x) := by
  have hprod_sm : ContDiff ℝ ∞ (fun y => f y * ψ y) := hf.mul hψ
  have hprod_per : IsPeriodic2Pi n (fun y => f y * ψ y) := fun x k => by
    simp only [hf_per x k, hψ_per x k]
  have hzero := periodic_integral_partialX_eq_zero hprod_sm hprod_per j
  have hcont1 : Continuous (fun x => partialX f j x * ψ x) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hψ.continuous
  have hcont2 : Continuous (fun x => f x * partialX ψ j x) :=
    hf.continuous.mul ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : torusCell n ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (-Real.pi) Real.pi :=
    Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self
  have hi1 : IntegrableOn (fun x => partialX f j x * ψ x) (torusCell n) volume :=
    (hcont1.continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hi2 : IntegrableOn (fun x => f x * partialX ψ j x) (torusCell n) volume :=
    (hcont2.continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hsum : ∫ x in torusCell n, partialX (fun y => f y * ψ y) j x =
      (∫ x in torusCell n, partialX f j x * ψ x) +
      (∫ x in torusCell n, f x * partialX ψ j x) := by
    rw [← MeasureTheory.integral_add hi1 hi2]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_torusCell n) fun x _ => ?_
    exact partialX_mul hf hψ j x
  linarith

/-! ## 4. Smoothness and continuity helpers for slices and gradients -/

private lemma contDiffOn_slice_time {n m : ℕ}
    {u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)} {S : Set ((Fin n → ℝ) × ℝ)}
    (hu : ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2) S)
    {t : ℝ} (hopen : ∀ x : Fin n → ℝ, S ∈ 𝓝 (x, t)) :
    ContDiff ℝ ∞ (fun x => u x t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 : ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2) (x, t) :=
    hu.contDiffAt (hopen x)
  have h2 : ContDiffAt ℝ ∞ (fun y : Fin n → ℝ => (y, t)) x :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  exact h1.comp x h2

private lemma contDiffOn_slice_space {n m : ℕ}
    {u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)} {S : Set ((Fin n → ℝ) × ℝ)}
    (hu : ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2) S)
    (x : Fin n → ℝ) {a b : ℝ} (hab : ∀ t ∈ Set.Icc a b, S ∈ 𝓝 (x, t)) :
    ContDiffOn ℝ ∞ (fun t => u x t) (Set.Icc a b) := by
  intro t ht
  have h1 : ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2) (x, t) :=
    hu.contDiffAt (hab t ht)
  have h2 : ContDiffAt ℝ ∞ (fun s : ℝ => (x, s)) t :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  exact (h1.comp t h2).contDiffWithinAt

private lemma contDiffOn_spatialGrad_on_Ioo {n m : ℕ}
    {u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)} {S : Set ((Fin n → ℝ) × ℝ)}
    (hu : ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2) S)
    (hopen : ∀ p : (Fin n → ℝ) × ℝ, p.2 ∈ Set.Ioo (-1 : ℝ) 0 → S ∈ 𝓝 p) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ => spatialGradAt (fun y => u y p.2) p.1)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
  intro p hp
  have hp_open : S ∈ 𝓝 p := hopen p hp.2
  have hu_at : ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × ℝ => u q.1 q.2) p :=
    hu.contDiffAt hp_open
  have hfd_cont : ContinuousAt
      (fderiv ℝ (fun q : (Fin n → ℝ) × ℝ => u q.1 q.2)) p :=
    (hu_at.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt
  have hEq : (fun q : (Fin n → ℝ) × ℝ => spatialGradAt (fun y => u y q.2) q.1) =ᶠ[𝓝 p]
      (fun q : (Fin n → ℝ) × ℝ => fun (a : Fin m) (j : Fin n) =>
        (fderiv ℝ (fun r : (Fin n → ℝ) × ℝ => u r.1 r.2) q (Pi.single j 1, 0)) a) := by
    have hdiff_ev : ∀ᶠ q in 𝓝 p,
        DifferentiableAt ℝ (fun r : (Fin n → ℝ) × ℝ => u r.1 r.2) q := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hp] with q hq
      exact (hu.contDiffAt (hopen q hq.2)).differentiableAt (by simp)
    filter_upwards [hdiff_ev] with q hq
    funext a j
    unfold spatialGradAt partialX
    have hproj : HasFDerivAt (fun v : Fin m → ℝ => v a)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a) (u q.1 q.2) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a).hasFDerivAt
    have hinj : HasFDerivAt (fun y : Fin n → ℝ => (y, q.2))
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    have hcomp := (hproj.comp q hq.hasFDerivAt).comp q.1 hinj
    change fderiv ℝ (((fun v : Fin m → ℝ => v a) ∘ fun r : (Fin n → ℝ) × ℝ => u r.1 r.2) ∘
      fun y : Fin n → ℝ => (y, q.2)) q.1 (Pi.single j 1) = _
    rw [hcomp.fderiv]
    simp
  have hcont_rhs : ContinuousAt
      (fun q : (Fin n → ℝ) × ℝ => fun (a : Fin m) (j : Fin n) =>
        (fderiv ℝ (fun r : (Fin n → ℝ) × ℝ => u r.1 r.2) q (Pi.single j 1, 0)) a) p := by
    rw [continuousAt_pi]
    intro a
    rw [continuousAt_pi]
    intro j
    exact (continuous_apply a).continuousAt.comp (hfd_cont.clm_apply continuousAt_const)
  exact (hcont_rhs.congr hEq.symm).continuousWithinAt

private lemma heatMode_contDiff (α : Fin 30) :
    ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => heatMode α p.1 p.2) := by
  unfold heatMode
  split_ifs
  · exact ((contDiff_const.mul contDiff_snd).exp).mul
      ((ContDiff.sum fun i _ => contDiff_const.mul
        ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) i).comp contDiff_fst)).cos)
  · exact ((contDiff_const.mul contDiff_snd).exp).mul
      ((ContDiff.sum fun i _ => contDiff_const.mul
        ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) i).comp contDiff_fst)).sin)

private lemma heatGradZ_continuous :
    Continuous (fun p : (Fin 5 → ℝ) × ℝ => heatGradZ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  have hsm : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => fun α : Fin 30 => heatMode α p.1 p.2) Set.univ :=
    (contDiff_pi.mpr heatMode_contDiff).contDiffOn
  intro p
  have hfd_cont : ContinuousAt
      (fderiv ℝ (fun q : (Fin 5 → ℝ) × ℝ => fun α : Fin 30 => heatMode α q.1 q.2)) p :=
    ((hsm.contDiffAt Filter.univ_mem).fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt
  have hEq : (fun q : (Fin 5 → ℝ) × ℝ => heatGradZ q.1 q.2) =
      (fun q : (Fin 5 → ℝ) × ℝ => fun (α : Fin 30) (j : Fin 5) =>
        (fderiv ℝ (fun r : (Fin 5 → ℝ) × ℝ => fun β : Fin 30 => heatMode β r.1 r.2) q
          (Pi.single j 1, 0)) α) := by
    funext q α j
    unfold heatGradZ spatialGradAt partialX
    have hdiff : DifferentiableAt ℝ (fun r : (Fin 5 → ℝ) × ℝ => fun β : Fin 30 => heatMode β r.1 r.2) q :=
      (contDiff_pi.mpr heatMode_contDiff).differentiable (by simp) q
    have hproj : HasFDerivAt (fun v : Fin 30 → ℝ => v α)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 30 => ℝ) α)
        (fun β => heatMode β q.1 q.2) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 30 => ℝ) α).hasFDerivAt
    have hinj : HasFDerivAt (fun y : Fin 5 → ℝ => (y, q.2))
        (ContinuousLinearMap.inl ℝ (Fin 5 → ℝ) ℝ) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    have hcomp := (hproj.comp q hdiff.hasFDerivAt).comp q.1 hinj
    change fderiv ℝ (((fun v : Fin 30 → ℝ => v α) ∘
      fun r : (Fin 5 → ℝ) × ℝ => fun β : Fin 30 => heatMode β r.1 r.2) ∘
      fun y : Fin 5 → ℝ => (y, q.2)) q.1 (Pi.single j 1) = _
    rw [hcomp.fderiv]
    simp
  rw [hEq]
  refine continuousAt_pi.mpr fun α => continuousAt_pi.mpr fun j => ?_
  exact (continuous_apply α).continuousAt.comp (hfd_cont.clm_apply continuousAt_const)

/-! ## 5. Five-dimensional assembly (`theorem_1_dim5_assembly`) -/

private theorem theorem_1_dim5_assembly :
    ∃ (lam Lam : ℝ) (F : Mat 73 5 → ℝ)
      (u₀ : (Fin 5 → ℝ) → (Fin 73 → ℝ))
      (u : (Fin 5 → ℝ) → ℝ → (Fin 73 → ℝ)),
      IsUniformlyConvexDensity 73 5 F lam Lam ∧
      ContDiff ℝ ∞ u₀ ∧
      IsPeriodic2Pi 5 u₀ ∧
      IsEnergySolution 73 5 F u₀ u ∧
      ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => u p.1 p.2)
        {p : (Fin 5 → ℝ) × ℝ |
          p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(distToSingSet (le_refl 5) p.1 = 0 ∧ p.2 = 0)} ∧
      (∃ (c₁ C₁ t₀ : ℝ), 0 < c₁ ∧ c₁ ≤ C₁ ∧ -1 ≤ t₀ ∧ t₀ < 0 ∧
        ∀ t ∈ Set.Ioo t₀ 0,
          (∃ x : Fin 5 → ℝ, c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ vecNorm (u x t)) ∧
          (∀ x : Fin 5 → ℝ, vecNorm (u x t) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200))) ∧
      (∃ (c₂ C₂ r₀ : ℝ), 0 < c₂ ∧ c₂ ≤ C₂ ∧ 0 < r₀ ∧
        ∀ x : Fin 5 → ℝ, 0 < distToSingSet (le_refl 5) x → distToSingSet (le_refl 5) x < r₀ →
          c₂ * (distToSingSet (le_refl 5) x) ^ (-(1 : ℝ) / 100) ≤ vecNorm (u x 0) ∧
          vecNorm (u x 0) ≤ C₂ * (distToSingSet (le_refl 5) x) ^ (-(1 : ℝ) / 100)) := by
  -- Step 1: Local 5D profile
  obtain ⟨U, P, G, Tcorr, hU_sm, hP_sm, hG_sm, hT_sm, hDU, hdivG, hTcorr, hcross, hparity,
    ⟨C_U, hC_U_pos, hU_bds⟩, ⟨c₀, c₁_loc, hc₀_pos, hc₁_pos, hU_term, hU_blow⟩⟩ :=
    exists_local_profile_5d
  -- Step 2: Bernstein cone certificate -> convex envelope H
  obtain ⟨Jp, Lp, Ap, hJ, hL, hA, hpos_cert, hapos_cert⟩ := lemma_2_cone_certificate_proved
  obtain ⟨H, ε, CH, Uopen, hε, hH_hom, hH_conv, hH_bdd, hUopen, hP_in, hH_sm, hDH⟩ :=
    exists_convex_envelope P G hP_sm hG_sm hcross
      ⟨Jp, Lp, Ap, hJ, hL, hA,
        fun s hs b hb => ⟨(hpos_cert s hs b hb).1, (hpos_cert s hs b hb).2.1⟩,
        hapos_cert⟩
  -- Step 3: Global uniformly convex smoothing F₀
  let B1 : Set (Fin 5 → ℝ) := {w : Fin 5 → ℝ | norm5Sq w ≤ 1}
  have hB1_compact : IsCompact B1 := by
    have hclosed : IsClosed B1 :=
      isClosed_le (by unfold norm5Sq; fun_prop) continuous_const
    have hsub : B1 ⊆ Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-1 : ℝ) 1 := by
      intro w hw i _
      have hi : (w i) ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)).trans hw
      rw [Set.mem_Icc]
      constructor <;> nlinarith
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  let Kcone : Set (Mat 43 5) := P '' B1
  have hKcone_compact : IsCompact Kcone := hB1_compact.image hP_sm.continuous
  have hKcone_nonzero : ∀ X ∈ Kcone, 0 < frobNormSq X := by
    rintro X ⟨w, hw, rfl⟩
    exact (hP_in w hw).2
  have hKcone_sub : Kcone ⊆ Uopen := by
    rintro X ⟨w, hw, rfl⟩
    exact (hP_in w hw).1
  let β₀ : ℝ := (2 : ℝ) ^ (-gammaR / 2)
  have hβ₀_pos : 0 < β₀ := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨lam₀, Lam₀, F₀, hF₀, hF₀_zero, hF₀_rays⟩ :=
    exists_global_uniformly_convex_smoothing H ε hε hH_hom hH_conv ⟨CH, hH_bdd⟩
      Kcone hKcone_compact hKcone_nonzero Uopen hUopen hKcone_sub hH_sm β₀ hβ₀_pos
  have hF₀_realize : ∀ x t, norm5Sq x ≤ 1 → -1 ≤ t → t < 0 →
      fluxOf F₀ (spatialGradAt (fun y => U y t) x) = (rhoVal x t / 2) • G (simVec x t) := by
    intro x t hx ht1 ht0
    have hpos : 0 < norm5Sq x - t := by linarith [norm5Sq_nonneg x]
    have hle2 : norm5Sq x - t ≤ 2 := by linarith
    have hsim_sq : norm5Sq (simVec x t) ≤ 1 := by
      have hsum : norm5Sq (simVec x t) = norm5Sq x / (norm5Sq x - t) := by
        change ∑ i : Fin 5, (x i / Real.sqrt (norm5Sq x - t)) ^ 2 = norm5Sq x / (norm5Sq x - t)
        simp_rw [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
        rfl
      rw [hsum, div_le_one hpos]
      linarith
    have hPmem : P (simVec x t) ∈ Kcone := ⟨simVec x t, hsim_sq, rfl⟩
    have hbeta : β₀ ≤ rhoVal x t := by
      unfold β₀ rhoVal
      have hg_neg : -gammaR / 2 ≤ 0 := by unfold gammaR gammaQ; norm_num
      exact Real.rpow_le_rpow_of_nonpos hpos hle2 hg_neg
    rw [hDU x t hpos, hF₀_rays (P (simVec x t)) hPmem (rhoVal x t) hbeta, hDH (simVec x t) hsim_sq]
    congr 1
    ring
  -- Step 4: Periodic localization on T^5
  obtain ⟨lam, Lam, Kheat, F₅, u₀, u, hK_pos, hF₅, hu₀_sm, hu₀_per, hu_per, hu_sm, hu_init,
    hu_pde, hu_inner, hu_heat, ⟨M, hM_pos, hM_outer, hM_heat, _hM_inner_bd⟩⟩ :=
    exists_periodic_localization_5d U P G Tcorr hU_sm hP_sm hG_sm hT_sm hDU hdivG hTcorr hparity
      lam₀ Lam₀ F₀ hF₀ hF₀_zero hF₀_realize
      (fun g h1 h2 h3 => lemma_3_aux_flux_proved g h1 h2 h3)
  -- Helper: openness of smooth region S5 at points away from (0,0) on torusCell 5
  let S5 : Set ((Fin 5 → ℝ) × ℝ) :=
    {p : (Fin 5 → ℝ) × ℝ |
      p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(distToSingSet (le_refl 5) p.1 = 0 ∧ p.2 = 0)}
  have hS5_open_Ioo : ∀ p : (Fin 5 → ℝ) × ℝ, p.2 ∈ Set.Ioo (-1 : ℝ) 0 → S5 ∈ 𝓝 p := by
    intro p hp
    have hsub : (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 : Set ((Fin 5 → ℝ) × ℝ)) ⊆ S5 := by
      rintro ⟨x, t⟩ ⟨_, ht⟩
      exact ⟨⟨ht.1.le, ht.2.le⟩, fun ⟨_, ht0⟩ => ht.2.ne ht0⟩
    exact Filter.mem_of_superset
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨Set.mem_univ p.1, hp⟩) hsub
  -- Compact bound on heatGradZ on [-π, π]^5 × [-1, 0]
  have hMZ : ∃ M_Z : ℝ, 0 ≤ M_Z ∧ ∀ x ∈ torusCell 5, ∀ t ∈ Set.Icc (-1 : ℝ) 0,
      frobNormSq (Kheat • heatGradZ x t) ≤ M_Z := by
    let Bbox : Set ((Fin 5 → ℝ) × ℝ) :=
      (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-Real.pi) Real.pi) ×ˢ Set.Icc (-1 : ℝ) 0
    have hBbox : IsCompact Bbox :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
    have hcont : Continuous (fun p : (Fin 5 → ℝ) × ℝ => frobNormSq (Kheat • heatGradZ p.1 p.2)) := by
      unfold frobNormSq frobInner
      have hc : Continuous (fun p : (Fin 5 → ℝ) × ℝ => Kheat • heatGradZ p.1 p.2) :=
        heatGradZ_continuous.const_smul Kheat
      fun_prop
    obtain ⟨M_Z, hM_Z⟩ := hBbox.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M_Z 0, le_max_right _ _, fun x hx t ht => ?_⟩
    have hmem : (x, t) ∈ Bbox := ⟨fun i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i)), ht⟩
    have h1 := hM_Z (x, t) hmem
    rw [Real.norm_of_nonneg (frobNormSq_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨M_Z, hM_Z_nonneg, hMZ_bd⟩ := hMZ
  -- Pointwise dominating bounds for u and Du on torusCell 5 \ {0} for all t ∈ [-1, 0]
  let Du : (Fin 5 → ℝ) → ℝ → Mat 73 5 := fun x t => spatialGradAt (fun y => u y t) x
  have hu_dom : ∀ x ∈ torusCell 5, x ≠ 0 → ∀ t ∈ Set.Icc (-1 : ℝ) 0,
      vecNormSq (u x t) ≤ M ^ 2 + C_U ^ 2 * (norm5 x) ^ (-(2 : ℝ) / 100) := by
    intro x hx hx0 t ht
    by_cases hfar : 1 / 4 ≤ norm5Sq x
    · have h1 := (hM_outer x hx t ht hfar).1
      have hsq : vecNormSq (u x t) ≤ M ^ 2 := by
        rw [← vecNorm_sq]
        nlinarith [vecNorm_nonneg (u x t)]
      have h2 : 0 ≤ C_U ^ 2 * (norm5 x) ^ (-(2 : ℝ) / 100) := by
        exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm5_nonneg x) _)
      linarith
    · push Not at hfar
      have hle1 : norm5Sq x ≤ 1 := by linarith
      have hsq_pos : 0 < norm5Sq x := by
        by_contra hle0
        push Not at hle0
        have h0 : norm5Sq x = 0 := le_antisymm hle0 (norm5Sq_nonneg x)
        apply hx0
        funext i
        have hi : (x i) ^ 2 ≤ norm5Sq x :=
          Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        change x i = 0
        nlinarith [sq_nonneg (x i)]
      have hw_pos : 0 < norm5Sq x - t := by linarith [ht.2]
      have hsplit := vecNormSq_split73 (u x t)
      have h43 : (fun a : Fin 43 => u x t ⟨a.1, by omega⟩) = U x t := by
        funext a
        exact hu_inner x (by linarith) t ht (fun h => hx0 h.1) a
      have hU_bd := (hU_bds x t hle1 ht.1 ht.2 hw_pos).2 hsq_pos |>.1
      have hU_sq : vecNormSq (U x t) ≤ C_U ^ 2 * (norm5 x) ^ (-(2 : ℝ) / 100) := by
        rw [← vecNorm_sq]
        have h1 : (vecNorm (U x t)) ^ 2 ≤ (C_U * (norm5 x) ^ (1 - gammaR)) ^ 2 := by
          nlinarith [vecNorm_nonneg (U x t),
            mul_nonneg hC_U_pos.le (Real.rpow_nonneg (norm5_nonneg x) (1 - gammaR))]
        have hpow : ((norm5 x) ^ (1 - gammaR)) ^ 2 = (norm5 x) ^ (-(2 : ℝ) / 100) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm5_nonneg x)]
          congr 1
          unfold gammaR gammaQ
          norm_num
        rw [mul_pow, hpow] at h1
        exact h1
      have h30_sq : vecNormSq (fun a : Fin 30 => u x t ⟨43 + a.1, by omega⟩) ≤ M ^ 2 := by
        rw [← vecNorm_sq]
        have h30 := hM_heat x t ht
        nlinarith [vecNorm_nonneg (fun a : Fin 30 => u x t ⟨43 + a.1, by omega⟩)]
      rw [hsplit, h43]
      linarith
  have hDu_dom : ∀ x ∈ torusCell 5, x ≠ 0 → ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
      frobNormSq (Du x t) ≤ M ^ 2 + M_Z + C_U ^ 2 * (norm5 x) ^ (-(202 : ℝ) / 100) := by
    intro x hx hx0 t ht
    have ht_cc : t ∈ Set.Icc (-1 : ℝ) 0 := ⟨ht.1.le, ht.2.le⟩
    by_cases hfar : 1 / 4 ≤ norm5Sq x
    · have h1 := (hM_outer x hx t ht_cc hfar).2
      have hsq : frobNormSq (Du x t) ≤ M ^ 2 := by
        have := Real.sq_sqrt (frobNormSq_nonneg (Du x t))
        nlinarith [Real.sqrt_nonneg (frobNormSq (Du x t))]
      have h2 : 0 ≤ C_U ^ 2 * (norm5 x) ^ (-(202 : ℝ) / 100) :=
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm5_nonneg x) _)
      linarith
    · push Not at hfar
      have hle1 : norm5Sq x ≤ 1 := by linarith
      have hsq_pos : 0 < norm5Sq x := by
        by_contra hle0
        push Not at hle0
        have h0 : norm5Sq x = 0 := le_antisymm hle0 (norm5Sq_nonneg x)
        apply hx0
        funext i
        have hi : (x i) ^ 2 ≤ norm5Sq x :=
          Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        change x i = 0
        nlinarith [sq_nonneg (x i)]
      have hw_pos : 0 < norm5Sq x - t := by linarith [ht.2]
      have hball_open : IsOpen {y : Fin 5 → ℝ | norm5Sq y < 1 / 4} :=
        isOpen_lt (by unfold norm5Sq; fun_prop) continuous_const
      have hball_nhds : {y : Fin 5 → ℝ | norm5Sq y < 1 / 4} ∈ 𝓝 x := hball_open.mem_nhds hfar
      have h43_grad : (fun (a : Fin 43) (j : Fin 5) => Du x t ⟨a.1, by omega⟩ j) =
          spatialGradAt (fun y => U y t) x := by
        funext a j
        unfold Du spatialGradAt partialX
        have hev : (fun y => u y t ⟨a.1, by omega⟩) =ᶠ[𝓝 x] (fun y => U y t a) := by
          filter_upwards [hball_nhds] with y hy
          exact hu_inner y hy.le t ht_cc (fun h => ht.2.ne h.2) a
        rw [hev.fderiv_eq]
      have h30_grad : (fun (a : Fin 30) (j : Fin 5) => Du x t ⟨43 + a.1, by omega⟩ j) =
          Kheat • heatGradZ x t := by
        funext a j
        unfold Du heatGradZ spatialGradAt partialX
        have heq : (fun y => u y t ⟨43 + a.1, by omega⟩) =
            (fun y => Kheat * heatMode a y t) := by
          funext y
          exact hu_heat y t ht_cc a
        rw [heq]
        have hdiff : DifferentiableAt ℝ (fun y => heatMode a y t) x :=
          ((heatMode_contDiff a).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
        have hfd := (hdiff.hasFDerivAt.const_mul Kheat).fderiv
        rw [hfd]
        simp [Pi.smul_apply, smul_eq_mul]
      have hDU_bd := (hU_bds x t hle1 ht_cc.1 ht_cc.2 hw_pos).2 hsq_pos |>.2.1
      have hDU_sq : frobNormSq (spatialGradAt (fun y => U y t) x) ≤
          C_U ^ 2 * (norm5 x) ^ (-(202 : ℝ) / 100) := by
        have hsq := Real.sq_sqrt (frobNormSq_nonneg (spatialGradAt (fun y => U y t) x))
        have h1 : frobNormSq (spatialGradAt (fun y => U y t) x) ≤
            (C_U * (norm5 x) ^ (-gammaR)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (frobNormSq (spatialGradAt (fun y => U y t) x)),
            mul_nonneg hC_U_pos.le (Real.rpow_nonneg (norm5_nonneg x) (-gammaR))]
        have hpow : ((norm5 x) ^ (-gammaR)) ^ 2 = (norm5 x) ^ (-(202 : ℝ) / 100) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm5_nonneg x)]
          congr 1
          unfold gammaR gammaQ
          norm_num
        rw [mul_pow, hpow] at h1
        exact h1
      have hsplit := frobNormSq_split73 (Du x t)
      rw [hsplit, h43_grad, h30_grad]
      have hZ := hMZ_bd x hx t ht_cc
      nlinarith [sq_nonneg M]
  -- Integrability of the two dominating bounds on torusCell 5
  have hdom_u_int : IntegrableOn
      (fun x : Fin 5 → ℝ => M ^ 2 + C_U ^ 2 * (norm5 x) ^ (-(2 : ℝ) / 100))
      (torusCell 5) volume := by
    refine (integrableOn_const (volume_torusCell_lt_top 5).ne).add ?_
    have h := integrableOn_norm5_rpow_torusCell5 (p := (2 : ℝ) / 100) (by norm_num) (by norm_num)
    have heq : (-(2 : ℝ) / 100) = -((2 : ℝ) / 100) := by ring
    rw [heq]
    exact h.const_mul (C_U ^ 2)
  have hdom_Du_int : IntegrableOn
      (fun x : Fin 5 → ℝ => M ^ 2 + M_Z + C_U ^ 2 * (norm5 x) ^ (-(202 : ℝ) / 100))
      (torusCell 5) volume := by
    refine (integrableOn_const (volume_torusCell_lt_top 5).ne).add ?_
    have h := integrableOn_norm5_rpow_torusCell5 (p := (202 : ℝ) / 100) (by norm_num) (by norm_num)
    have heq : (-(202 : ℝ) / 100) = -((202 : ℝ) / 100) := by ring
    rw [heq]
    exact h.const_mul (C_U ^ 2)
  -- Measurability of u(·, t) on torusCell 5 for every t ∈ [-1, 0]
  have hu_meas_slice : ∀ t ∈ Set.Icc (-1 : ℝ) 0,
      AEStronglyMeasurable (fun x : Fin 5 → ℝ => u x t) (volume.restrict (torusCell 5)) := by
    intro t ht
    have hcont_on : ContinuousOn (fun x : Fin 5 → ℝ => u x t) (torusCell 5 \ {0}) := by
      have hsub : (fun x : Fin 5 → ℝ => (x, t)) '' (torusCell 5 \ {0}) ⊆ S5 := by
        rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
        exact ⟨ht, fun ⟨hd, _⟩ => hx0 ((distToSingSet_eq_zero_iff_on_torusCell x hx).1 hd)⟩
      exact hu_sm.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => hsub ⟨x, hx, rfl⟩)
    have hmeas_diff : MeasurableSet (torusCell 5 \ {0}) :=
      (measurableSet_torusCell 5).diff (measurableSet_singleton 0)
    have h1 : AEStronglyMeasurable (fun x : Fin 5 → ℝ => u x t)
        (volume.restrict (torusCell 5 \ {0})) :=
      hcont_on.aestronglyMeasurable hmeas_diff
    have hrestrict_eq : volume.restrict (torusCell 5 \ {0}) = volume.restrict (torusCell 5) := by
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      constructor
      · rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty]
      · have hsub : torusCell 5 \ (torusCell 5 \ {0}) ⊆ {(0 : Fin 5 → ℝ)} := by
          intro x hx
          simp only [Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hx
          exact hx.2 hx.1
        refine measure_mono_null hsub ?_
        have hae := ae_ne_zero_fin5
        rw [ae_iff] at hae
        simp at hae ⊢
    rwa [← hrestrict_eq]
  -- Assemble IsEnergySolution 73 5 F₅ u₀ u
  have hEnergy5 : IsEnergySolution 73 5 F₅ u₀ u := by
    refine ⟨Du, hu_per, fun t ht => spatialGradAt_periodic (hu_per t ht), ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    -- (a) u(·, t) ∈ L^2(T^5) for each t ∈ [-1, 0]
    · intro t ht
      refine ⟨hu_meas_slice t ht, ?_⟩
      have hcont_norm : Continuous (fun v : Fin 73 → ℝ => vecNormSq v) := by
        unfold vecNormSq vecInner; fun_prop
      have hmeas_sq : AEStronglyMeasurable (fun x => vecNormSq (u x t))
          (volume.restrict (torusCell 5)) :=
        hcont_norm.comp_aestronglyMeasurable (hu_meas_slice t ht)
      refine hdom_u_int.mono' hmeas_sq ?_
      filter_upwards [ae_restrict_mem (measurableSet_torusCell 5),
        ae_restrict_of_ae ae_ne_zero_fin5] with x hx hx0
      rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
      exact hu_dom x hx hx0 t ht
    -- (b) u ∈ C([-1, 0]; L^2(T^5)) via Dominated Convergence
    · intro t ht ε hε
      have htend : Tendsto (fun s => ∫ x in torusCell 5, vecNormSq (u x s - u x t))
          (𝓝[Set.Icc (-1 : ℝ) 0] t) (𝓝 0) := by
        have hzero_int : (0 : ℝ) = ∫ _ in torusCell 5, (0 : ℝ) := by simp
        conv_rhs => rw [hzero_int]
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun x => 4 * (M ^ 2 + C_U ^ 2 * (norm5 x) ^ (-(2 : ℝ) / 100))) ?_ ?_ ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with s hs
          have hcont_norm : Continuous (fun v : Fin 73 → ℝ => vecNormSq v) := by
            unfold vecNormSq vecInner; fun_prop
          exact hcont_norm.comp_aestronglyMeasurable
            ((hu_meas_slice s hs).sub (hu_meas_slice t ht))
        · filter_upwards [self_mem_nhdsWithin] with s hs
          filter_upwards [ae_restrict_mem (measurableSet_torusCell 5),
            ae_restrict_of_ae ae_ne_zero_fin5] with x hx hx0
          rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
          have h1 := vecNormSq_sub_le (u x s) (u x t)
          have h2 := hu_dom x hx hx0 s hs
          have h3 := hu_dom x hx hx0 t ht
          linarith
        · exact hdom_u_int.const_mul 4
        · filter_upwards [ae_restrict_mem (measurableSet_torusCell 5),
            ae_restrict_of_ae ae_ne_zero_fin5] with x hx hx0
          have hmem : (x, t) ∈ S5 :=
            ⟨ht, fun ⟨hd, _⟩ => hx0 ((distToSingSet_eq_zero_iff_on_torusCell x hx).1 hd)⟩
          have hu_cont_t : Tendsto (fun s => u x s) (𝓝[Set.Icc (-1 : ℝ) 0] t) (𝓝 (u x t)) := by
            have h1 := hu_sm.continuousOn (x, t) hmem
            have hmap : Tendsto (fun s : ℝ => (x, s)) (𝓝[Set.Icc (-1 : ℝ) 0] t) (𝓝[S5] (x, t)) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨(continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds, ?_⟩
              filter_upwards [self_mem_nhdsWithin] with s hs
              exact ⟨hs, fun ⟨hd, _⟩ => hx0 ((distToSingSet_eq_zero_iff_on_torusCell x hx).1 hd)⟩
            exact (hu_sm.continuousOn (x, t) hmem).tendsto.comp hmap
          have hcont_norm : Continuous (fun v : Fin 73 → ℝ => vecNormSq v) := by
            unfold vecNormSq vecInner; fun_prop
          have hsub : Tendsto (fun s => u x s - u x t) (𝓝[Set.Icc (-1 : ℝ) 0] t) (𝓝 0) := by
            simpa [sub_self] using hu_cont_t.sub (tendsto_const_nhds (x := u x t))
          have hcomp := (hcont_norm.tendsto 0).comp hsub
          have hzero : vecNormSq (0 : Fin 73 → ℝ) = 0 := by simp [vecNormSq, vecInner]
          rw [hzero] at hcomp
          exact hcomp
      rw [Metric.tendsto_nhdsWithin_nhds] at htend
      obtain ⟨δ, hδ, hball⟩ := htend ε hε
      refine ⟨δ, hδ, fun s hs hst => ?_⟩
      have h1 := hball hs (by simpa [Real.dist_eq] using hst)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (MeasureTheory.setIntegral_nonneg (measurableSet_torusCell 5)
          fun x _ => vecNormSq_nonneg _)] at h1
      exact h1
    -- (c) u measurable on torusCell 5 × (-1, 0)
    · have hsub : torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆ S5 := by
        rintro ⟨x, t⟩ ⟨_, ht⟩
        exact ⟨⟨ht.1.le, ht.2.le⟩, fun ⟨_, ht0⟩ => ht.2.ne ht0⟩
      exact (hu_sm.continuousOn.mono hsub).aestronglyMeasurable
        ((measurableSet_torusCell 5).prod measurableSet_Ioo)
    -- (d) |u|^2 integrable on torusCell 5 × (-1, 0)
    · have hsub : torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆ S5 := by
        rintro ⟨x, t⟩ ⟨_, ht⟩
        exact ⟨⟨ht.1.le, ht.2.le⟩, fun ⟨_, ht0⟩ => ht.2.ne ht0⟩
      have hcont_norm : Continuous (fun v : Fin 73 → ℝ => vecNormSq v) := by
        unfold vecNormSq vecInner; fun_prop
      have hmeas : AEStronglyMeasurable (fun p : (Fin 5 → ℝ) × ℝ => vecNormSq (u p.1 p.2))
          (volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)) :=
        hcont_norm.comp_aestronglyMeasurable
          ((hu_sm.continuousOn.mono hsub).aestronglyMeasurable
            ((measurableSet_torusCell 5).prod measurableSet_Ioo))
      have hdom_prod : IntegrableOn
          (fun p : (Fin 5 → ℝ) × ℝ => M ^ 2 + C_U ^ 2 * (norm5 p.1) ^ (-(2 : ℝ) / 100))
          (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
        change Integrable _ (volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0))
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 0)) :=
          ⟨by simp [Real.volume_Ioo]⟩
        exact hdom_u_int.comp_fst (volume.restrict (Set.Ioo (-1 : ℝ) 0))
      refine hdom_prod.mono' hmeas ?_
      have hae_x : ∀ᵐ p : (Fin 5 → ℝ) × ℝ ∂(volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)),
          p.1 ≠ 0 := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae ae_ne_zero_fin5)
      filter_upwards [ae_restrict_mem ((measurableSet_torusCell 5).prod measurableSet_Ioo),
        hae_x] with p hp hp0
      rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
      exact hu_dom p.1 hp.1 hp0 p.2 ⟨hp.2.1.le, hp.2.2.le⟩
    -- (e) Du measurable on torusCell 5 × (-1, 0)
    · have hcont := contDiffOn_spatialGrad_on_Ioo hu_sm hS5_open_Ioo
      have hsub : torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 :=
        Set.prod_mono (Set.subset_univ _) Set.Subset.rfl
      exact (hcont.mono hsub).aestronglyMeasurable
        ((measurableSet_torusCell 5).prod measurableSet_Ioo)
    -- (f) |Du|^2 integrable on torusCell 5 × (-1, 0)
    · have hcont := contDiffOn_spatialGrad_on_Ioo hu_sm hS5_open_Ioo
      have hsub : torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 :=
        Set.prod_mono (Set.subset_univ _) Set.Subset.rfl
      have hcont_norm : Continuous (fun A : Mat 73 5 => frobNormSq A) := by
        unfold frobNormSq frobInner; fun_prop
      have hmeas : AEStronglyMeasurable (fun p : (Fin 5 → ℝ) × ℝ => frobNormSq (Du p.1 p.2))
          (volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)) :=
        hcont_norm.comp_aestronglyMeasurable
          ((hcont.mono hsub).aestronglyMeasurable
            ((measurableSet_torusCell 5).prod measurableSet_Ioo))
      have hdom_prod : IntegrableOn
          (fun p : (Fin 5 → ℝ) × ℝ => M ^ 2 + M_Z + C_U ^ 2 * (norm5 p.1) ^ (-(202 : ℝ) / 100))
          (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
        change Integrable _ (volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0))
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 0)) :=
          ⟨by simp [Real.volume_Ioo]⟩
        exact hdom_Du_int.comp_fst (volume.restrict (Set.Ioo (-1 : ℝ) 0))
      refine hdom_prod.mono' hmeas ?_
      have hae_x : ∀ᵐ p : (Fin 5 → ℝ) × ℝ ∂(volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)),
          p.1 ≠ 0 := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae ae_ne_zero_fin5)
      filter_upwards [ae_restrict_mem ((measurableSet_torusCell 5).prod measurableSet_Ioo),
        hae_x] with p hp hp0
      rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]
      exact hDu_dom p.1 hp.1 hp0 p.2 hp.2
    -- (g) Distributional spatial gradient for a.e. (in fact all) t ∈ (-1, 0)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      intro ψ hψ hψ_per a j
      have hu_t_sm : ContDiff ℝ ∞ (fun x => u x t) :=
        contDiffOn_slice_time hu_sm fun x => hS5_open_Ioo (x, t) ht
      have hua_sm : ContDiff ℝ ∞ (fun x => u x t a) :=
        (contDiff_apply ℝ (fun _ : Fin 73 => ℝ) a).comp hu_t_sm
      have hua_per : IsPeriodic2Pi 5 (fun x => u x t a) :=
        fun x k => congrFun (hu_per t ⟨ht.1.le, ht.2.le⟩ x k) a
      exact periodic_ibp_spatial hua_sm hψ hua_per hψ_per j
    -- (h) Initial trace u(·, -1) =ᵐ u₀
    · exact Filter.EventuallyEq.of_eq (funext hu_init)
    -- (i) Distributional PDE on T^5 × (-1, 0)
    · intro φ hφ hφ_per ⟨a, b, ha1, hab, hb0, hφ_supp⟩
      let a' : ℝ := (-1 + a) / 2
      let b' : ℝ := b / 2
      have ha'1 : -1 < a' := by dsimp only [a']; linarith
      have ha'a : a' < a := by dsimp only [a']; linarith
      have hbb' : b < b' := by dsimp only [b']; linarith
      have hb'0 : b' < 0 := by dsimp only [b']; linarith
      have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
      have hφ_dt_zero : ∀ x t, t ∉ Set.Icc a b → deriv (fun s => φ (x, s)) t = 0 := by
        intro x t ht
        have hev : (fun s => φ (x, s)) =ᶠ[𝓝 t] (fun _ => (0 : Fin 73 → ℝ)) := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
          exact hφ_supp x s hs
        rw [hev.deriv_eq, deriv_const]
      have hφ_dx_zero : ∀ x t, t ∉ Set.Icc a b →
          spatialGradAt (fun y => φ (y, t)) x = 0 := by
        intro x t ht
        funext c j
        unfold spatialGradAt partialX
        have hzero : (fun y => φ (y, t) c) = (fun _ => (0 : ℝ)) := by
          funext y; simp [hφ_supp y t ht]
        rw [hzero, fderiv_const_apply]
        rfl
      -- Both integrands vanish outside torusCell 5 ×ˢ Set.Icc a' b'
      let LHS_fn : (Fin 5 → ℝ) × ℝ → ℝ := fun p =>
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)
      let RHS_fn : (Fin 5 → ℝ) × ℝ → ℝ := fun p =>
        frobInner (fluxOf F₅ (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)
      let MID_fn : (Fin 5 → ℝ) × ℝ → ℝ := fun p =>
        -(vecInner (deriv (fun s => u p.1 s) p.2) (φ (p.1, p.2)))
      have hKbox : IsCompact ((Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-Real.pi) Real.pi) ×ˢ
          Set.Icc a' b') :=
        (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
      have hsub_box : torusCell 5 ×ˢ Set.Icc a' b' ⊆
          (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-Real.pi) Real.pi) ×ˢ Set.Icc a' b' :=
        Set.prod_mono (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self) Set.Subset.rfl
      have hsub_Ioo : Set.Icc a' b' ⊆ Set.Ioo (-1 : ℝ) 0 := fun t ht =>
        ⟨lt_of_lt_of_le ha'1 ht.1, lt_of_le_of_lt ht.2 hb'0⟩
      -- Continuity of LHS_fn, RHS_fn, MID_fn on Set.univ ×ˢ Set.Ioo (-1) 0
      have hφ_dt_cont : Continuous (fun p : (Fin 5 → ℝ) × ℝ => deriv (fun s => φ (p.1, s)) p.2) := by
        have hEq : (fun p : (Fin 5 → ℝ) × ℝ => deriv (fun s => φ (p.1, s)) p.2) =
            (fun p : (Fin 5 → ℝ) × ℝ => fderiv ℝ φ p (0, 1)) := by
          funext p
          have hd : HasDerivAt (fun s => φ (p.1, s)) (fderiv ℝ φ p (0, 1)) p.2 := by
            have h1 := (hφ.differentiable (by simp) p).hasFDerivAt
            have h2 : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
              (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
            exact h1.comp_hasDerivAt p.2 h2
          exact hd.deriv
        rw [hEq]
        exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hu_dt_cont : ContinuousOn (fun p : (Fin 5 → ℝ) × ℝ => deriv (fun s => u p.1 s) p.2)
          (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
        intro p hp
        have hu_at := hu_sm.contDiffAt (hS5_open_Ioo p hp.2)
        have hfd_cont := (hu_at.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt
        have hEq : (fun q : (Fin 5 → ℝ) × ℝ => deriv (fun s => u q.1 s) q.2) =ᶠ[𝓝 p]
            (fun q : (Fin 5 → ℝ) × ℝ =>
              fderiv ℝ (fun r : (Fin 5 → ℝ) × ℝ => u r.1 r.2) q (0, 1)) := by
          filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hp] with q hq
          have hq_diff : DifferentiableAt ℝ (fun r : (Fin 5 → ℝ) × ℝ => u r.1 r.2) q :=
            (hu_sm.contDiffAt (hS5_open_Ioo q hq.2)).differentiableAt (by simp)
          have hd : HasDerivAt (fun s => u q.1 s)
              (fderiv ℝ (fun r : (Fin 5 → ℝ) × ℝ => u r.1 r.2) q (0, 1)) q.2 := by
            have h2 : HasDerivAt (fun s : ℝ => (q.1, s)) (0, 1) q.2 :=
              (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
            exact hq_diff.hasFDerivAt.comp_hasDerivAt q.2 h2
          exact hd.deriv
        exact ((hfd_cont.clm_apply continuousAt_const).congr hEq.symm).continuousWithinAt
      have hcontOn_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin 5 → ℝ) × ℝ → ℝ),
          (∀ i ∈ s, ContinuousOn (f i) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0)) →
          ContinuousOn (fun p => ∑ i ∈ s, f i p) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
        intro ι s f hf
        classical
        induction s using Finset.induction_on with
        | empty => simp [continuousOn_const]
        | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hf a (Finset.mem_insert_self a s)).add
              (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hLHS_cont : ContinuousOn LHS_fn (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
        unfold LHS_fn vecInner
        have h1 : ContinuousOn (fun p : (Fin 5 → ℝ) × ℝ => u p.1 p.2)
            (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) :=
          hu_sm.continuousOn.mono fun p hp => ⟨⟨hp.2.1.le, hp.2.2.le⟩, fun ⟨_, h0⟩ => hp.2.2.ne h0⟩
        exact hcontOn_sum Finset.univ
          (fun c p => u p.1 p.2 c * deriv (fun s => φ (p.1, s)) p.2 c) fun c _ =>
          ((continuous_apply c).comp_continuousOn h1).mul
            (((continuous_apply c).comp hφ_dt_cont).continuousOn)
      have hMID_cont : ContinuousOn MID_fn (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
        unfold MID_fn vecInner
        exact (hcontOn_sum Finset.univ
          (fun c p => deriv (fun s => u p.1 s) p.2 c * φ (p.1, p.2) c) fun c _ =>
          ((continuous_apply c).comp_continuousOn hu_dt_cont).mul
            (((continuous_apply c).comp hφ.continuous).continuousOn)).neg
      have hRHS_cont : ContinuousOn RHS_fn (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
        unfold RHS_fn frobInner
        have hflux_cont : Continuous (fluxOf F₅) := by
          refine continuous_pi fun c => continuous_pi fun j => ?_
          exact (hF₅.2.2.1.continuous_fderiv (by simp)).clm_apply continuous_const
        have hDu_cont := contDiffOn_spatialGrad_on_Ioo hu_sm hS5_open_Ioo
        have hDφ_cont : ContinuousOn (fun p : (Fin 5 → ℝ) × ℝ =>
            spatialGradAt (fun x => φ (x, p.2)) p.1) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) :=
          contDiffOn_spatialGrad_on_Ioo (u := fun x t => φ (x, t)) hφ.contDiffOn
            (fun _ _ => Filter.univ_mem)
        have hflDu : ContinuousOn (fun p : (Fin 5 → ℝ) × ℝ => fluxOf F₅ (Du p.1 p.2))
            (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := hflux_cont.comp_continuousOn hDu_cont
        exact hcontOn_sum Finset.univ
          (fun c p => ∑ j : Fin 5,
            fluxOf F₅ (Du p.1 p.2) c j * spatialGradAt (fun x => φ (x, p.2)) p.1 c j)
          fun c _ => hcontOn_sum Finset.univ
            (fun j p => fluxOf F₅ (Du p.1 p.2) c j * spatialGradAt (fun x => φ (x, p.2)) p.1 c j)
            fun j _ =>
              (((continuous_apply j).comp (continuous_apply c)).comp_continuousOn hflDu).mul
                (((continuous_apply j).comp (continuous_apply c)).comp_continuousOn hDφ_cont)
      -- Integrability on torusCell 5 ×ˢ Set.Ioo (-1) 0 via support inside torusCell 5 ×ˢ Set.Icc a' b'
      have hInt_of_supp : ∀ (g : (Fin 5 → ℝ) × ℝ → ℝ),
          ContinuousOn g (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) →
          (∀ p, p.2 ∉ Set.Icc a' b' → g p = 0) →
          IntegrableOn g (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
        intro g hg hsupp
        have hcomp_int : IntegrableOn g (torusCell 5 ×ˢ Set.Icc a' b') volume :=
          (hg.mono (Set.prod_mono (Set.subset_univ _) hsub_Ioo)).integrableOn_compact hKbox
            |>.mono_set hsub_box
        rw [← MeasureTheory.integrable_indicator_iff
          ((measurableSet_torusCell 5).prod measurableSet_Ioo)]
        have hcomp_ind : Integrable ((torusCell 5 ×ˢ Set.Icc a' b').indicator g) volume :=
          (MeasureTheory.integrable_indicator_iff
            ((measurableSet_torusCell 5).prod measurableSet_Icc)).2 hcomp_int
        refine hcomp_ind.congr (Filter.Eventually.of_forall fun p => ?_)
        by_cases hp : p ∈ torusCell 5 ×ˢ Set.Icc a' b'
        · have hp2 : p ∈ torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0 := ⟨hp.1, hsub_Ioo hp.2⟩
          simp [Set.indicator_of_mem hp, Set.indicator_of_mem hp2]
        · rw [Set.indicator_of_notMem hp]
          by_cases hp2 : p ∈ torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0
          · rw [Set.indicator_of_mem hp2]
            have hnot : p.2 ∉ Set.Icc a' b' := fun h => hp ⟨hp2.1, h⟩
            exact (hsupp p hnot).symm
          · rw [Set.indicator_of_notMem hp2]
      have hLHS_supp : ∀ p, p.2 ∉ Set.Icc a' b' → LHS_fn p = 0 := fun p hp => by
        have hnot : p.2 ∉ Set.Icc a b := fun h => hp ⟨ha'a.le.trans h.1, h.2.trans hbb'.le⟩
        simp [LHS_fn, vecInner, hφ_dt_zero p.1 p.2 hnot]
      have hMID_supp : ∀ p, p.2 ∉ Set.Icc a' b' → MID_fn p = 0 := fun p hp => by
        have hnot : p.2 ∉ Set.Icc a b := fun h => hp ⟨ha'a.le.trans h.1, h.2.trans hbb'.le⟩
        simp [MID_fn, vecInner, hφ_supp p.1 p.2 hnot]
      have hRHS_supp : ∀ p, p.2 ∉ Set.Icc a' b' → RHS_fn p = 0 := fun p hp => by
        have hnot : p.2 ∉ Set.Icc a b := fun h => hp ⟨ha'a.le.trans h.1, h.2.trans hbb'.le⟩
        simp [RHS_fn, frobInner, hφ_dx_zero p.1 p.2 hnot]
      have hLHS_int := hInt_of_supp LHS_fn hLHS_cont hLHS_supp
      have hMID_int := hInt_of_supp MID_fn hMID_cont hMID_supp
      have hRHS_int := hInt_of_supp RHS_fn hRHS_cont hRHS_supp
      -- Step A: ∫ LHS_fn = ∫ MID_fn (time integration by parts for each fixed x)
      have hEq1 : ∫ p in torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0, LHS_fn p =
          ∫ p in torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0, MID_fn p := by
        rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hLHS_int,
          MeasureTheory.setIntegral_prod _ hMID_int]
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_torusCell 5) fun x _ => ?_
        -- Reduce both time integrals to interval integrals on [a', b']
        have hred : ∀ (g : ℝ → ℝ), (∀ t, t ∉ Set.Icc a' b' → g t = 0) →
            ∫ t in Set.Ioo (-1 : ℝ) 0, g t = ∫ t in a'..b', g t := by
          intro g hg
          rw [intervalIntegral.integral_of_le ha'b',
            ← MeasureTheory.integral_indicator measurableSet_Ioo,
            ← MeasureTheory.integral_indicator measurableSet_Ioc]
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := a'))] with t ht
          have htne : t ≠ a' := ht
          by_cases h1 : t ∈ Set.Ioc a' b'
          · have h2 : t ∈ Set.Ioo (-1 : ℝ) 0 := hsub_Ioo ⟨h1.1.le, h1.2⟩
            simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          · rw [Set.indicator_of_notMem h1]
            by_cases h2 : t ∈ Set.Ioo (-1 : ℝ) 0
            · rw [Set.indicator_of_mem h2]
              have hnot : t ∉ Set.Icc a' b' := by
                intro hcc
                apply h1
                exact ⟨lt_of_le_of_ne hcc.1 (Ne.symm htne), hcc.2⟩
              exact hg t hnot
            · rw [Set.indicator_of_notMem h2]
        rw [hred (fun t => LHS_fn (x, t)) (fun t ht => hLHS_supp (x, t) ht),
          hred (fun t => MID_fn (x, t)) (fun t ht => hMID_supp (x, t) ht)]
        -- Now 1D integration by parts on [a', b']
        have hu_t : ContDiffOn ℝ ∞ (fun t => u x t) (Set.Icc a' b') :=
          contDiffOn_slice_space hu_sm x (fun t ht => hS5_open_Ioo (x, t) (hsub_Ioo ht))
        have hderiv_pair : ∀ t ∈ Set.uIcc a' b',
            HasDerivAt (fun s => vecInner (u x s) (φ (x, s)))
              (vecInner (deriv (fun s => u x s) t) (φ (x, t)) +
               vecInner (u x t) (deriv (fun s => φ (x, s)) t)) t := by
          intro t ht
          rw [Set.uIcc_of_le ha'b'] at ht
          unfold vecInner
          have hcomp_deriv : ∀ c : Fin 73,
              HasDerivAt (fun s => u x s c * φ (x, s) c)
                (deriv (fun s => u x s) t c * φ (x, t) c +
                 u x t c * deriv (fun s => φ (x, s)) t c) t := by
            intro c
            have hu_at : DifferentiableAt ℝ (fun s => u x s) t :=
              ((hu_sm.contDiffAt (hS5_open_Ioo (x, t) (hsub_Ioo ht))).comp t
                (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
            have hφ_at : DifferentiableAt ℝ (fun s => φ (x, s)) t :=
              (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t
            have h1 : HasDerivAt (fun s => u x s c) (deriv (fun s => u x s) t c) t := by
              have hpr := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 73 => ℝ) c).hasFDerivAt
                (x := u x t)
              exact hpr.comp_hasDerivAt t hu_at.hasDerivAt
            have h2 : HasDerivAt (fun s => φ (x, s) c) (deriv (fun s => φ (x, s)) t c) t := by
              have hpr := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 73 => ℝ) c).hasFDerivAt
                (x := φ (x, t))
              exact hpr.comp_hasDerivAt t hφ_at.hasDerivAt
            exact h1.mul h2
          simpa [Finset.sum_add_distrib] using HasDerivAt.fun_sum fun c _ => hcomp_deriv c
        have hcont1 : ContinuousOn (fun t => vecInner (deriv (fun s => u x s) t) (φ (x, t)))
            (Set.uIcc a' b') := by
          rw [Set.uIcc_of_le ha'b']
          have h1 := (hMID_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t ht => ⟨Set.mem_univ x, hsub_Ioo ht⟩)).neg
          refine h1.congr fun t _ => ?_
          simp [MID_fn]
        have hcont2 : ContinuousOn (fun t => LHS_fn (x, t)) (Set.uIcc a' b') := by
          rw [Set.uIcc_of_le ha'b']
          exact hLHS_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t ht => ⟨Set.mem_univ x, hsub_Ioo ht⟩)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_pair
          ((hcont1.add hcont2).intervalIntegrable)
        have hzero_a' : vecInner (u x a') (φ (x, a')) = 0 := by
          have hnot : a' ∉ Set.Icc a b := fun h => not_lt_of_ge h.1 ha'a
          simp [vecInner, hφ_supp x a' hnot]
        have hzero_b' : vecInner (u x b') (φ (x, b')) = 0 := by
          have hnot : b' ∉ Set.Icc a b := fun h => not_lt_of_ge h.2 hbb'
          simp [vecInner, hφ_supp x b' hnot]
        rw [hzero_b', hzero_a', sub_self] at hftc
        rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
        have hneg : ∫ t in a'..b', MID_fn (x, t) =
            -(∫ t in a'..b', vecInner (deriv (fun s => u x s) t) (φ (x, t))) := by
          simp [MID_fn]
        linarith
      -- Step B: ∫ MID_fn = ∫ RHS_fn (classical PDE + periodic spatial IBP for each fixed t)
      have hEq2 : ∫ p in torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0, MID_fn p =
          ∫ p in torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0, RHS_fn p := by
        have hMID_p : Integrable MID_fn
            ((volume.restrict (torusCell 5)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 0))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hMID_int
        have hRHS_p : Integrable RHS_fn
            ((volume.restrict (torusCell 5)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 0))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hRHS_int
        change ∫ p, MID_fn p ∂(volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)) =
          ∫ p, RHS_fn p ∂(volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0))
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          MeasureTheory.integral_prod_symm _ hMID_p,
          MeasureTheory.integral_prod_symm _ hRHS_p]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have hu_t_sm : ContDiff ℝ ∞ (fun x => u x t) :=
          contDiffOn_slice_time hu_sm fun x => hS5_open_Ioo (x, t) ht
        have hDu_t_sm : ContDiff ℝ ∞ (fun x => Du x t) := by
          rw [contDiff_pi]
          intro c
          rw [contDiff_pi]
          intro j
          unfold Du spatialGradAt partialX
          exact ((contDiff_apply ℝ (fun _ : Fin 73 => ℝ) c).comp hu_t_sm).fderiv_right (by simp)
            |>.clm_apply contDiff_const
        have hflux_t_sm : ContDiff ℝ ∞ (fun x => fluxOf F₅ (Du x t)) := by
          have hflux_sm : ContDiff ℝ ∞ (fluxOf F₅) := by
            rw [contDiff_pi]; intro c; rw [contDiff_pi]; intro j
            exact (hF₅.2.2.1.fderiv_right (by simp)).clm_apply contDiff_const
          exact hflux_sm.comp hDu_t_sm
        have hflux_t_per : IsPeriodic2Pi 5 (fun x => fluxOf F₅ (Du x t)) := fun x k => by
          dsimp only [Du]
          rw [spatialGradAt_periodic (hu_per t ⟨ht.1.le, ht.2.le⟩) x k]
        have hφ_t_sm : ContDiff ℝ ∞ (fun x => φ (x, t)) :=
          hφ.comp (contDiff_id.prodMk contDiff_const)
        have hcomp_box : IsCompact (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-Real.pi) Real.pi) :=
          isCompact_univ_pi fun _ => isCompact_Icc
        have hsub_t5 : torusCell 5 ⊆ Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-Real.pi) Real.pi :=
          Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self
        have hsum_int : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin 5 → ℝ) → ℝ),
            (∀ i ∈ s, IntegrableOn (f i) (torusCell 5) volume) →
            IntegrableOn (fun x => ∑ i ∈ s, f i x) (torusCell 5) volume ∧
            ∫ x in torusCell 5, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in torusCell 5, f i x := by
          intro ι s f hf
          classical
          induction s using Finset.induction_on with
          | empty =>
              refine ⟨by simp, by simp⟩
          | insert a s ha ih =>
              have hia := hf a (Finset.mem_insert_self a s)
              have ihs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
              simp_rw [Finset.sum_insert ha]
              exact ⟨hia.add ihs.1, by rw [MeasureTheory.integral_add hia ihs.1, ihs.2]⟩
        -- Rewrite MID_fn using hu_pde
        have hMID_eq : ∫ x in torusCell 5, MID_fn (x, t) =
            ∑ c : Fin 73, ∑ j : Fin 5,
              -(∫ x in torusCell 5,
                partialX (fun y => fluxOf F₅ (Du y t) c j) j x * φ (x, t) c) := by
          have hpt : ∀ x ∈ torusCell 5, MID_fn (x, t) =
              ∑ c : Fin 73, ∑ j : Fin 5,
                -(partialX (fun y => fluxOf F₅ (Du y t) c j) j x * φ (x, t) c) := by
            intro x _
            unfold MID_fn vecInner
            rw [hu_pde x t ⟨ht.1.le, ht.2⟩]
            unfold spatialDivAt
            simp only [Finset.sum_mul, Finset.sum_neg_distrib]
            rfl
          rw [MeasureTheory.setIntegral_congr_fun (measurableSet_torusCell 5) hpt]
          have hc_int : ∀ (c : Fin 73) (j : Fin 5),
              IntegrableOn (fun x =>
                -(partialX (fun y => fluxOf F₅ (Du y t) c j) j x * φ (x, t) c))
                (torusCell 5) volume := by
            intro c j
            have hc : Continuous (fun x =>
                -(partialX (fun y => fluxOf F₅ (Du y t) c j) j x * φ (x, t) c)) :=
              ((((((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) j).comp
                ((contDiff_apply ℝ (fun _ : Fin 73 => Fin 5 → ℝ) c).comp hflux_t_sm)).continuous_fderiv
                (by simp)).clm_apply continuous_const).mul
                ((continuous_apply c).comp hφ_t_sm.continuous)).neg)
            exact (hc.continuousOn.integrableOn_compact hcomp_box).mono_set hsub_t5
          have houter := hsum_int Finset.univ
            (fun (c : Fin 73) x => ∑ j : Fin 5,
              -(partialX (fun y => fluxOf F₅ (Du y t) c j) j x * φ (x, t) c))
            (fun c _ => (hsum_int Finset.univ
              (fun (j : Fin 5) x => -(partialX (fun y => fluxOf F₅ (Du y t) c j) j x * φ (x, t) c))
              fun j _ => hc_int c j).1)
          rw [houter.2]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [(hsum_int Finset.univ
            (fun (j : Fin 5) x => -(partialX (fun y => fluxOf F₅ (Du y t) c j) j x * φ (x, t) c))
            fun j _ => hc_int c j).2]
          refine Finset.sum_congr rfl fun j _ => MeasureTheory.integral_neg _
        have hRHS_eq : ∫ x in torusCell 5, RHS_fn (x, t) =
            ∑ c : Fin 73, ∑ j : Fin 5,
              ∫ x in torusCell 5,
                fluxOf F₅ (Du x t) c j * partialX (fun y => φ (y, t) c) j x := by
          have hpt : ∀ x ∈ torusCell 5, RHS_fn (x, t) =
              ∑ c : Fin 73, ∑ j : Fin 5,
                fluxOf F₅ (Du x t) c j * partialX (fun y => φ (y, t) c) j x :=
            fun _ _ => rfl
          rw [MeasureTheory.setIntegral_congr_fun (measurableSet_torusCell 5) hpt]
          have hc_int : ∀ (c : Fin 73) (j : Fin 5),
              IntegrableOn (fun x =>
                fluxOf F₅ (Du x t) c j * partialX (fun y => φ (y, t) c) j x)
                (torusCell 5) volume := by
            intro c j
            have hc : Continuous (fun x =>
                fluxOf F₅ (Du x t) c j * partialX (fun y => φ (y, t) c) j x) :=
              ((continuous_apply j).comp ((continuous_apply c).comp hflux_t_sm.continuous)).mul
                ((((contDiff_apply ℝ (fun _ : Fin 73 => ℝ) c).comp hφ_t_sm).continuous_fderiv (by simp)).clm_apply
                  continuous_const)
            exact (hc.continuousOn.integrableOn_compact hcomp_box).mono_set hsub_t5
          have houter := hsum_int Finset.univ
            (fun (c : Fin 73) x => ∑ j : Fin 5,
              fluxOf F₅ (Du x t) c j * partialX (fun y => φ (y, t) c) j x)
            (fun c _ => (hsum_int Finset.univ
              (fun (j : Fin 5) x => fluxOf F₅ (Du x t) c j * partialX (fun y => φ (y, t) c) j x)
              fun j _ => hc_int c j).1)
          rw [houter.2]
          refine Finset.sum_congr rfl fun c _ => (hsum_int Finset.univ
            (fun (j : Fin 5) x => fluxOf F₅ (Du x t) c j * partialX (fun y => φ (y, t) c) j x)
            fun j _ => hc_int c j).2
        rw [hMID_eq, hRHS_eq]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
        have h1 := periodic_ibp_spatial
          (f := fun y => fluxOf F₅ (Du y t) c j)
          (ψ := fun y => φ (y, t) c)
          ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) j).comp
            ((contDiff_apply ℝ (fun _ : Fin 73 => Fin 5 → ℝ) c).comp hflux_t_sm))
          ((contDiff_apply ℝ (fun _ : Fin 73 => ℝ) c).comp hφ_t_sm)
          (fun x k => congrFun (congrFun (hflux_t_per x k) c) j)
          (fun x k => congrFun (hφ_per t x k) c) j
        linarith
      exact hEq1.trans hEq2
  -- Step 5: Time blowup rates on (-1/4, 0)
  have hTime : ∃ (c₁ C₁ t₀ : ℝ), 0 < c₁ ∧ c₁ ≤ C₁ ∧ -1 ≤ t₀ ∧ t₀ < 0 ∧
      ∀ t ∈ Set.Ioo t₀ 0,
        (∃ x : Fin 5 → ℝ, c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ vecNorm (u x t)) ∧
        (∀ x : Fin 5 → ℝ, vecNorm (u x t) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200)) := by
    refine ⟨c₁_loc, max c₁_loc (C_U + M), -1 / 4, hc₁_pos, le_max_left _ _, by norm_num, by norm_num,
      fun t ht => ?_⟩
    have ht_cc : t ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [ht.1], ht.2.le⟩
    have hmt_pos : 0 < -t := by linarith [ht.2]
    have hmt_lt1 : -t < 1 := by linarith [ht.1]
    have h1_le_pow : (1 : ℝ) ≤ (-t) ^ (-(1 : ℝ) / 200) := by
      have := Real.rpow_le_rpow_of_nonpos hmt_pos hmt_lt1.le (by norm_num : -(1 : ℝ) / 200 ≤ 0)
      simpa using this
    constructor
    · obtain ⟨x, hx_norm, hx_lb⟩ := hU_blow t (by linarith [ht.1]) ht.2
      have hx_sq : norm5Sq x ≤ 1 / 4 := by
        have hsq : norm5Sq x = -t := by
          rw [← norm5_sq, hx_norm, Real.sq_sqrt hmt_pos.le]
        linarith [ht.1]
      refine ⟨x, hx_lb.trans ?_⟩
      have hsplit := vecNormSq_split73 (u x t)
      have h43 : (fun a : Fin 43 => u x t ⟨a.1, by omega⟩) = U x t := by
        funext a; exact hu_inner x hx_sq t ht_cc (fun h => ht.2.ne h.2) a
      have hsq_le : vecNormSq (U x t) ≤ vecNormSq (u x t) := by
        rw [hsplit, h43]
        linarith [vecNormSq_nonneg (fun a : Fin 30 => u x t ⟨43 + a.1, by omega⟩)]
      exact Real.sqrt_le_sqrt hsq_le
    · intro x
      obtain ⟨k, hk⟩ := periodic_shift_to_torusCell x
      let y : Fin 5 → ℝ := fun i => x i + 2 * Real.pi * (k i : ℝ)
      have huy : u x t = u y t := (hu_per t ht_cc x k).symm
      rw [huy]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right c₁_loc (C_U + M))
        (Real.rpow_nonneg hmt_pos.le _))
      by_cases hfar : 1 / 4 ≤ norm5Sq y
      · have h1 := (hM_outer y hk t ht_cc hfar).1
        have h2 : M ≤ (C_U + M) * 1 := by linarith
        have h3 : (C_U + M) * 1 ≤ (C_U + M) * (-t) ^ (-(1 : ℝ) / 200) :=
          mul_le_mul_of_nonneg_left h1_le_pow (by linarith)
        linarith
      · push Not at hfar
        have hw_pos : 0 < norm5Sq y - t := by linarith [norm5Sq_nonneg y]
        have hU_bd := (hU_bds y t (by linarith) ht_cc.1 ht_cc.2 hw_pos).1
        have hpow_le : (norm5Sq y - t) ^ ((1 - gammaR) / 2) ≤ (-t) ^ (-(1 : ℝ) / 200) := by
          have hexp : (1 - gammaR) / 2 = -(1 : ℝ) / 200 := by unfold gammaR gammaQ; norm_num
          rw [hexp]
          exact Real.rpow_le_rpow_of_nonpos hmt_pos (by linarith [norm5Sq_nonneg y]) (by norm_num)
        have hU_le : vecNorm (U y t) ≤ C_U * (-t) ^ (-(1 : ℝ) / 200) :=
          hU_bd.trans (mul_le_mul_of_nonneg_left hpow_le hC_U_pos.le)
        have h30_le : vecNorm (fun a : Fin 30 => u y t ⟨43 + a.1, by omega⟩) ≤
            M * (-t) ^ (-(1 : ℝ) / 200) :=
          (hM_heat y t ht_cc).trans (by nlinarith)
        have hsplit := vecNormSq_split73 (u y t)
        have h43 : (fun a : Fin 43 => u y t ⟨a.1, by omega⟩) = U y t := by
          funext a; exact hu_inner y hfar.le t ht_cc (fun h => ht.2.ne h.2) a
        have hsq_le : (vecNorm (u y t)) ^ 2 ≤
            (C_U * (-t) ^ (-(1 : ℝ) / 200)) ^ 2 + (M * (-t) ^ (-(1 : ℝ) / 200)) ^ 2 := by
          rw [vecNorm_sq, hsplit, h43, ← vecNorm_sq (U y t), ← vecNorm_sq]
          nlinarith [vecNorm_nonneg (U y t),
            vecNorm_nonneg (fun a : Fin 30 => u y t ⟨43 + a.1, by omega⟩),
            mul_nonneg hC_U_pos.le (Real.rpow_nonneg hmt_pos.le (-(1 : ℝ) / 200)),
            mul_nonneg hM_pos.le (Real.rpow_nonneg hmt_pos.le (-(1 : ℝ) / 200))]
        have hadd := vecNorm_le_add_of_sq_le
          (mul_nonneg hC_U_pos.le (Real.rpow_nonneg hmt_pos.le _))
          (mul_nonneg hM_pos.le (Real.rpow_nonneg hmt_pos.le _)) hsq_le
        linarith
  -- Step 6: Spatial blowup rates at t = 0 on 0 < distToSingSet x < 1/2
  have hSpace : ∃ (c₂ C₂ r₀ : ℝ), 0 < c₂ ∧ c₂ ≤ C₂ ∧ 0 < r₀ ∧
      ∀ x : Fin 5 → ℝ, 0 < distToSingSet (le_refl 5) x → distToSingSet (le_refl 5) x < r₀ →
        c₂ * (distToSingSet (le_refl 5) x) ^ (-(1 : ℝ) / 100) ≤ vecNorm (u x 0) ∧
        vecNorm (u x 0) ≤ C₂ * (distToSingSet (le_refl 5) x) ^ (-(1 : ℝ) / 100) := by
    refine ⟨c₀, c₀ + M, 1 / 2, hc₀_pos, by linarith, by norm_num, fun x hd0 hdr => ?_⟩
    obtain ⟨k, hk⟩ := periodic_shift_to_torusCell x
    let y : Fin 5 → ℝ := fun i => x i + 2 * Real.pi * (k i : ℝ)
    have hdist : distToSingSet (le_refl 5) x = norm5 y := by
      rw [← distToSingSet_periodic (le_refl 5) x k, distToSingSet_eq_norm5_on_torusCell y hk]
    have huy : u x 0 = u y 0 := (hu_per 0 (by norm_num) x k).symm
    rw [hdist, huy]
    have hy_pos : 0 < norm5 y := by rwa [← hdist]
    have hy_lt : norm5 y < 1 / 2 := by rwa [← hdist]
    have hy_ne0 : y ≠ 0 := by
      intro h0
      rw [h0] at hy_pos
      simp [norm5, norm5Sq] at hy_pos
    have hy_sq : norm5Sq y ≤ 1 / 4 := by
      rw [← norm5_sq]; nlinarith
    have hsplit := vecNormSq_split73 (u y 0)
    have h43 : (fun a : Fin 43 => u y 0 ⟨a.1, by omega⟩) = U y 0 := by
      funext a; exact hu_inner y hy_sq 0 (by norm_num) (fun h => hy_ne0 h.1) a
    have hUeq := hU_term y hy_ne0
    have h1_le_pow : (1 : ℝ) ≤ (norm5 y) ^ (-(1 : ℝ) / 100) := by
      have := Real.rpow_le_rpow_of_nonpos hy_pos (by linarith : norm5 y ≤ 1)
        (by norm_num : -(1 : ℝ) / 100 ≤ 0)
      simpa using this
    constructor
    · rw [← hUeq]
      have hsq_le : vecNormSq (U y 0) ≤ vecNormSq (u y 0) := by
        rw [hsplit, h43]
        linarith [vecNormSq_nonneg (fun a : Fin 30 => u y 0 ⟨43 + a.1, by omega⟩)]
      exact Real.sqrt_le_sqrt hsq_le
    · have h30_le : vecNorm (fun a : Fin 30 => u y 0 ⟨43 + a.1, by omega⟩) ≤
          M * (norm5 y) ^ (-(1 : ℝ) / 100) :=
        (hM_heat y 0 (by norm_num)).trans (by nlinarith)
      have hsq_le : (vecNorm (u y 0)) ^ 2 ≤
          (c₀ * (norm5 y) ^ (-(1 : ℝ) / 100)) ^ 2 + (M * (norm5 y) ^ (-(1 : ℝ) / 100)) ^ 2 := by
        rw [vecNorm_sq, hsplit, h43, ← vecNorm_sq (U y 0), hUeq, ← vecNorm_sq]
        nlinarith [vecNorm_nonneg (fun a : Fin 30 => u y 0 ⟨43 + a.1, by omega⟩),
          mul_nonneg hM_pos.le (Real.rpow_nonneg hy_pos.le (-(1 : ℝ) / 100))]
      have hadd := vecNorm_le_add_of_sq_le
        (mul_nonneg hc₀_pos.le (Real.rpow_nonneg hy_pos.le _))
        (mul_nonneg hM_pos.le (Real.rpow_nonneg hy_pos.le _)) hsq_le
      linarith
  exact ⟨lam, Lam, F₅, u₀, u, hF₅, hu₀_sm, hu₀_per, hEnergy5, hu_sm, hTime, hSpace⟩

/-! ## 6. Dimension extension $n = 5 \to n \ge 5$ -/

private def proj5 {n : ℕ} (hn : 5 ≤ n) (x : Fin n → ℝ) : Fin 5 → ℝ :=
  fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩

private def tail5 {n : ℕ} (hn : 5 ≤ n) (x : Fin n → ℝ) : Fin (n - 5) → ℝ :=
  fun i => x ⟨5 + i.1, by omega⟩

private def join5 {n : ℕ} (hn : 5 ≤ n) (p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ)) : Fin n → ℝ :=
  fun j => if h : j.1 < 5 then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - 5, by omega⟩

private def projMat {m n : ℕ} (hn : 5 ≤ n) (A : Mat m n) : Mat m 5 :=
  fun a i => A a ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩

private def matEntryCLM {m n : ℕ} (a : Fin m) (j : Fin n) : Mat m n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) a)

private lemma matEntryCLM_apply {m n : ℕ} (a : Fin m) (j : Fin n) (A : Mat m n) :
    matEntryCLM a j A = A a j := rfl

private def projMatCLM {m n : ℕ} (hn : 5 ≤ n) : Mat m n →L[ℝ] Mat m 5 :=
  ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.pi fun i =>
      matEntryCLM a ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩

private lemma projMatCLM_apply {m n : ℕ} (hn : 5 ≤ n) (A : Mat m n) :
    projMatCLM hn A = projMat hn A := rfl

private noncomputable def tailQuad {m n : ℕ} (A : Mat m n) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin m, ∑ j : Fin n, if 5 ≤ j.1 then (A a j) ^ 2 else 0

private def tailBilin {m n : ℕ} (A : Mat m n) : Mat m n →L[ℝ] ℝ :=
  ∑ a : Fin m, ∑ j : Fin n,
    if 5 ≤ j.1 then (A a j) • matEntryCLM a j else 0

private lemma clm_sum_apply {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (L : ι → E →L[ℝ] F) (v : E) :
    (∑ i ∈ s, L i) v = ∑ i ∈ s, L i v := by simp

private lemma tailBilin_apply {m n : ℕ} (A V : Mat m n) :
    tailBilin A V = ∑ a : Fin m, ∑ j : Fin n, if 5 ≤ j.1 then A a j * V a j else 0 := by
  unfold tailBilin
  rw [clm_sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [clm_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [matEntryCLM_apply]

private lemma tailQuad_contDiff {m n : ℕ} : ContDiff ℝ ∞ (tailQuad (m := m) (n := n)) := by
  unfold tailQuad
  refine contDiff_const.mul (ContDiff.sum fun a _ => ContDiff.sum fun j _ => ?_)
  split_ifs
  · exact (matEntryCLM a j).contDiff.pow 2
  · exact contDiff_const

private lemma tailQuad_hasFDerivAt {m n : ℕ} (P : Mat m n) :
    HasFDerivAt (tailQuad (m := m) (n := n)) (tailBilin P) P := by
  have hterm : ∀ (a : Fin m) (j : Fin n),
      HasFDerivAt (fun A : Mat m n => if 5 ≤ j.1 then (A a j) ^ 2 else 0)
        (if 5 ≤ j.1 then (2 * P a j) • matEntryCLM a j else 0) P := by
    intro a j
    split_ifs
    · have hc := (hasDerivAt_pow 2 (P a j)).comp_hasFDerivAt P (matEntryCLM a j).hasFDerivAt
      change HasFDerivAt (fun A : Mat m n => (A a j) ^ 2) _ P
      convert hc using 1
      ext V
      simp [matEntryCLM_apply]
      ring_nf
    · exact hasFDerivAt_const 0 P
  have hinner : ∀ a : Fin m,
      HasFDerivAt (fun A : Mat m n => ∑ j : Fin n, if 5 ≤ j.1 then (A a j) ^ 2 else 0)
        (∑ j : Fin n, if 5 ≤ j.1 then (2 * P a j) • matEntryCLM a j else 0) P :=
    fun a => HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm a j
  have hsum : HasFDerivAt
      (fun A : Mat m n => ∑ a : Fin m, ∑ j : Fin n, if 5 ≤ j.1 then (A a j) ^ 2 else 0)
      (∑ a : Fin m, ∑ j : Fin n, if 5 ≤ j.1 then (2 * P a j) • matEntryCLM a j else 0) P :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hinner a
  have hmul := hsum.const_mul (1 / 2 : ℝ)
  have hderiv_eq : (1 / 2 : ℝ) • (∑ a : Fin m, ∑ j : Fin n,
      if 5 ≤ j.1 then (2 * P a j) • matEntryCLM a j else 0) = tailBilin P := by
    ext V
    change (1 / 2 : ℝ) * (∑ a : Fin m, ∑ j : Fin n,
      if 5 ≤ j.1 then (2 * P a j) • matEntryCLM a j else 0) V = tailBilin P V
    rw [tailBilin_apply, clm_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [clm_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp [matEntryCLM_apply]; ring
    · simp
  rw [hderiv_eq] at hmul
  exact hmul

private lemma tailBilin_clm {m n : ℕ} :
    ∃ B : Mat m n →L[ℝ] (Mat m n →L[ℝ] ℝ), ∀ P, B P = tailBilin P := by
  let B : Mat m n →L[ℝ] (Mat m n →L[ℝ] ℝ) :=
    ∑ a : Fin m, ∑ j : Fin n,
      if 5 ≤ j.1 then (matEntryCLM a j).smulRight (matEntryCLM a j) else 0
  refine ⟨B, fun P => ?_⟩
  ext V
  rw [tailBilin_apply]
  dsimp only [B]
  rw [clm_sum_apply, clm_sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [clm_sum_apply, clm_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [matEntryCLM_apply]

private lemma extended_density_uniformly_convex {m n : ℕ} (hn : 5 ≤ n)
    {F₅ : Mat m 5 → ℝ} {lam₅ Lam₅ : ℝ}
    (hF₅ : IsUniformlyConvexDensity m 5 F₅ lam₅ Lam₅) :
    IsUniformlyConvexDensity m n
      (fun A : Mat m n => F₅ (projMat hn A) + tailQuad A)
      (min lam₅ 1) (max Lam₅ 1) := by
  let L := projMatCLM (m := m) hn
  let F : Mat m n → ℝ := fun A => F₅ (L A) + tailQuad A
  have hF_sm : ContDiff ℝ ∞ F :=
    (hF₅.2.2.1.comp L.contDiff).add tailQuad_contDiff
  refine ⟨lt_min hF₅.1 zero_lt_one,
    (min_le_left lam₅ 1).trans (hF₅.2.1.trans (le_max_left Lam₅ 1)), hF_sm, ?_⟩
  obtain ⟨B, hB⟩ := tailBilin_clm (m := m) (n := n)
  have hfd1 : ∀ P : Mat m n,
      fderiv ℝ F P = (fderiv ℝ F₅ (L P)).comp L + B P := by
    intro P
    have h1 : HasFDerivAt (fun A => F₅ (L A)) ((fderiv ℝ F₅ (L P)).comp L) P :=
      (hF₅.2.2.1.differentiable (by simp) (L P)).hasFDerivAt.comp P L.hasFDerivAt
    have h2 : HasFDerivAt tailQuad (B P) P := by
      rw [hB P]; exact tailQuad_hasFDerivAt P
    exact (h1.fun_add h2).fderiv
  intro P V
  have h2nd : iteratedFDeriv ℝ 2 F P ![V, V] =
      iteratedFDeriv ℝ 2 F₅ (L P) ![L V, L V] +
      ∑ a : Fin m, ∑ j : Fin n, if 5 ≤ j.1 then (V a j) ^ 2 else 0 := by
    have heqF : iteratedFDeriv ℝ 2 F P ![V, V] = fderiv ℝ (fderiv ℝ F) P V V := by
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]; rfl
    have heqF₅ : iteratedFDeriv ℝ 2 F₅ (L P) ![L V, L V] =
        fderiv ℝ (fderiv ℝ F₅) (L P) (L V) (L V) := by
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]; rfl
    rw [heqF, heqF₅]
    have hfderiv_fun : fderiv ℝ F = fun A => (fderiv ℝ F₅ (L A)).comp L + B A :=
      funext hfd1
    rw [hfderiv_fun]
    have hcomp_lin : HasFDerivAt (fun A => (fderiv ℝ F₅ (L A)).comp L)
        ((ContinuousLinearMap.compL ℝ (Mat m n) (Mat m 5) ℝ).flip L |>.comp
          ((fderiv ℝ (fderiv ℝ F₅) (L P)).comp L)) P := by
      have h1 : HasFDerivAt (fun A => fderiv ℝ F₅ (L A))
          ((fderiv ℝ (fderiv ℝ F₅) (L P)).comp L) P :=
        ((hF₅.2.2.1.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) (L P)).hasFDerivAt.comp P
          L.hasFDerivAt
      exact ((ContinuousLinearMap.compL ℝ (Mat m n) (Mat m 5) ℝ).flip L).hasFDerivAt.comp P h1
    have hsum := hcomp_lin.fun_add B.hasFDerivAt
    rw [hsum.fderiv]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, hB V, tailBilin_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hnorm_split : frobNormSq V = frobNormSq (L V) +
      ∑ a : Fin m, ∑ j : Fin n, if 5 ≤ j.1 then (V a j) ^ 2 else 0 := by
    unfold frobNormSq frobInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsplit : ∑ j : Fin n, V a j * V a j =
        (∑ j : Fin n, if j.1 < 5 then V a j * V a j else 0) +
        (∑ j : Fin n, if 5 ≤ j.1 then V a j * V a j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.1 < 5
      · have hnot : ¬(5 ≤ j.1) := by omega
        simp [hj, hnot]
      · have hge : 5 ≤ j.1 := by omega
        simp [hj, hge]
    rw [hsplit]
    congr 1
    · rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun i _ => (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin n))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
        (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun i _ => rfl)
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  have htail_nonneg : 0 ≤ ∑ a : Fin m, ∑ j : Fin n, if 5 ≤ j.1 then (V a j) ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have h5 := hF₅.2.2.2 (L P) (L V)
  change min lam₅ 1 * frobNormSq V ≤ iteratedFDeriv ℝ 2 F P ![V, V] ∧
    iteratedFDeriv ℝ 2 F P ![V, V] ≤ max Lam₅ 1 * frobNormSq V
  rw [h2nd, hnorm_split]
  constructor
  · have h1 : min lam₅ 1 * frobNormSq (L V) ≤ lam₅ * frobNormSq (L V) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (frobNormSq_nonneg _)
    have h2 : min lam₅ 1 * (∑ a : Fin m, ∑ j : Fin n, if 5 ≤ j.1 then (V a j) ^ 2 else 0) ≤
        1 * (∑ a : Fin m, ∑ j : Fin n, if 5 ≤ j.1 then (V a j) ^ 2 else 0) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) htail_nonneg
    linarith
  · have h1 : Lam₅ * frobNormSq (L V) ≤ max Lam₅ 1 * frobNormSq (L V) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (frobNormSq_nonneg _)
    have h2 : 1 * (∑ a : Fin m, ∑ j : Fin n, if 5 ≤ j.1 then (V a j) ^ 2 else 0) ≤
        max Lam₅ 1 * (∑ a : Fin m, ∑ j : Fin n, if 5 ≤ j.1 then (V a j) ^ 2 else 0) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) htail_nonneg
    linarith

private lemma extended_flux_eq {m n : ℕ} (hn : 5 ≤ n)
    {F₅ : Mat m 5 → ℝ} (hF₅_sm : ContDiff ℝ ∞ F₅) (P : Mat m n) (a : Fin m) (j : Fin n) :
    fluxOf (fun A : Mat m n => F₅ (projMat hn A) + tailQuad A) P a j =
      if h : j.1 < 5 then fluxOf F₅ (projMat hn P) a ⟨j.1, h⟩ else P a j := by
  let L := projMatCLM (m := m) hn
  have h1 : HasFDerivAt (fun A => F₅ (L A)) ((fderiv ℝ F₅ (L P)).comp L) P :=
    (hF₅_sm.differentiable (by simp) (L P)).hasFDerivAt.comp P L.hasFDerivAt
  have h2 : HasFDerivAt tailQuad (tailBilin P) P := tailQuad_hasFDerivAt P
  unfold fluxOf
  change fderiv ℝ (fun A : Mat m n => F₅ (L A) + tailQuad A) P _ = _
  rw [(h1.fun_add h2).fderiv]
  simp [ContinuousLinearMap.comp_apply, tailBilin_apply]
  have htail_val : (∑ b : Fin m, ∑ k : Fin n,
      if 5 ≤ k.1 then P b k * (Pi.single a (Pi.single j (1 : ℝ)) : Mat m n) b k else 0) =
      if 5 ≤ j.1 then P a j else 0 := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Pi.single_eq_of_ne hb]
    · simp
  rw [htail_val]
  by_cases hj : j.1 < 5
  · have hnot : ¬(5 ≤ j.1) := by omega
    simp only [hj, hnot, ↓reduceDIte, ↓reduceIte, add_zero]
    congr 1
    funext b i
    simp only [L, projMatCLM_apply, projMat]
    by_cases hba : b = a
    · subst hba
      simp only [Pi.single_eq_same]
      by_cases hi : i = ⟨j.1, hj⟩
      · subst hi; simp [Pi.single_eq_same]
      · have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin n) ≠ j := by
          intro heq; apply hi; exact Fin.ext (congrArg (Fin.val (n := n)) heq)
        simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hne]
    · simp [Pi.single_eq_of_ne hba]
  · have hge : 5 ≤ j.1 := by omega
    simp only [hj, hge, ↓reduceDIte, ↓reduceIte]
    have hL0 : L (Pi.single a (Pi.single j (1 : ℝ))) = 0 := by
      funext b i
      simp only [L, projMatCLM_apply, projMat, Pi.zero_apply]
      by_cases hba : b = a
      · subst hba
        have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin n) ≠ j := by
          intro heq; have hv := congrArg (Fin.val (n := n)) heq; dsimp at hv; omega
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hne]
      · simp [Pi.single_eq_of_ne hba]
    rw [hL0, map_zero, zero_add]

/-- Measure-preserving splitting `(Fin n → ℝ) ≃ᵐ (Fin 5 → ℝ) × (Fin (n - 5) → ℝ)` for `n ≥ 5`. -/
private def splitE1 {n : ℕ} (hn : 5 ≤ n) : {j : Fin n // j.1 < 5} ≃ Fin 5 :=
  { toFun := fun j => ⟨j.1.1, j.2⟩
    invFun := fun i => ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩, i.2⟩
    left_inv := fun j => by ext; rfl
    right_inv := fun i => by ext; rfl }

private def splitE2 {n : ℕ} (hn : 5 ≤ n) : {j : Fin n // ¬(j.1 < 5)} ≃ Fin (n - 5) :=
  { toFun := fun j => ⟨j.1.1 - 5, by omega⟩
    invFun := fun i => ⟨⟨5 + i.1, by omega⟩, by dsimp; omega⟩
    left_inv := fun j => by ext; dsimp; omega
    right_inv := fun i => by ext; dsimp; omega }

private noncomputable def splitEquiv {n : ℕ} (hn : 5 ≤ n) :
    (Fin n → ℝ) ≃ᵐ (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun j : Fin n => j.1 < 5)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 5 => ℝ) (splitE1 hn))
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n - 5) => ℝ) (splitE2 hn)))

private lemma splitEquiv_apply {n : ℕ} (hn : 5 ≤ n) (x : Fin n → ℝ) :
    splitEquiv hn x = (proj5 hn x, tail5 hn x) := by
  ext i
  · exact (Equiv.piCongrLeft_apply_eq_cast (P := fun _ : Fin 5 => ℝ) (e := splitE1 hn)
      (fun j : {j : Fin n // j.1 < 5} => x j.1) i).trans rfl
  · exact (Equiv.piCongrLeft_apply_eq_cast (P := fun _ : Fin (n - 5) => ℝ) (e := splitE2 hn)
      (fun j : {j : Fin n // ¬(j.1 < 5)} => x j.1) i).trans rfl

private lemma join5_proj5_tail5 {n : ℕ} (hn : 5 ≤ n) (x : Fin n → ℝ) :
    join5 hn (proj5 hn x, tail5 hn x) = x := by
  funext j
  unfold join5 proj5 tail5
  split_ifs with h
  · rfl
  · exact congrArg x (Fin.ext (by dsimp; omega))

private lemma splitEquiv_symm_apply {n : ℕ} (hn : 5 ≤ n)
    (p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ)) :
    (splitEquiv hn).symm p = join5 hn p := by
  apply (splitEquiv hn).injective
  rw [MeasurableEquiv.apply_symm_apply, splitEquiv_apply]
  ext i
  · simp [proj5, join5, i.2]
  · simp [tail5, join5]

private lemma splitEquiv_measurePreserving {n : ℕ} (hn : 5 ≤ n) :
    MeasurePreserving (splitEquiv hn) volume volume := by
  unfold splitEquiv
  have h1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd
    (fun _ : Fin n => ℝ) (fun j : Fin n => j.1 < 5)
  have h2 := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin 5 => (volume : Measure ℝ)) (splitE1 hn)
  have h3 := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin (n - 5) => (volume : Measure ℝ)) (splitE2 hn)
  exact (h2.prod h3).comp h1

private lemma splitEquiv_preimage_torusCell {n : ℕ} (hn : 5 ≤ n) :
    (splitEquiv hn) ⁻¹' (torusCell 5 ×ˢ torusCell (n - 5)) = torusCell n := by
  ext x
  simp only [Set.mem_preimage, splitEquiv_apply, Set.mem_prod, torusCell, Set.mem_univ_pi,
    proj5, tail5]
  constructor
  · intro ⟨h1, h2⟩ j
    by_cases hj : j.1 < 5
    · exact h1 ⟨j.1, hj⟩
    · have := h2 ⟨j.1 - 5, by omega⟩
      convert this using 2
      ext; dsimp; omega
  · intro hx
    exact ⟨fun i => hx _, fun i => hx _⟩

private lemma splitEquiv_measurePreserving_torusCell {n : ℕ} (hn : 5 ≤ n) :
    MeasurePreserving (splitEquiv hn) (volume.restrict (torusCell n))
      (volume.restrict (torusCell 5 ×ˢ torusCell (n - 5))) := by
  rw [← splitEquiv_preimage_torusCell hn]
  exact (splitEquiv_measurePreserving hn).restrict_preimage
    ((measurableSet_torusCell 5).prod (measurableSet_torusCell (n - 5)))

private lemma volume_torusCell_real (k : ℕ) :
    (volume (torusCell k)).toReal = (2 * Real.pi) ^ k := by
  unfold torusCell
  rw [MeasureTheory.volume_pi_pi, ENNReal.toReal_prod]
  simp only [Real.volume_Ioc, sub_neg_eq_add, two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]

private lemma setIntegral_comp_proj5 {n : ℕ} (hn : 5 ≤ n) {g : (Fin 5 → ℝ) → ℝ}
    (hg : IntegrableOn g (torusCell 5) volume) :
    ∫ x in torusCell n, g (proj5 hn x) =
      (2 * Real.pi) ^ (n - 5) * ∫ y in torusCell 5, g y := by
  have : IsFiniteMeasure (volume.restrict (torusCell (n - 5))) :=
    ⟨by simpa using volume_torusCell_lt_top (n - 5)⟩
  have hchg : ∫ x in torusCell n, g (proj5 hn x) =
      ∫ p in torusCell 5 ×ˢ torusCell (n - 5), g p.1 := by
    rw [← splitEquiv_preimage_torusCell hn]
    have h := (splitEquiv_measurePreserving hn).setIntegral_preimage_emb
      (splitEquiv hn).measurableEmbedding (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) => g p.1)
      (torusCell 5 ×ˢ torusCell (n - 5))
    simpa [splitEquiv_apply] using h
  rw [hchg]
  change ∫ p, g p.1 ∂(volume.restrict (torusCell 5 ×ˢ torusCell (n - 5))) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [MeasureTheory.integral_prod _ (hg.comp_fst (volume.restrict (torusCell (n - 5))))]
  simp only [MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
    smul_eq_mul, volume_torusCell_real]
  rw [MeasureTheory.integral_const_mul]

private lemma integrableOn_comp_proj5 {n : ℕ} (hn : 5 ≤ n) {E : Type*} [NormedAddCommGroup E]
    {g : (Fin 5 → ℝ) → E} (hg : IntegrableOn g (torusCell 5) volume) :
    IntegrableOn (fun x : Fin n → ℝ => g (proj5 hn x)) (torusCell n) volume := by
  have : IsFiniteMeasure (volume.restrict (torusCell (n - 5))) :=
    ⟨by simpa using volume_torusCell_lt_top (n - 5)⟩
  have hprod : Integrable (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) => g p.1)
      (volume.restrict (torusCell 5 ×ˢ torusCell (n - 5))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hg.comp_fst (volume.restrict (torusCell (n - 5)))
  have hcomp := ((splitEquiv_measurePreserving_torusCell hn).integrable_comp_emb
    (splitEquiv hn).measurableEmbedding).2 hprod
  exact hcomp.congr (Filter.Eventually.of_forall fun x => by simp [splitEquiv_apply])

private lemma aestronglyMeasurable_comp_proj5 {n : ℕ} (hn : 5 ≤ n) {E : Type*} [TopologicalSpace E]
    {g : (Fin 5 → ℝ) → E} (hg : AEStronglyMeasurable g (volume.restrict (torusCell 5))) :
    AEStronglyMeasurable (fun x : Fin n → ℝ => g (proj5 hn x)) (volume.restrict (torusCell n)) := by
  have hprod : AEStronglyMeasurable (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) => g p.1)
      (volume.restrict (torusCell 5 ×ˢ torusCell (n - 5))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hg.comp_fst
  have hcomp := hprod.comp_measurePreserving (splitEquiv_measurePreserving_torusCell hn)
  simpa [Function.comp_def, splitEquiv_apply] using hcomp

/-- Extension of the 5D energy solution and all its regularity/blowup properties to any `n ≥ 5`. -/
private theorem extend_to_higher_dim (n : ℕ) (hn : 5 ≤ n)
    (lam₅ Lam₅ : ℝ) (F₅ : Mat 73 5 → ℝ)
    (u₀₅ : (Fin 5 → ℝ) → (Fin 73 → ℝ))
    (u₅ : (Fin 5 → ℝ) → ℝ → (Fin 73 → ℝ))
    (hF₅ : IsUniformlyConvexDensity 73 5 F₅ lam₅ Lam₅)
    (hu₀₅_sm : ContDiff ℝ ∞ u₀₅)
    (hu₀₅_per : IsPeriodic2Pi 5 u₀₅)
    (hSol₅ : IsEnergySolution 73 5 F₅ u₀₅ u₅)
    (hu₅_sm : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => u₅ p.1 p.2)
      {p : (Fin 5 → ℝ) × ℝ |
        p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(distToSingSet (le_refl 5) p.1 = 0 ∧ p.2 = 0)})
    (hTime₅ : ∃ (c₁ C₁ t₀ : ℝ), 0 < c₁ ∧ c₁ ≤ C₁ ∧ -1 ≤ t₀ ∧ t₀ < 0 ∧
      ∀ t ∈ Set.Ioo t₀ 0,
        (∃ x : Fin 5 → ℝ, c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ vecNorm (u₅ x t)) ∧
        (∀ x : Fin 5 → ℝ, vecNorm (u₅ x t) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200)))
    (hSpace₅ : ∃ (c₂ C₂ r₀ : ℝ), 0 < c₂ ∧ c₂ ≤ C₂ ∧ 0 < r₀ ∧
      ∀ x : Fin 5 → ℝ, 0 < distToSingSet (le_refl 5) x → distToSingSet (le_refl 5) x < r₀ →
        c₂ * (distToSingSet (le_refl 5) x) ^ (-(1 : ℝ) / 100) ≤ vecNorm (u₅ x 0) ∧
        vecNorm (u₅ x 0) ≤ C₂ * (distToSingSet (le_refl 5) x) ^ (-(1 : ℝ) / 100)) :
    ∃ (lam Lam : ℝ) (F : Mat 73 n → ℝ)
      (u₀ : (Fin n → ℝ) → (Fin 73 → ℝ))
      (u : (Fin n → ℝ) → ℝ → (Fin 73 → ℝ)),
      IsUniformlyConvexDensity 73 n F lam Lam ∧
      ContDiff ℝ ∞ u₀ ∧
      IsPeriodic2Pi n u₀ ∧
      IsEnergySolution 73 n F u₀ u ∧
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
        {p : (Fin n → ℝ) × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(distToSingSet hn p.1 = 0 ∧ p.2 = 0)} ∧
      (∃ (c₁ C₁ t₀ : ℝ), 0 < c₁ ∧ c₁ ≤ C₁ ∧ -1 ≤ t₀ ∧ t₀ < 0 ∧
        ∀ t ∈ Set.Ioo t₀ 0,
          (∃ x : Fin n → ℝ, c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ vecNorm (u x t)) ∧
          (∀ x : Fin n → ℝ, vecNorm (u x t) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200)) ∧
          c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ (⨆ x : Fin n → ℝ, vecNorm (u x t)) ∧
          (⨆ x : Fin n → ℝ, vecNorm (u x t)) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200)) ∧
      (∃ (c₂ C₂ r₀ : ℝ), 0 < c₂ ∧ c₂ ≤ C₂ ∧ 0 < r₀ ∧
        ∀ x : Fin n → ℝ, 0 < distToSingSet hn x → distToSingSet hn x < r₀ →
          c₂ * (distToSingSet hn x) ^ (-(1 : ℝ) / 100) ≤ vecNorm (u x 0) ∧
          vecNorm (u x 0) ≤ C₂ * (distToSingSet hn x) ^ (-(1 : ℝ) / 100)) := by
  let F : Mat 73 n → ℝ := fun A => F₅ (projMat hn A) + tailQuad A
  let u₀ : (Fin n → ℝ) → (Fin 73 → ℝ) := fun x => u₀₅ (proj5 hn x)
  let u : (Fin n → ℝ) → ℝ → (Fin 73 → ℝ) := fun x t => u₅ (proj5 hn x) t
  have hproj_sm : ContDiff ℝ ∞ (proj5 hn) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin n => ℝ) (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin n)
  have hdist_eq : ∀ x : Fin n → ℝ, distToSingSet hn x = distToSingSet (le_refl 5) (proj5 hn x) := by
    intro x; rfl
  obtain ⟨Du₅, hDu₅_u_per, hDu₅_per, hDu₅_L2, hDu₅_cont, hDu₅_umeas, hDu₅_uint, hDu₅_Dmeas,
    hDu₅_Dint, hDu₅_grad, hDu₅_init, hDu₅_pde⟩ := hSol₅
  let Du : (Fin n → ℝ) → ℝ → Mat 73 n := fun x t a j =>
    if h : j.1 < 5 then Du₅ (proj5 hn x) t a ⟨j.1, h⟩ else 0
  have hDu_frob : ∀ x t, frobNormSq (Du x t) = frobNormSq (Du₅ (proj5 hn x) t) := by
    intro x t
    unfold frobNormSq frobInner
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsplit : ∑ j : Fin n, Du x t a j * Du x t a j =
        ∑ j : Fin n, if h : j.1 < 5 then Du₅ (proj5 hn x) t a ⟨j.1, h⟩ *
          Du₅ (proj5 hn x) t a ⟨j.1, h⟩ else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Du]
      split_ifs <;> ring
    rw [hsplit]
    have hfilt : ∑ j : Fin n, (if h : j.1 < 5 then
        Du₅ (proj5 hn x) t a ⟨j.1, h⟩ * Du₅ (proj5 hn x) t a ⟨j.1, h⟩ else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < 5),
          if h : j.1 < 5 then Du₅ (proj5 hn x) t a ⟨j.1, h⟩ * Du₅ (proj5 hn x) t a ⟨j.1, h⟩ else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun i _ => (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin n))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
      (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun i _ => by simp [i.2])
  -- Product splitting for spacetime (Fin n → ℝ) × ℝ ≃ᵐ ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ)
  let eST : ((Fin n → ℝ) × ℝ) ≃ᵐ ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) :=
    ((splitEquiv hn).prodCongr (MeasurableEquiv.refl ℝ)).trans
      ((MeasurableEquiv.prodAssoc).trans
        ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodComm)) |>.trans
          (MeasurableEquiv.prodAssoc).symm)
  have heST_apply : ∀ p : (Fin n → ℝ) × ℝ, eST p = ((proj5 hn p.1, p.2), tail5 hn p.1) := by
    intro p
    dsimp only [eST]
    simp only [MeasurableEquiv.coe_trans, Function.comp_apply]
    change (((splitEquiv hn p.1).1, p.2), (splitEquiv hn p.1).2) = _
    rw [splitEquiv_apply]
  have heST_symm_apply : ∀ q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ),
      eST.symm q = (join5 hn (q.1.1, q.2), q.1.2) := by
    intro q
    apply eST.injective
    rw [MeasurableEquiv.apply_symm_apply, heST_apply]
    ext i
    · simp [proj5, join5, i.2]
    · rfl
    · simp [tail5, join5]
  have heST_mp : MeasurePreserving eST volume volume := by
    unfold eST
    have h1 := (splitEquiv_measurePreserving hn).prod (MeasurePreserving.id (volume : Measure ℝ))
    have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc
        (α := Fin 5 → ℝ) (β := Fin (n - 5) → ℝ) (γ := ℝ)) volume volume :=
      MeasureTheory.measurePreserving_prodAssoc
        (volume : Measure (Fin 5 → ℝ)) (volume : Measure (Fin (n - 5) → ℝ)) (volume : Measure ℝ)
    have h3 : MeasurePreserving ((MeasurableEquiv.refl (Fin 5 → ℝ)).prodCongr
        (MeasurableEquiv.prodComm (α := Fin (n - 5) → ℝ) (β := ℝ))) volume volume :=
      (MeasurePreserving.id (volume : Measure (Fin 5 → ℝ))).prod
        (Measure.measurePreserving_swap
          (μ := (volume : Measure (Fin (n - 5) → ℝ))) (ν := (volume : Measure ℝ)))
    have h4' : MeasurePreserving (MeasurableEquiv.prodAssoc
        (α := Fin 5 → ℝ) (β := ℝ) (γ := Fin (n - 5) → ℝ)) volume volume :=
      MeasureTheory.measurePreserving_prodAssoc
        (volume : Measure (Fin 5 → ℝ)) (volume : Measure ℝ) (volume : Measure (Fin (n - 5) → ℝ))
    have h4 : MeasurePreserving (MeasurableEquiv.prodAssoc
        (α := Fin 5 → ℝ) (β := ℝ) (γ := Fin (n - 5) → ℝ)).symm volume volume :=
      h4'.symm _
    exact ((h4.comp h3).comp h2).comp h1
  have heST_pre : eST ⁻¹' ((torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5)) =
      torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0 := by
    ext p
    simp only [Set.mem_preimage, heST_apply, Set.mem_prod]
    have hcell := Set.ext_iff.mp (splitEquiv_preimage_torusCell hn) p.1
    simp only [Set.mem_preimage, splitEquiv_apply, Set.mem_prod] at hcell
    tauto
  have heST_mp_restr : MeasurePreserving eST
      (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0))
      (volume.restrict ((torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5))) := by
    rw [← heST_pre]
    exact heST_mp.restrict_preimage
      (((measurableSet_torusCell 5).prod measurableSet_Ioo).prod (measurableSet_torusCell (n - 5)))
  have : IsFiniteMeasure (volume.restrict (torusCell (n - 5))) :=
    ⟨by simpa using volume_torusCell_lt_top (n - 5)⟩
  -- Assemble IsEnergySolution 73 n F u₀ u
  have hSol_n : IsEnergySolution 73 n F u₀ u := by
    refine ⟨Du, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. u periodic
    · intro t ht x k
      exact hDu₅_u_per t ht (proj5 hn x) (fun i => k ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩)
    -- 2. Du periodic
    · intro t ht x k
      funext a j
      dsimp only [Du]
      split_ifs with hj
      · exact congrFun (congrFun (hDu₅_per t ht (proj5 hn x)
          (fun i => k ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩)) a) ⟨j.1, hj⟩
      · rfl
    -- 3. u(·, t) ∈ L^2(T^n)
    · intro t ht
      exact ⟨aestronglyMeasurable_comp_proj5 hn (hDu₅_L2 t ht).1,
        integrableOn_comp_proj5 hn (hDu₅_L2 t ht).2⟩
    -- 4. u ∈ C([-1, 0]; L^2(T^n))
    · intro t ht ε hε
      have hvol_pos : 0 < (2 * Real.pi) ^ (n - 5) := by positivity
      obtain ⟨δ, hδ, hcont⟩ := hDu₅_cont t ht (ε / (2 * Real.pi) ^ (n - 5)) (div_pos hε hvol_pos)
      refine ⟨δ, hδ, fun s hs hst => ?_⟩
      have hsub_int : IntegrableOn (fun y => vecNormSq (u₅ y s - u₅ y t)) (torusCell 5) volume := by
        have hcont_norm : Continuous (fun v : Fin 73 → ℝ => vecNormSq v) := by
          unfold vecNormSq vecInner; fun_prop
        have hmeas : AEStronglyMeasurable (fun y => vecNormSq (u₅ y s - u₅ y t))
            (volume.restrict (torusCell 5)) :=
          hcont_norm.comp_aestronglyMeasurable ((hDu₅_L2 s hs).1.sub (hDu₅_L2 t ht).1)
        refine (((hDu₅_L2 s hs).2.const_mul 2).add ((hDu₅_L2 t ht).2.const_mul 2)).mono' hmeas ?_
        filter_upwards with y
        rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
        exact vecNormSq_sub_le (u₅ y s) (u₅ y t)
      have heq := setIntegral_comp_proj5 hn hsub_int
      change ∫ x in torusCell n, vecNormSq (u₅ (proj5 hn x) s - u₅ (proj5 hn x) t) < ε
      rw [heq]
      have h1 := hcont s hs hst
      calc (2 * Real.pi) ^ (n - 5) * ∫ y in torusCell 5, vecNormSq (u₅ y s - u₅ y t)
          < (2 * Real.pi) ^ (n - 5) * (ε / (2 * Real.pi) ^ (n - 5)) :=
            mul_lt_mul_of_pos_left h1 hvol_pos
        _ = ε := mul_div_cancel₀ ε hvol_pos.ne'
    -- 5. u measurable on spacetime
    · have hprod : AEStronglyMeasurable
          (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) => u₅ q.1.1 q.1.2)
          (volume.restrict ((torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5))) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact hDu₅_umeas.comp_fst
      simpa [Function.comp_def, heST_apply] using hprod.comp_measurePreserving heST_mp_restr
    -- 6. |u|^2 integrable on spacetime
    · have hprod : Integrable
          (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) => vecNormSq (u₅ q.1.1 q.1.2))
          (volume.restrict ((torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5))) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact hDu₅_uint.comp_fst (volume.restrict (torusCell (n - 5)))
      have hcomp := (heST_mp_restr.integrable_comp_emb eST.measurableEmbedding).2 hprod
      exact hcomp.congr (Filter.Eventually.of_forall fun p => by simp [heST_apply, u])
    -- 7. Du measurable on spacetime
    · let liftMat : Mat 73 5 → Mat 73 n := fun A a j =>
        if h : j.1 < 5 then A a ⟨j.1, h⟩ else 0
      have hlift_cont : Continuous liftMat := by
        refine continuous_pi fun a => continuous_pi fun j => ?_
        dsimp only [liftMat]
        split_ifs
        · exact (continuous_apply _).comp (continuous_apply a)
        · exact continuous_const
      have hprod : AEStronglyMeasurable
          (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) => liftMat (Du₅ q.1.1 q.1.2))
          (volume.restrict ((torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5))) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (hlift_cont.comp_aestronglyMeasurable hDu₅_Dmeas).comp_fst
      simpa [Function.comp_def, heST_apply, liftMat, Du] using
        hprod.comp_measurePreserving heST_mp_restr
    -- 8. |Du|^2 integrable on spacetime
    · have hprod : Integrable
          (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) => frobNormSq (Du₅ q.1.1 q.1.2))
          (volume.restrict ((torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5))) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact hDu₅_Dint.comp_fst (volume.restrict (torusCell (n - 5)))
      have hcomp := (heST_mp_restr.integrable_comp_emb eST.measurableEmbedding).2 hprod
      refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
      simp [heST_apply, hDu_frob]
    -- 9. Distributional spatial gradient for a.e. t ∈ (-1, 0)
    · have hae_D5 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 0)),
          IntegrableOn (fun y => frobNormSq (Du₅ y t)) (torusCell 5) volume ∧
          AEStronglyMeasurable (fun y => Du₅ y t) (volume.restrict (torusCell 5)) := by
        have h1 : Integrable (fun p : (Fin 5 → ℝ) × ℝ => frobNormSq (Du₅ p.1 p.2))
            ((volume.restrict (torusCell 5)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 0))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hDu₅_Dint
        have h2 := h1.prod_left_ae
        have h3_meas : AEStronglyMeasurable (fun p : (Fin 5 → ℝ) × ℝ => Du₅ p.1 p.2)
            ((volume.restrict (torusCell 5)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 0))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hDu₅_Dmeas
        obtain ⟨gD, hgD_sm, hgD_ae⟩ := h3_meas
        have h3 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 0)),
            AEStronglyMeasurable (fun y => Du₅ y t) (volume.restrict (torusCell 5)) := by
          have hae_swap : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 0)),
              ∀ᵐ y ∂(volume.restrict (torusCell 5)), Du₅ y t = gD (y, t) :=
            Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hgD_ae)
          filter_upwards [hae_swap] with t ht
          exact ⟨fun y => gD (y, t), hgD_sm.comp_measurable (measurable_id.prodMk measurable_const),
            ht⟩
        filter_upwards [h2, h3] with t ht1 ht2
        exact ⟨ht1, ht2⟩
      filter_upwards [hDu₅_grad, ae_restrict_mem measurableSet_Ioo, hae_D5] with t ht_grad ht_oo ht_D5
      intro ψ hψ hψ_per a j
      have hjoin_sm : ContDiff ℝ ∞ (join5 hn) := by
        refine contDiff_pi.mpr fun k => ?_
        unfold join5
        split_ifs
        · exact (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) _).comp contDiff_fst
        · exact (contDiff_apply ℝ (fun _ : Fin (n - 5) => ℝ) _).comp contDiff_snd
      have hψ_bdd : ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ x ∈ torusCell n, |ψ x| ≤ Cψ ∧ |partialX ψ j x| ≤ Cψ := by
        let Kbox := Set.pi Set.univ fun _ : Fin n => Set.Icc (-Real.pi) Real.pi
        have hK : IsCompact Kbox := isCompact_univ_pi fun _ => isCompact_Icc
        obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
        have hd_cont : Continuous (fun x => partialX ψ j x) :=
          (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
        obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hd_cont.continuousOn
        refine ⟨max (max C1 C2) 0, le_max_right _ _, fun x hx => ?_⟩
        have hmem : x ∈ Kbox := fun i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
        have h1 : |ψ x| ≤ C1 := by simpa [Real.norm_eq_abs] using hC1 x hmem
        have h2 : |partialX ψ j x| ≤ C2 := by simpa [Real.norm_eq_abs] using hC2 x hmem
        exact ⟨h1.trans ((le_max_left C1 C2).trans (le_max_left _ _)),
          h2.trans ((le_max_right C1 C2).trans (le_max_left _ _))⟩
      obtain ⟨Cψ, hCψ_nn, hCψ⟩ := hψ_bdd
      -- Change variables to torusCell 5 × torusCell (n - 5)
      have hchg_L : ∫ x in torusCell n, Du x t a j * ψ x =
          ∫ p in torusCell 5 ×ˢ torusCell (n - 5), Du (join5 hn p) t a j * ψ (join5 hn p) := by
        rw [← splitEquiv_preimage_torusCell hn]
        have h := (splitEquiv_measurePreserving hn).setIntegral_preimage_emb
          (splitEquiv hn).measurableEmbedding
          (fun p => Du (join5 hn p) t a j * ψ (join5 hn p))
          (torusCell 5 ×ˢ torusCell (n - 5))
        simpa [splitEquiv_apply, join5_proj5_tail5] using h
      have hchg_R : ∫ x in torusCell n, u x t a * partialX ψ j x =
          ∫ p in torusCell 5 ×ˢ torusCell (n - 5),
            u₅ p.1 t a * partialX ψ j (join5 hn p) := by
        rw [← splitEquiv_preimage_torusCell hn]
        have h := (splitEquiv_measurePreserving hn).setIntegral_preimage_emb
          (splitEquiv hn).measurableEmbedding
          (fun p => u₅ p.1 t a * partialX ψ j (join5 hn p))
          (torusCell 5 ×ˢ torusCell (n - 5))
        simpa [u, splitEquiv_apply, join5_proj5_tail5] using h
      -- Integrability of both product integrands
      have hInt_R : IntegrableOn (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) =>
          u₅ p.1 t a * partialX ψ j (join5 hn p))
          (torusCell 5 ×ˢ torusCell (n - 5)) volume := by
        have hmeas_u : AEStronglyMeasurable (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) => u₅ p.1 t a)
            (volume.restrict (torusCell 5 ×ˢ torusCell (n - 5))) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact ((continuous_apply a).comp_aestronglyMeasurable
            (hDu₅_L2 t ⟨ht_oo.1.le, ht_oo.2.le⟩).1).comp_fst
        have hcont_dψ : Continuous (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) =>
            partialX ψ j (join5 hn p)) :=
          ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).comp hjoin_sm.continuous
        have hdom_5 : IntegrableOn (fun y => Cψ * (1 + vecNormSq (u₅ y t))) (torusCell 5) volume :=
          ((integrableOn_const (volume_torusCell_lt_top 5).ne).add
            (hDu₅_L2 t ⟨ht_oo.1.le, ht_oo.2.le⟩).2).const_mul Cψ
        have hdom_prod : IntegrableOn (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) =>
            Cψ * (1 + vecNormSq (u₅ p.1 t))) (torusCell 5 ×ˢ torusCell (n - 5)) volume := by
          change Integrable _ (volume.restrict (torusCell 5 ×ˢ torusCell (n - 5)))
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact hdom_5.comp_fst (volume.restrict (torusCell (n - 5)))
        refine hdom_prod.mono' (hmeas_u.mul hcont_dψ.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem
          ((measurableSet_torusCell 5).prod (measurableSet_torusCell (n - 5)))] with p hp
        have hmem_n : join5 hn p ∈ torusCell n := by
          rw [← splitEquiv_preimage_torusCell hn, Set.mem_preimage, ← splitEquiv_symm_apply,
            MeasurableEquiv.apply_symm_apply]
          exact hp
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |u₅ p.1 t a| ≤ 1 + vecNormSq (u₅ p.1 t) := by
          have hsq : (u₅ p.1 t a) ^ 2 ≤ vecNormSq (u₅ p.1 t) :=
            Finset.single_le_sum (f := fun b : Fin 73 => u₅ p.1 t b * u₅ p.1 t b)
              (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a) |> fun h => by rwa [sq]
          have habs : |u₅ p.1 t a| ≤ 1 + (u₅ p.1 t a) ^ 2 := by
            cases abs_cases (u₅ p.1 t a) <;> nlinarith [sq_nonneg (|u₅ p.1 t a| - 1)]
          linarith
        have h2 := (hCψ (join5 hn p) hmem_n).2
        nlinarith [abs_nonneg (u₅ p.1 t a), abs_nonneg (partialX ψ j (join5 hn p))]
      rw [hchg_L, hchg_R]
      by_cases hj : j.1 < 5
      · -- Active coordinate j < 5: integrate in y₁ first, then y₂
        let j5 : Fin 5 := ⟨j.1, hj⟩
        have hInt_L : IntegrableOn (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) =>
            Du (join5 hn p) t a j * ψ (join5 hn p))
            (torusCell 5 ×ˢ torusCell (n - 5)) volume := by
          have hmeas_D : AEStronglyMeasurable
              (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) => Du₅ p.1 t a j5)
              (volume.restrict (torusCell 5 ×ˢ torusCell (n - 5))) := by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
            have hc : Continuous (fun A : Mat 73 5 => A a j5) :=
              (continuous_apply j5).comp (continuous_apply a)
            exact (hc.comp_aestronglyMeasurable ht_D5.2).comp_fst
          have hcont_ψ : Continuous (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) => ψ (join5 hn p)) :=
            hψ.continuous.comp hjoin_sm.continuous
          have hdom_5 : IntegrableOn (fun y => Cψ * (1 + frobNormSq (Du₅ y t)))
              (torusCell 5) volume :=
            ((integrableOn_const (volume_torusCell_lt_top 5).ne).add ht_D5.1).const_mul Cψ
          have hdom_prod : IntegrableOn (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) =>
              Cψ * (1 + frobNormSq (Du₅ p.1 t))) (torusCell 5 ×ˢ torusCell (n - 5)) volume := by
            change Integrable _ (volume.restrict (torusCell 5 ×ˢ torusCell (n - 5)))
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
            exact hdom_5.comp_fst (volume.restrict (torusCell (n - 5)))
          have heq_D : (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) => Du (join5 hn p) t a j * ψ (join5 hn p)) =
              (fun p => Du₅ p.1 t a j5 * ψ (join5 hn p)) := by
            funext p
            have hproj : proj5 hn (join5 hn p) = p.1 := by
              funext i; simp [proj5, join5, i.2]
            simp [Du, hj, j5, hproj]
          rw [heq_D]
          refine hdom_prod.mono' (hmeas_D.mul hcont_ψ.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem
            ((measurableSet_torusCell 5).prod (measurableSet_torusCell (n - 5)))] with p hp
          have hmem_n : join5 hn p ∈ torusCell n := by
            rw [← splitEquiv_preimage_torusCell hn, Set.mem_preimage, ← splitEquiv_symm_apply,
              MeasurableEquiv.apply_symm_apply]
            exact hp
          rw [Real.norm_eq_abs, abs_mul]
          have hsq : (Du₅ p.1 t a j5) ^ 2 ≤ frobNormSq (Du₅ p.1 t) := by
            unfold frobNormSq frobInner
            rw [sq]
            exact le_trans
              (Finset.single_le_sum (f := fun k : Fin 5 => Du₅ p.1 t a k * Du₅ p.1 t a k)
                (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j5))
              (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
                (Finset.mem_univ a))
          have h1 : |Du₅ p.1 t a j5| ≤ 1 + frobNormSq (Du₅ p.1 t) := by
            have habs : |Du₅ p.1 t a j5| ≤ 1 + (Du₅ p.1 t a j5) ^ 2 := by
              cases abs_cases (Du₅ p.1 t a j5) <;> nlinarith [sq_nonneg (|Du₅ p.1 t a j5| - 1)]
            linarith
          have h2 := (hCψ (join5 hn p) hmem_n).1
          nlinarith [abs_nonneg (Du₅ p.1 t a j5), abs_nonneg (ψ (join5 hn p))]
        have hL_p : Integrable (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) =>
            Du (join5 hn p) t a j * ψ (join5 hn p))
            ((volume.restrict (torusCell 5)).prod (volume.restrict (torusCell (n - 5)))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hInt_L
        have hR_p : Integrable (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) =>
            u₅ p.1 t a * partialX ψ j (join5 hn p))
            ((volume.restrict (torusCell 5)).prod (volume.restrict (torusCell (n - 5)))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hInt_R
        change ∫ p, Du (join5 hn p) t a j * ψ (join5 hn p)
            ∂(volume.restrict (torusCell 5 ×ˢ torusCell (n - 5))) =
          -(∫ p, u₅ p.1 t a * partialX ψ j (join5 hn p)
            ∂(volume.restrict (torusCell 5 ×ˢ torusCell (n - 5))))
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          MeasureTheory.integral_prod_symm _ hL_p,
          MeasureTheory.integral_prod_symm _ hR_p,
          ← MeasureTheory.integral_neg]
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_torusCell (n - 5)) fun y₂ _ => ?_
        let ψ5 : (Fin 5 → ℝ) → ℝ := fun y₁ => ψ (join5 hn (y₁, y₂))
        have hψ5_sm : ContDiff ℝ ∞ ψ5 :=
          hψ.comp (hjoin_sm.comp (contDiff_id.prodMk contDiff_const))
        have hψ5_per : IsPeriodic2Pi 5 ψ5 := by
          intro y₁ k
          let kn : Fin n → ℤ := fun i => if hi : i.1 < 5 then k ⟨i.1, hi⟩ else 0
          have heq : join5 hn (fun i => y₁ i + 2 * Real.pi * (k i : ℝ), y₂) =
              fun i => join5 hn (y₁, y₂) i + 2 * Real.pi * (kn i : ℝ) := by
            funext i; unfold join5 kn; split_ifs <;> simp
          exact (congrArg ψ heq).trans (hψ_per (join5 hn (y₁, y₂)) kn)
        have h5_eq := ht_grad ψ5 hψ5_sm hψ5_per a j5
        have hL_eq : (fun y₁ => Du (join5 hn (y₁, y₂)) t a j * ψ (join5 hn (y₁, y₂))) =
            (fun y₁ => Du₅ y₁ t a j5 * ψ5 y₁) := by
          funext y₁
          have hproj : proj5 hn (join5 hn (y₁, y₂)) = y₁ := by
            funext i; simp [proj5, join5, i.2]
          simp [Du, hj, j5, ψ5, hproj]
        have hR_eq : (fun y₁ => u₅ y₁ t a * partialX ψ j (join5 hn (y₁, y₂))) =
            (fun y₁ => u₅ y₁ t a * partialX ψ5 j5 y₁) := by
          funext y₁
          congr 1
          unfold partialX ψ5
          have h1 : HasFDerivAt (fun z => join5 hn (z, y₂))
              (ContinuousLinearMap.pi fun k : Fin n =>
                if hk : k.1 < 5 then
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) ⟨k.1, hk⟩
                else 0) y₁ := by
            rw [hasFDerivAt_pi]
            intro k
            unfold join5
            split_ifs with hk
            · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) ⟨k.1, hk⟩).hasFDerivAt
            · exact hasFDerivAt_const _ _
          have hcomp := ((hψ.differentiable (by simp) _).hasFDerivAt.comp y₁ h1).fderiv
          change fderiv ℝ ψ (join5 hn (y₁, y₂)) (Pi.single j 1) =
            fderiv ℝ (ψ ∘ fun z => join5 hn (z, y₂)) y₁ (Pi.single j5 1)
          rw [hcomp]
          simp only [ContinuousLinearMap.comp_apply]
          congr 1
          funext k
          simp only [ContinuousLinearMap.pi_apply]
          split_ifs with hk
          · by_cases hkj : k = j
            · subst hkj; simp [j5, Pi.single_eq_same]
            · have hne : (⟨k.1, hk⟩ : Fin 5) ≠ j5 := by
                intro heq; apply hkj; exact Fin.ext (congrArg (Fin.val (n := 5)) heq)
              simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hne]
          · have hkj : k ≠ j := by intro heq; subst heq; exact hk hj
            simp [Pi.single_eq_of_ne hkj]
        rw [hL_eq, hR_eq, h5_eq]
      · -- Passive coordinate j ≥ 5: LHS = 0 and RHS integrates ∂_j ψ over torusCell (n - 5) = 0
        have hLHS0 : ∫ p in torusCell 5 ×ˢ torusCell (n - 5),
            Du (join5 hn p) t a j * ψ (join5 hn p) = 0 := by
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun p _ => ?_
          simp [Du, hj]
        rw [hLHS0]
        symm
        rw [neg_eq_zero, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hInt_R]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y₁ _ => ?_
        dsimp only
        rw [MeasureTheory.integral_const_mul]
        let ψtail : (Fin (n - 5) → ℝ) → ℝ := fun y₂ => ψ (join5 hn (y₁, y₂))
        let jt : Fin (n - 5) := ⟨j.1 - 5, by omega⟩
        have hψtail_sm : ContDiff ℝ ∞ ψtail :=
          hψ.comp (hjoin_sm.comp (contDiff_const.prodMk contDiff_id))
        have hψtail_per : IsPeriodic2Pi (n - 5) ψtail := by
          intro y₂ k
          let kn : Fin n → ℤ := fun i => if hi : i.1 < 5 then 0 else k ⟨i.1 - 5, by omega⟩
          have heq : join5 hn (y₁, fun i => y₂ i + 2 * Real.pi * (k i : ℝ)) =
              fun i => join5 hn (y₁, y₂) i + 2 * Real.pi * (kn i : ℝ) := by
            funext i; unfold join5 kn; split_ifs <;> simp
          exact (congrArg ψ heq).trans (hψ_per (join5 hn (y₁, y₂)) kn)
        have hd_eq : (fun y₂ => partialX ψ j (join5 hn (y₁, y₂))) =
            (fun y₂ => partialX ψtail jt y₂) := by
          funext y₂
          unfold partialX ψtail
          have h1 : HasFDerivAt (fun z => join5 hn (y₁, z))
              (ContinuousLinearMap.pi fun k : Fin n =>
                if hk : k.1 < 5 then 0 else
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 5) => ℝ)
                    ⟨k.1 - 5, by omega⟩) y₂ := by
            rw [hasFDerivAt_pi]
            intro k
            unfold join5
            split_ifs with hk
            · exact hasFDerivAt_const _ _
            · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 5) => ℝ)
                ⟨k.1 - 5, by omega⟩).hasFDerivAt
          have hcomp := ((hψ.differentiable (by simp) _).hasFDerivAt.comp y₂ h1).fderiv
          change fderiv ℝ ψ (join5 hn (y₁, y₂)) (Pi.single j 1) =
            fderiv ℝ (ψ ∘ fun z => join5 hn (y₁, z)) y₂ (Pi.single jt 1)
          rw [hcomp]
          simp only [ContinuousLinearMap.comp_apply]
          congr 1
          funext k
          simp only [ContinuousLinearMap.pi_apply]
          split_ifs with hk
          · have hkj : k ≠ j := by intro heq; subst heq; exact hj hk
            simp [Pi.single_eq_of_ne hkj]
          · by_cases hkj : k = j
            · subst hkj; simp [jt, Pi.single_eq_same]
            · have hne : (⟨k.1 - 5, by omega⟩ : Fin (n - 5)) ≠ jt := by
                intro heq; apply hkj; ext; have := congrArg Fin.val heq; dsimp [jt] at this; omega
              simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hne]
        rw [hd_eq, periodic_integral_partialX_eq_zero hψtail_sm hψtail_per jt, mul_zero]
    -- 10. Initial trace u(·, -1) =ᵐ u₀
    · have hprod : (fun p : (Fin 5 → ℝ) × (Fin (n - 5) → ℝ) => u₅ p.1 (-1)) =ᵐ[
          volume.restrict (torusCell 5 ×ˢ torusCell (n - 5))]
          (fun p => u₀₅ p.1) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact Measure.quasiMeasurePreserving_fst.ae hDu₅_init
      have hcomp := (splitEquiv_measurePreserving_torusCell hn).quasiMeasurePreserving.ae_eq_comp hprod
      simpa [Function.comp_def, splitEquiv_apply, u, u₀] using hcomp
    -- 11. Distributional PDE on T^n × (-1, 0)
    · intro φ hφ hφ_per ⟨a, b, ha1, hab, hb0, hφ_supp⟩
      have hjoin_sm : ContDiff ℝ ∞ (join5 hn) := by
        refine contDiff_pi.mpr fun k => ?_
        unfold join5
        split_ifs
        · exact (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) _).comp contDiff_fst
        · exact (contDiff_apply ℝ (fun _ : Fin (n - 5) => ℝ) _).comp contDiff_snd
      -- Uniform bounds on φ_t and Dφ on the compact closure of torusCell n × [-1, 0]
      have hφ_bds : ∃ Cφ : ℝ, 0 ≤ Cφ ∧
          ∀ p ∈ torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
            vecNorm (deriv (fun s => φ (p.1, s)) p.2) ≤ Cφ ∧
            Real.sqrt (frobNormSq (spatialGradAt (fun x => φ (x, p.2)) p.1)) ≤ Cφ := by
        let Kst : Set ((Fin n → ℝ) × ℝ) :=
          (Set.pi Set.univ fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) ×ˢ Set.Icc (-1 : ℝ) 0
        have hKst : IsCompact Kst :=
          (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
        have hdt_cont : Continuous (fun p : (Fin n → ℝ) × ℝ =>
            vecNorm (deriv (fun s => φ (p.1, s)) p.2)) := by
          have hEq : ∀ p : (Fin n → ℝ) × ℝ,
              deriv (fun s => φ (p.1, s)) p.2 = fderiv ℝ φ p (0, 1) := by
            intro p
            have h1 := (hφ.differentiable (by simp) p).hasFDerivAt
            have h2 : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
              (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
            exact (h1.comp_hasDerivAt p.2 h2).deriv
          have hEq2 : (fun p : (Fin n → ℝ) × ℝ => vecNorm (deriv (fun s => φ (p.1, s)) p.2)) =
              (fun p => vecNorm (fderiv ℝ φ p (0, 1))) := funext fun p => congrArg vecNorm (hEq p)
          rw [hEq2]
          unfold vecNorm vecNormSq vecInner
          have hfd : Continuous (fun p : (Fin n → ℝ) × ℝ => fderiv ℝ φ p (0, 1)) :=
            (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
          fun_prop
        have hdx_cont : Continuous (fun p : (Fin n → ℝ) × ℝ =>
            Real.sqrt (frobNormSq (spatialGradAt (fun x => φ (x, p.2)) p.1))) := by
          have hEq : ∀ p : (Fin n → ℝ) × ℝ,
              spatialGradAt (fun x => φ (x, p.2)) p.1 =
              fun c j => (fderiv ℝ φ p (Pi.single j 1, 0)) c := by
            intro p; funext c j
            unfold spatialGradAt partialX
            have h1 := (hφ.differentiable (by simp) p).hasFDerivAt
            have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 73 => ℝ) c).hasFDerivAt (x := φ p)
            have hinj : HasFDerivAt (fun y : Fin n → ℝ => (y, p.2))
                (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) p.1 :=
              (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
            change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 73 => ℝ) c ∘ φ) ∘
              fun y : Fin n → ℝ => (y, p.2)) p.1 (Pi.single j 1) = _
            rw [((hproj.comp p h1).comp p.1 hinj).fderiv]
            simp
          have hEq2 : (fun p : (Fin n → ℝ) × ℝ =>
              Real.sqrt (frobNormSq (spatialGradAt (fun x => φ (x, p.2)) p.1))) =
              (fun p => Real.sqrt (frobNormSq (fun c j => (fderiv ℝ φ p (Pi.single j 1, 0)) c))) :=
            funext fun p => by rw [hEq p]
          rw [hEq2]
          unfold frobNormSq frobInner
          have hfd : Continuous (fun p : (Fin n → ℝ) × ℝ => fun (c : Fin 73) (j : Fin n) =>
              (fderiv ℝ φ p (Pi.single j 1, 0)) c) :=
            continuous_pi fun c => continuous_pi fun j =>
              (continuous_apply c).comp ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
          have hcont_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin n → ℝ) × ℝ → ℝ),
              (∀ i ∈ s, Continuous (f i)) → Continuous (fun p => ∑ i ∈ s, f i p) := by
            intro ι s f hf
            classical
            induction s using Finset.induction_on with
            | empty => simp [continuous_const]
            | insert a s ha ih =>
                simp_rw [Finset.sum_insert ha]
                exact (hf a (Finset.mem_insert_self a s)).add
                  (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
          exact (hcont_sum Finset.univ _ fun c _ => hcont_sum Finset.univ _ fun j _ =>
            (((continuous_apply j).comp ((continuous_apply c).comp hfd)).mul
              ((continuous_apply j).comp ((continuous_apply c).comp hfd)))).sqrt
        obtain ⟨C1, hC1⟩ := hKst.exists_bound_of_continuousOn hdt_cont.continuousOn
        obtain ⟨C2, hC2⟩ := hKst.exists_bound_of_continuousOn hdx_cont.continuousOn
        refine ⟨max (max C1 C2) 0, le_max_right _ _, fun p hp => ?_⟩
        have hmem : p ∈ Kst := ⟨fun i _ => Set.Ioc_subset_Icc_self (hp.1 i (Set.mem_univ i)),
          ⟨hp.2.1.le, hp.2.2.le⟩⟩
        have h1 : vecNorm (deriv (fun s => φ (p.1, s)) p.2) ≤ C1 := by
          simpa [Real.norm_of_nonneg (vecNorm_nonneg _)] using hC1 p hmem
        have h2 : Real.sqrt (frobNormSq (spatialGradAt (fun x => φ (x, p.2)) p.1)) ≤ C2 := by
          simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hC2 p hmem
        exact ⟨h1.trans ((le_max_left C1 C2).trans (le_max_left _ _)),
          h2.trans ((le_max_right C1 C2).trans (le_max_left _ _))⟩
      obtain ⟨Cφ, hCφ_nn, hCφ⟩ := hφ_bds
      -- Rewrite both spacetime integrals via eST to ((torusCell 5 × (-1, 0)) × torusCell (n - 5))
      let FL : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) → ℝ := fun q =>
        vecInner (u₅ q.1.1 q.1.2) (deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2)
      let FR : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) → ℝ := fun q =>
        frobInner (fluxOf F (Du (join5 hn (q.1.1, q.2)) q.1.2))
          (spatialGradAt (fun x => φ (x, q.1.2)) (join5 hn (q.1.1, q.2)))
      have hchgL : ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
          vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
          ∫ q in (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5), FL q := by
        rw [← heST_pre]
        have h := heST_mp.setIntegral_preimage_emb eST.measurableEmbedding FL
          ((torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5))
        simpa [FL, u, heST_apply, join5_proj5_tail5] using h
      have hchgR : ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
          frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) =
          ∫ q in (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5), FR q := by
        rw [← heST_pre]
        have h := heST_mp.setIntegral_preimage_emb eST.measurableEmbedding FR
          ((torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5))
        simpa [FR, heST_apply, join5_proj5_tail5] using h
      -- Compute fluxOf F (Du x t) explicitly: zero on passive cols, fluxOf F₅ (Du₅) on active cols
      have hFR_eq : ∀ q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ),
          FR q = frobInner (fluxOf F₅ (Du₅ q.1.1 q.1.2))
            (spatialGradAt (fun y₁ => φ (join5 hn (y₁, q.2), q.1.2)) q.1.1) := by
        intro q
        unfold FR frobInner
        refine Finset.sum_congr rfl fun c _ => ?_
        have hproj_join : proj5 hn (join5 hn (q.1.1, q.2)) = q.1.1 := by
          funext i; simp [proj5, join5, i.2]
        have hprojMat_Du : projMat hn (Du (join5 hn (q.1.1, q.2)) q.1.2) = Du₅ q.1.1 q.1.2 := by
          funext b i; simp [projMat, Du, i.2, hproj_join]
        have hterm : ∀ j : Fin n,
            fluxOf F (Du (join5 hn (q.1.1, q.2)) q.1.2) c j *
              spatialGradAt (fun x => φ (x, q.1.2)) (join5 hn (q.1.1, q.2)) c j =
            if hj : j.1 < 5 then
              fluxOf F₅ (Du₅ q.1.1 q.1.2) c ⟨j.1, hj⟩ *
                spatialGradAt (fun y₁ => φ (join5 hn (y₁, q.2), q.1.2)) q.1.1 c ⟨j.1, hj⟩
            else 0 := by
          intro j
          rw [extended_flux_eq hn hF₅.2.2.1 _ c j, hprojMat_Du]
          by_cases hj : j.1 < 5
          · simp only [hj, ↓reduceDIte]
            congr 1
            unfold spatialGradAt partialX
            have h1 : HasFDerivAt (fun z => join5 hn (z, q.2))
                (ContinuousLinearMap.pi fun k : Fin n =>
                  if hk : k.1 < 5 then
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) ⟨k.1, hk⟩
                  else 0) q.1.1 := by
              rw [hasFDerivAt_pi]
              intro k; unfold join5
              split_ifs with hk
              · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) ⟨k.1, hk⟩).hasFDerivAt
              · exact hasFDerivAt_const _ _
            have hφx : DifferentiableAt ℝ (fun x => φ (x, q.1.2) c) (join5 hn (q.1.1, q.2)) :=
              ((contDiff_apply ℝ (fun _ : Fin 73 => ℝ) c).comp
                (hφ.comp (contDiff_id.prodMk contDiff_const))).differentiable (by simp) _
            change fderiv ℝ (fun x => φ (x, q.1.2) c) (join5 hn (q.1.1, q.2)) (Pi.single j 1) =
              fderiv ℝ ((fun x => φ (x, q.1.2) c) ∘ fun z => join5 hn (z, q.2)) q.1.1
                (Pi.single ⟨j.1, hj⟩ 1)
            rw [(hφx.hasFDerivAt.comp q.1.1 h1).fderiv]
            simp only [ContinuousLinearMap.comp_apply]
            congr 1
            funext k
            simp only [ContinuousLinearMap.pi_apply]
            split_ifs with hk
            · by_cases hkj : k = j
              · subst hkj; simp [Pi.single_eq_same]
              · have hne : (⟨k.1, hk⟩ : Fin 5) ≠ ⟨j.1, hj⟩ := by
                  intro heq; apply hkj; exact Fin.ext (congrArg (Fin.val (n := 5)) heq)
                simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hne]
            · have hkj : k ≠ j := by intro heq; subst heq; exact hk hj
              simp [Pi.single_eq_of_ne hkj]
          · simp [hj, Du]
        simp_rw [hterm]
        have hfilt : ∑ j : Fin n, (if hj : j.1 < 5 then
            fluxOf F₅ (Du₅ q.1.1 q.1.2) c ⟨j.1, hj⟩ *
              spatialGradAt (fun y₁ => φ (join5 hn (y₁, q.2), q.1.2)) q.1.1 c ⟨j.1, hj⟩ else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < 5),
              if hj : j.1 < 5 then
                fluxOf F₅ (Du₅ q.1.1 q.1.2) c ⟨j.1, hj⟩ *
                  spatialGradAt (fun y₁ => φ (join5 hn (y₁, q.2), q.1.2)) q.1.1 c ⟨j.1, hj⟩
              else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
        rw [hfilt]
        symm
        refine Finset.sum_bij (fun i _ => (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin n))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
          (fun i _ => by simp [i.2])
      -- Integrability of FL and FR on the product
      have hFL_int : Integrable FL
          ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
            (volume.restrict (torusCell (n - 5)))) := by
        have hdom : Integrable (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) =>
            Cφ * (1 + vecNormSq (u₅ q.1.1 q.1.2)))
            ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
              (volume.restrict (torusCell (n - 5)))) := by
          have h5 : IntegrableOn (fun p : (Fin 5 → ℝ) × ℝ => Cφ * (1 + vecNormSq (u₅ p.1 p.2)))
              (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
            have hvol : volume (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ≠ ⊤ := by
              rw [Measure.volume_eq_prod, Measure.prod_prod]
              exact ENNReal.mul_ne_top (volume_torusCell_lt_top 5).ne (by simp [Real.volume_Ioo])
            exact ((integrableOn_const hvol).add hDu₅_uint).const_mul Cφ
          exact h5.comp_fst (volume.restrict (torusCell (n - 5)))
        have hae_sum : ∀ {ι : Type} (s : Finset ι)
            (f : ι → ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) → ℝ),
            (∀ i ∈ s, AEStronglyMeasurable (f i)
              ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
                (volume.restrict (torusCell (n - 5))))) →
            AEStronglyMeasurable (fun q => ∑ i ∈ s, f i q)
              ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
                (volume.restrict (torusCell (n - 5)))) := by
          intro ι s f hf
          classical
          induction s using Finset.induction_on with
          | empty => simp [aestronglyMeasurable_const]
          | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact (hf a (Finset.mem_insert_self a s)).add
                (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
        have hmeas : AEStronglyMeasurable FL
            ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
              (volume.restrict (torusCell (n - 5)))) := by
          unfold FL vecInner
          refine hae_sum Finset.univ
            (fun (c : Fin 73) q => u₅ q.1.1 q.1.2 c * deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2 c)
            fun c _ => ?_
          have h1 : AEStronglyMeasurable
              (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) => u₅ q.1.1 q.1.2 c)
              ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
                (volume.restrict (torusCell (n - 5)))) :=
            ((continuous_apply c).comp_aestronglyMeasurable hDu₅_umeas).comp_fst
          have h2 : Continuous (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) =>
              deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2 c) := by
            have hEq : (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) =>
                deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2 c) =
                (fun q => (fderiv ℝ φ (join5 hn (q.1.1, q.2), q.1.2) (0, 1)) c) := by
              funext q
              have h1 := (hφ.differentiable (by simp) (join5 hn (q.1.1, q.2), q.1.2)).hasFDerivAt
              have h2 : HasDerivAt (fun s : ℝ => (join5 hn (q.1.1, q.2), s)) (0, 1) q.1.2 :=
                (hasDerivAt_const q.1.2 _).prodMk (hasDerivAt_id q.1.2)
              exact congrFun (h1.comp_hasDerivAt q.1.2 h2).deriv c
            rw [hEq]
            exact (continuous_apply c).comp
              (((hφ.continuous_fderiv (by simp)).comp
                ((hjoin_sm.continuous.comp
                  ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
                  (continuous_snd.comp continuous_fst))).clm_apply continuous_const)
          exact h1.mul h2.aestronglyMeasurable
        refine hdom.mono' hmeas ?_
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        filter_upwards [ae_restrict_mem
          (((measurableSet_torusCell 5).prod measurableSet_Ioo).prod
            (measurableSet_torusCell (n - 5)))] with q hq
        have hmem_n : (join5 hn (q.1.1, q.2), q.1.2) ∈ torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0 := by
          rw [← heST_pre, Set.mem_preimage, ← heST_symm_apply, MeasurableEquiv.apply_symm_apply]
          exact hq
        rw [Real.norm_eq_abs]
        -- Cauchy-Schwarz: |vecInner u v| ≤ vecNorm u * vecNorm v ≤ (1 + vecNormSq u) * Cφ
        have hcs : |FL q| ≤ vecNorm (u₅ q.1.1 q.1.2) *
            vecNorm (deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2) := by
          unfold FL
          have hsq : (vecInner (u₅ q.1.1 q.1.2)
              (deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2)) ^ 2 ≤
              vecNormSq (u₅ q.1.1 q.1.2) *
              vecNormSq (deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2) := by
            unfold vecNormSq vecInner
            have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (u₅ q.1.1 q.1.2) (deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2)
            simp_rw [← sq]
            exact h
          have h1 : (|vecInner (u₅ q.1.1 q.1.2)
              (deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2)|) ^ 2 ≤
              (vecNorm (u₅ q.1.1 q.1.2) *
                vecNorm (deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2)) ^ 2 := by
            rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]
            exact hsq
          nlinarith [abs_nonneg (vecInner (u₅ q.1.1 q.1.2)
              (deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2)),
            mul_nonneg (vecNorm_nonneg (u₅ q.1.1 q.1.2))
              (vecNorm_nonneg (deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2))]
        have hvn : vecNorm (u₅ q.1.1 q.1.2) ≤ 1 + vecNormSq (u₅ q.1.1 q.1.2) := by
          nlinarith [vecNorm_sq (u₅ q.1.1 q.1.2), sq_nonneg (vecNorm (u₅ q.1.1 q.1.2) - 1)]
        have hbd := (hCφ _ hmem_n).1
        nlinarith [vecNorm_nonneg (u₅ q.1.1 q.1.2),
          vecNorm_nonneg (deriv (fun s => φ (join5 hn (q.1.1, q.2), s)) q.1.2)]
      have hFR_int : Integrable FR
          ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
            (volume.restrict (torusCell (n - 5)))) := by
        -- Use flux_monotone_and_lipschitz to bound |fluxOf F₅ (Du₅)| ≤ |fluxOf F₅ 0| + Lam₅ * |Du₅|
        let C0 : ℝ := Real.sqrt (frobNormSq (fluxOf F₅ 0))
        have hLam₅_pos : 0 < Lam₅ := lt_of_lt_of_le hF₅.1 hF₅.2.1
        let Cflux : ℝ := Cφ * (C0 + Lam₅)
        have hCflux_nn : 0 ≤ Cflux := by positivity
        have hdom : Integrable (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) =>
            Cflux * (1 + frobNormSq (Du₅ q.1.1 q.1.2)))
            ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
              (volume.restrict (torusCell (n - 5)))) := by
          have h5 : IntegrableOn (fun p : (Fin 5 → ℝ) × ℝ => Cflux * (1 + frobNormSq (Du₅ p.1 p.2)))
              (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
            have hvol : volume (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ≠ ⊤ := by
              rw [Measure.volume_eq_prod, Measure.prod_prod]
              exact ENNReal.mul_ne_top (volume_torusCell_lt_top 5).ne (by simp [Real.volume_Ioo])
            exact ((integrableOn_const hvol).add hDu₅_Dint).const_mul Cflux
          exact h5.comp_fst (volume.restrict (torusCell (n - 5)))
        have hae_sum2 : ∀ {ι : Type} (s : Finset ι)
            (f : ι → ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) → ℝ),
            (∀ i ∈ s, AEStronglyMeasurable (f i)
              ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
                (volume.restrict (torusCell (n - 5))))) →
            AEStronglyMeasurable (fun q => ∑ i ∈ s, f i q)
              ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
                (volume.restrict (torusCell (n - 5)))) := by
          intro ι s f hf
          classical
          induction s using Finset.induction_on with
          | empty => simp [aestronglyMeasurable_const]
          | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact (hf a (Finset.mem_insert_self a s)).add
                (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
        have hmeas : AEStronglyMeasurable FR
            ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
              (volume.restrict (torusCell (n - 5)))) := by
          have hEq : FR = fun q => frobInner (fluxOf F₅ (Du₅ q.1.1 q.1.2))
              (spatialGradAt (fun y₁ => φ (join5 hn (y₁, q.2), q.1.2)) q.1.1) := funext hFR_eq
          rw [hEq]
          unfold frobInner
          have hflux_cont : Continuous (fluxOf F₅) :=
            continuous_pi fun c => continuous_pi fun j =>
              (hF₅.2.2.1.continuous_fderiv (by simp)).clm_apply continuous_const
          refine hae_sum2 Finset.univ
            (fun (c : Fin 73) q => ∑ j : Fin 5,
              fluxOf F₅ (Du₅ q.1.1 q.1.2) c j *
                spatialGradAt (fun y₁ => φ (join5 hn (y₁, q.2), q.1.2)) q.1.1 c j)
            fun c _ => hae_sum2 Finset.univ
              (fun (j : Fin 5) q =>
                fluxOf F₅ (Du₅ q.1.1 q.1.2) c j *
                  spatialGradAt (fun y₁ => φ (join5 hn (y₁, q.2), q.1.2)) q.1.1 c j)
              fun j _ => ?_
          have h1 : AEStronglyMeasurable
              (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) =>
                fluxOf F₅ (Du₅ q.1.1 q.1.2) c j)
              ((volume.restrict (torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0)).prod
                (volume.restrict (torusCell (n - 5)))) := by
            have hfc : Continuous (fun A : Mat 73 5 => fluxOf F₅ A c j) :=
              (continuous_apply j).comp ((continuous_apply c).comp hflux_cont)
            exact (hfc.comp_aestronglyMeasurable hDu₅_Dmeas).comp_fst
          have h2 : Continuous (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) =>
              spatialGradAt (fun y₁ => φ (join5 hn (y₁, q.2), q.1.2)) q.1.1 c j) := by
            have hEq2 : (fun q : ((Fin 5 → ℝ) × ℝ) × (Fin (n - 5) → ℝ) =>
                spatialGradAt (fun y₁ => φ (join5 hn (y₁, q.2), q.1.2)) q.1.1 c j) =
                (fun q => (fderiv ℝ φ (join5 hn (q.1.1, q.2), q.1.2)
                  (Pi.single ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩ 1, 0)) c) := by
              funext q
              unfold spatialGradAt partialX
              have h1 : HasFDerivAt (fun z => (join5 hn (z, q.2), q.1.2))
                  ((ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ).comp
                    (ContinuousLinearMap.pi fun k : Fin n =>
                      if hk : k.1 < 5 then
                        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) ⟨k.1, hk⟩
                      else 0)) q.1.1 := by
                have hj1 : HasFDerivAt (fun z => join5 hn (z, q.2))
                    (ContinuousLinearMap.pi fun k : Fin n =>
                      if hk : k.1 < 5 then
                        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) ⟨k.1, hk⟩
                      else 0) q.1.1 := by
                  rw [hasFDerivAt_pi]; intro k; unfold join5
                  split_ifs with hk
                  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ)
                      ⟨k.1, hk⟩).hasFDerivAt
                  · exact hasFDerivAt_const _ _
                exact hj1.prodMk (hasFDerivAt_const q.1.2 q.1.1)
              have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 73 => ℝ) c).hasFDerivAt
                (x := φ (join5 hn (q.1.1, q.2), q.1.2))
              have hφd := (hφ.differentiable (by simp) (join5 hn (q.1.1, q.2), q.1.2)).hasFDerivAt
              change fderiv ℝ (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 73 => ℝ) c) ∘ φ) ∘
                fun z => (join5 hn (z, q.2), q.1.2)) q.1.1 (Pi.single j 1) = _
              rw [((hproj.comp (join5 hn (q.1.1, q.2), q.1.2) hφd).comp q.1.1 h1).fderiv]
              simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
                ContinuousLinearMap.inl_apply]
              refine congrArg (fun v : Fin n → ℝ =>
                (fderiv ℝ φ (join5 hn (q.1.1, q.2), q.1.2) (v, 0)) c) ?_
              funext k
              simp only [ContinuousLinearMap.pi_apply]
              split_ifs with hk
              · by_cases hkj : k = ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩
                · subst hkj; simp [Pi.single_eq_same]
                · have hne : (⟨k.1, hk⟩ : Fin 5) ≠ j := by
                    intro heq; apply hkj; exact Fin.ext (congrArg (Fin.val (n := 5)) heq)
                  simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hne]
              · have hkj : k ≠ ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩ := by
                  intro heq; apply hk; rw [heq]; exact j.2
                simp [Pi.single_eq_of_ne hkj]
            rw [hEq2]
            exact (continuous_apply c).comp
              (((hφ.continuous_fderiv (by simp)).comp
                ((hjoin_sm.continuous.comp
                  ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
                  (continuous_snd.comp continuous_fst))).clm_apply continuous_const)
          exact h1.mul h2.aestronglyMeasurable
        refine hdom.mono' hmeas ?_
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        filter_upwards [ae_restrict_mem
          (((measurableSet_torusCell 5).prod measurableSet_Ioo).prod
            (measurableSet_torusCell (n - 5)))] with q hq
        have hmem_n : (join5 hn (q.1.1, q.2), q.1.2) ∈ torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0 := by
          rw [← heST_pre, Set.mem_preimage, ← heST_symm_apply, MeasurableEquiv.apply_symm_apply]
          exact hq
        rw [Real.norm_eq_abs]
        -- Bound |FR q| via Cauchy-Schwarz on active 5 cols
        have hLip := (flux_monotone_and_lipschitz hF₅ (Du₅ q.1.1 q.1.2) 0).2
        simp only [sub_zero] at hLip
        have hflux_norm : Real.sqrt (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2))) ≤
            C0 + Lam₅ * Real.sqrt (frobNormSq (Du₅ q.1.1 q.1.2)) := by
          have htri : frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2)) ≤
              (Real.sqrt (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0)) + C0) ^ 2 := by
            have hdecomp : fluxOf F₅ (Du₅ q.1.1 q.1.2) =
                (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0) + fluxOf F₅ 0 := by abel
            have hcs : frobInner (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0) (fluxOf F₅ 0) ≤
                Real.sqrt (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0)) * C0 := by
              have hsq : (frobInner (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0) (fluxOf F₅ 0)) ^ 2 ≤
                  frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0) * frobNormSq (fluxOf F₅ 0) := by
                unfold frobNormSq frobInner
                have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ (α := Fin 73 × Fin 5))
                  (f := fun p => (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0) p.1 p.2)
                  (g := fun p => fluxOf F₅ 0 p.1 p.2)
                rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
                simp_rw [← sq]
                exact h
              have hC0sq : C0 ^ 2 = frobNormSq (fluxOf F₅ 0) :=
                Real.sq_sqrt (frobNormSq_nonneg (fluxOf F₅ 0))
              have hC0nn : 0 ≤ C0 := Real.sqrt_nonneg _
              have hprod : (Real.sqrt (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0)) * C0) ^ 2 =
                  frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0) * frobNormSq (fluxOf F₅ 0) := by
                rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg _), hC0sq]
              nlinarith [hsq, hprod,
                mul_nonneg (Real.sqrt_nonneg (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0))) hC0nn]
            have hexp : frobNormSq ((fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0) + fluxOf F₅ 0) =
                frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0) +
                2 * frobInner (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0) (fluxOf F₅ 0) +
                frobNormSq (fluxOf F₅ 0) := by
              unfold frobNormSq frobInner
              simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
              ring
            have hC0sq : C0 ^ 2 = frobNormSq (fluxOf F₅ 0) :=
              Real.sq_sqrt (frobNormSq_nonneg (fluxOf F₅ 0))
            conv_lhs => rw [hdecomp, hexp]
            nlinarith [Real.sq_sqrt (frobNormSq_nonneg (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0)),
              hC0sq]
          have h1 : Real.sqrt (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2))) ≤
              Real.sqrt (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0)) + C0 := by
            have := Real.sqrt_le_sqrt htri
            rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at this
          have h2 : Real.sqrt (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2) - fluxOf F₅ 0)) ≤
              Lam₅ * Real.sqrt (frobNormSq (Du₅ q.1.1 q.1.2)) := by
            have := Real.sqrt_le_sqrt hLip
            rwa [Real.sqrt_mul (sq_nonneg Lam₅), Real.sqrt_sq hLam₅_pos.le] at this
          linarith
        have hFR_cs : |FR q| ≤ Real.sqrt (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2))) *
            Real.sqrt (frobNormSq (spatialGradAt (fun x => φ (x, q.1.2)) (join5 hn (q.1.1, q.2)))) := by
          have hproj_join : proj5 hn (join5 hn (q.1.1, q.2)) = q.1.1 := by
            funext i; simp [proj5, join5, i.2]
          have hprojMat_Du : projMat hn (Du (join5 hn (q.1.1, q.2)) q.1.2) = Du₅ q.1.1 q.1.2 := by
            funext b i; simp [projMat, Du, i.2, hproj_join]
          have hflux_sq : frobNormSq (fluxOf F (Du (join5 hn (q.1.1, q.2)) q.1.2)) =
              frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2)) := by
            unfold frobNormSq frobInner
            refine Finset.sum_congr rfl fun c _ => ?_
            have ht : ∀ j : Fin n,
                fluxOf F (Du (join5 hn (q.1.1, q.2)) q.1.2) c j *
                  fluxOf F (Du (join5 hn (q.1.1, q.2)) q.1.2) c j =
                if hj : j.1 < 5 then
                  fluxOf F₅ (Du₅ q.1.1 q.1.2) c ⟨j.1, hj⟩ *
                    fluxOf F₅ (Du₅ q.1.1 q.1.2) c ⟨j.1, hj⟩
                else 0 := by
              intro j
              rw [extended_flux_eq hn hF₅.2.2.1 _ c j, hprojMat_Du]
              by_cases hj : j.1 < 5
              · simp [hj]
              · simp [hj, Du]
            simp_rw [ht]
            have hfilt : ∑ j : Fin n, (if hj : j.1 < 5 then
                fluxOf F₅ (Du₅ q.1.1 q.1.2) c ⟨j.1, hj⟩ *
                  fluxOf F₅ (Du₅ q.1.1 q.1.2) c ⟨j.1, hj⟩ else 0) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < 5),
                  if hj : j.1 < 5 then
                    fluxOf F₅ (Du₅ q.1.1 q.1.2) c ⟨j.1, hj⟩ *
                      fluxOf F₅ (Du₅ q.1.1 q.1.2) c ⟨j.1, hj⟩
                  else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
            rw [hfilt]
            symm
            refine Finset.sum_bij (fun i _ => (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin n))
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
              (fun i _ => by simp [i.2])
          have hsq : (FR q) ^ 2 ≤
              frobNormSq (fluxOf F (Du (join5 hn (q.1.1, q.2)) q.1.2)) *
              frobNormSq (spatialGradAt (fun x => φ (x, q.1.2)) (join5 hn (q.1.1, q.2))) := by
            unfold FR frobNormSq frobInner
            have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ (α := Fin 73 × Fin n))
              (f := fun p => fluxOf F (Du (join5 hn (q.1.1, q.2)) q.1.2) p.1 p.2)
              (g := fun p => spatialGradAt (fun x => φ (x, q.1.2)) (join5 hn (q.1.1, q.2)) p.1 p.2)
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
            simp_rw [← sq]
            exact h
          rw [hflux_sq] at hsq
          have h1 : |FR q| ^ 2 ≤
              (Real.sqrt (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2))) *
                Real.sqrt (frobNormSq (spatialGradAt (fun x => φ (x, q.1.2))
                  (join5 hn (q.1.1, q.2))))) ^ 2 := by
            rw [sq_abs, mul_pow, Real.sq_sqrt (frobNormSq_nonneg _),
              Real.sq_sqrt (frobNormSq_nonneg _)]
            exact hsq
          nlinarith [abs_nonneg (FR q),
            mul_nonneg (Real.sqrt_nonneg (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2))))
              (Real.sqrt_nonneg (frobNormSq (spatialGradAt (fun x => φ (x, q.1.2))
                (join5 hn (q.1.1, q.2)))))]
        have hDsq : Real.sqrt (frobNormSq (Du₅ q.1.1 q.1.2)) ≤ 1 + frobNormSq (Du₅ q.1.1 q.1.2) := by
          nlinarith [Real.sq_sqrt (frobNormSq_nonneg (Du₅ q.1.1 q.1.2)),
            sq_nonneg (Real.sqrt (frobNormSq (Du₅ q.1.1 q.1.2)) - 1)]
        have hbd := (hCφ _ hmem_n).2
        have hC0_nn : 0 ≤ C0 := Real.sqrt_nonneg _
        have hfl_le : Real.sqrt (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2))) ≤
            (C0 + Lam₅) * (1 + frobNormSq (Du₅ q.1.1 q.1.2)) := by
          nlinarith [frobNormSq_nonneg (Du₅ q.1.1 q.1.2)]
        have hmul : Real.sqrt (frobNormSq (fluxOf F₅ (Du₅ q.1.1 q.1.2))) *
            Real.sqrt (frobNormSq (spatialGradAt (fun x => φ (x, q.1.2)) (join5 hn (q.1.1, q.2)))) ≤
            Cflux * (1 + frobNormSq (Du₅ q.1.1 q.1.2)) := by
          have := mul_le_mul hfl_le hbd (Real.sqrt_nonneg _)
            (mul_nonneg (by linarith) (by linarith [frobNormSq_nonneg (Du₅ q.1.1 q.1.2)]))
          simpa [Cflux, mul_assoc, mul_left_comm, mul_comm] using this
        exact hFR_cs.trans hmul
      -- Apply Fubini (integrate over torusCell 5 × (-1, 0) first, then torusCell (n - 5))
      rw [hchgL, hchgR]
      change ∫ q, FL q ∂(volume.restrict ((torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5))) =
        ∫ q, FR q ∂(volume.restrict ((torusCell 5 ×ˢ Set.Ioo (-1 : ℝ) 0) ×ˢ torusCell (n - 5)))
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.integral_prod_symm _ hFL_int,
        MeasureTheory.integral_prod_symm _ hFR_int]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_torusCell (n - 5)) fun y₂ _ => ?_
      let φ5 : (Fin 5 → ℝ) × ℝ → (Fin 73 → ℝ) := fun p => φ (join5 hn (p.1, y₂), p.2)
      have hφ5_sm : ContDiff ℝ ∞ φ5 :=
        hφ.comp ((hjoin_sm.comp (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd)
      have hφ5_per : ∀ t : ℝ, IsPeriodic2Pi 5 (fun y₁ => φ5 (y₁, t)) := by
        intro t y₁ k
        let kn : Fin n → ℤ := fun i => if hi : i.1 < 5 then k ⟨i.1, hi⟩ else 0
        have heq : join5 hn (fun i => y₁ i + 2 * Real.pi * (k i : ℝ), y₂) =
            fun i => join5 hn (y₁, y₂) i + 2 * Real.pi * (kn i : ℝ) := by
          funext i; unfold join5 kn; split_ifs <;> simp
        exact (congrArg (fun z => φ (z, t)) heq).trans (hφ_per t (join5 hn (y₁, y₂)) kn)
      have hφ5_supp : ∃ a b : ℝ, -1 < a ∧ a ≤ b ∧ b < 0 ∧
          ∀ y₁ t, t ∉ Set.Icc a b → φ5 (y₁, t) = 0 :=
        ⟨a, b, ha1, hab, hb0, fun y₁ t ht => hφ_supp (join5 hn (y₁, y₂)) t ht⟩
      have h5 := hDu₅_pde φ5 hφ5_sm hφ5_per hφ5_supp
      have hR_congr : (fun p : (Fin 5 → ℝ) × ℝ => FR (p, y₂)) =
          (fun p : (Fin 5 → ℝ) × ℝ =>
            frobInner (fluxOf F₅ (Du₅ p.1 p.2)) (spatialGradAt (fun y₁ => φ5 (y₁, p.2)) p.1)) :=
        funext fun p => hFR_eq (p, y₂)
      rw [hR_congr]
      exact h5
  -- Smoothness on the complement of singular set
  have hu_sm_n : ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
      {p : (Fin n → ℝ) × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(distToSingSet hn p.1 = 0 ∧ p.2 = 0)} := by
    have hmap : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => (proj5 hn p.1, p.2)) :=
      (hproj_sm.comp contDiff_fst).prodMk contDiff_snd
    exact hu₅_sm.comp hmap.contDiffOn (fun p hp => hp)
  -- Time blowup rates (with iSup!)
  obtain ⟨c₁, C₁, t₀, hc₁, hC₁, ht₀, ht₀', hTime_bd⟩ := hTime₅
  have hTime_n : ∃ (c₁ C₁ t₀ : ℝ), 0 < c₁ ∧ c₁ ≤ C₁ ∧ -1 ≤ t₀ ∧ t₀ < 0 ∧
      ∀ t ∈ Set.Ioo t₀ 0,
        (∃ x : Fin n → ℝ, c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ vecNorm (u x t)) ∧
        (∀ x : Fin n → ℝ, vecNorm (u x t) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200)) ∧
        c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ (⨆ x : Fin n → ℝ, vecNorm (u x t)) ∧
        (⨆ x : Fin n → ℝ, vecNorm (u x t)) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200) := by
    refine ⟨c₁, C₁, t₀, hc₁, hC₁, ht₀, ht₀', fun t ht => ?_⟩
    obtain ⟨⟨y, hy⟩, hupper⟩ := hTime_bd t ht
    have hex : ∃ x : Fin n → ℝ, c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ vecNorm (u x t) := by
      refine ⟨join5 hn (y, 0), ?_⟩
      have hproj : proj5 hn (join5 hn (y, 0)) = y := by funext i; simp [proj5, join5, i.2]
      simpa [u, hproj] using hy
    have hall : ∀ x : Fin n → ℝ, vecNorm (u x t) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200) :=
      fun x => hupper (proj5 hn x)
    have hbdd : BddAbove (Set.range fun x : Fin n → ℝ => vecNorm (u x t)) :=
      ⟨C₁ * (-t) ^ (-(1 : ℝ) / 200), by rintro _ ⟨x, rfl⟩; exact hall x⟩
    obtain ⟨x₀, hx₀⟩ := hex
    exact ⟨⟨x₀, hx₀⟩, hall, hx₀.trans (le_ciSup hbdd x₀), ciSup_le hall⟩
  -- Spatial blowup rates at t = 0
  obtain ⟨c₂, C₂, r₀, hc₂, hC₂, hr₀, hSpace_bd⟩ := hSpace₅
  have hSpace_n : ∃ (c₂ C₂ r₀ : ℝ), 0 < c₂ ∧ c₂ ≤ C₂ ∧ 0 < r₀ ∧
      ∀ x : Fin n → ℝ, 0 < distToSingSet hn x → distToSingSet hn x < r₀ →
        c₂ * (distToSingSet hn x) ^ (-(1 : ℝ) / 100) ≤ vecNorm (u x 0) ∧
        vecNorm (u x 0) ≤ C₂ * (distToSingSet hn x) ^ (-(1 : ℝ) / 100) := by
    refine ⟨c₂, C₂, r₀, hc₂, hC₂, hr₀, fun x hd0 hdr => ?_⟩
    rw [hdist_eq x] at hd0 hdr ⊢
    exact hSpace_bd (proj5 hn x) hd0 hdr
  exact ⟨min lam₅ 1, max Lam₅ 1, F, u₀, u,
    extended_density_uniformly_convex hn hF₅,
    hu₀₅_sm.comp hproj_sm,
    fun x k => hu₀₅_per (proj5 hn x) (fun i => k ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩),
    hSol_n, hu_sm_n, hTime_n, hSpace_n⟩

end BlowupAssembly

/-- **Theorem 1.2** (`\label{main5}`, §1 — unified for all $n \ge 5$, $m = 73$):
Assembles the complete blowup solution on $\mathbb{T}^5$ from the modular ingredients and extends
to every $n > 5$ by adding passive spatial coordinates with quadratic energy. -/
theorem theorem_1_proved (n : ℕ) (hn : 5 ≤ n) :
    ∃ (lam Lam : ℝ) (F : Mat 73 n → ℝ)
      (u₀ : (Fin n → ℝ) → (Fin 73 → ℝ))
      (u : (Fin n → ℝ) → ℝ → (Fin 73 → ℝ)),
      IsUniformlyConvexDensity 73 n F lam Lam ∧
      ContDiff ℝ ∞ u₀ ∧
      IsPeriodic2Pi n u₀ ∧
      IsEnergySolution 73 n F u₀ u ∧
      (∀ u', IsEnergySolution 73 n F u₀ u' →
        ∀ t ∈ Set.Icc (-1 : ℝ) 0,
          ∫ x in torusCell n, vecNormSq (u' x t - u x t) = 0) ∧
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
        {p : (Fin n → ℝ) × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(distToSingSet hn p.1 = 0 ∧ p.2 = 0)} ∧
      (∃ (c₁ C₁ t₀ : ℝ), 0 < c₁ ∧ c₁ ≤ C₁ ∧ -1 ≤ t₀ ∧ t₀ < 0 ∧
        ∀ t ∈ Set.Ioo t₀ 0,
          (∃ x : Fin n → ℝ, c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ vecNorm (u x t)) ∧
          (∀ x : Fin n → ℝ, vecNorm (u x t) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200)) ∧
          c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ (⨆ x : Fin n → ℝ, vecNorm (u x t)) ∧
          (⨆ x : Fin n → ℝ, vecNorm (u x t)) ≤ C₁ * (-t) ^ (-(1 : ℝ) / 200)) ∧
      (∃ (c₂ C₂ r₀ : ℝ), 0 < c₂ ∧ c₂ ≤ C₂ ∧ 0 < r₀ ∧
        ∀ x : Fin n → ℝ, 0 < distToSingSet hn x → distToSingSet hn x < r₀ →
          c₂ * (distToSingSet hn x) ^ (-(1 : ℝ) / 100) ≤ vecNorm (u x 0) ∧
          vecNorm (u x 0) ≤ C₂ * (distToSingSet hn x) ^ (-(1 : ℝ) / 100)) := by
  obtain ⟨lam₅, Lam₅, F₅, u₀₅, u₅, hF₅, hu₀₅_sm, hu₀₅_per, hSol₅, hu₅_sm, hTime₅, hSpace₅⟩ :=
    BlowupAssembly.theorem_1_dim5_assembly
  obtain ⟨lam, Lam, F, u₀, u, hF, hu₀_sm, hu₀_per, hSol, hu_sm, hTime, hSpace⟩ :=
    BlowupAssembly.extend_to_higher_dim n hn lam₅ Lam₅ F₅ u₀₅ u₅
      hF₅ hu₀₅_sm hu₀₅_per hSol₅ hu₅_sm hTime₅ hSpace₅
  exact ⟨lam, Lam, F, u₀, u, hF, hu₀_sm, hu₀_per, hSol,
    fun u' hu' => energy_solution_unique hF hu' hSol,
    hu_sm, hTime, hSpace⟩

end GradientFlowBlowup5D
