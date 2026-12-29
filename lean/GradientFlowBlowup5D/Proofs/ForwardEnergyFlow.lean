-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import GradientFlowBlowup5D.Proofs.EnergyUniqueness
public import GradientFlowBlowup5D.Proofs.FourierBasis
public import GradientFlowBlowup5D.Proofs.WeakCompactness
public import GradientFlowBlowup5D.Proofs.GalerkinODE
import Mathlib

/-!
# Forward Energy Solutions on $\mathbb{T}^n \times [0, 1]$ (Section 5.2, Part 1)

Proves existence of a forward energy solution `v` on `torusCell n × [0, 1]` starting from
arbitrary `L²(torusCell n; ℝ^m)` initial data `v₀` for any smooth uniformly convex density `F`:
1. 1D Fubini primitives (`primitive_fubini_ibp`, `primitive_fubini_sq`) and 1D Fourier
   uniqueness (`ae_eq_zero_of_ortho_smooth_deriv`).
2. `forward_energy_solution_zero_flux`: Galerkin weak limit, distributional spatial gradient,
   modewise continuous primitive & Hilbert-triple energy identity, `C([0, 1]; L²)` continuity,
   full distributional PDE via Parseval, and Minty's monotonicity trick (`B_* = DF(Du)` a.e.).
3. `forward_energy_solution`: unshifting constant flux `DF(0)`.
-/

@[expose] public section

open scoped ContDiff BigOperators InnerProductSpace
open MeasureTheory Set Filter Topology
open GradientFlowBlowup5D.FourierBasis
open GradientFlowBlowup5D.WeakCompactness
open GradientFlowBlowup5D.GalerkinODE

namespace GradientFlowBlowup5D

namespace ForwardEnergyFlow

/-! ## 1. Elementary 1D Fubini Primitives and Fourier Identification on `(0, 1)` -/

/-- Fubini integration by parts for an `L¹` primitive `F t = c₀ + ∫_0^t g` against smooth `η` on `[0, 1]`. -/
lemma primitive_fubini_ibp {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume)
    (c₀ : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) :
    (c₀ + ∫ s in Set.Ioo (0 : ℝ) 1, g s) * η 1 - c₀ * η 0 -
      ∫ t in Set.Ioo (0 : ℝ) 1, (c₀ + ∫ s in Set.Ioo (0 : ℝ) t, g s) * deriv η t =
    ∫ s in Set.Ioo (0 : ℝ) 1, g s * η s := by
  have hdη_cont : Continuous (deriv η) := hη.continuous_deriv (by decide)
  have hη_cont : Continuous η := hη.continuous
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hdη_cont.continuousOn
  have hμt_fin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  -- Split the integral into the `c₀` part and the triangle part
  have hint_c0 : IntegrableOn (fun t => c₀ * deriv η t) (Set.Ioo (0 : ℝ) 1) volume :=
    ((hdη_cont.const_mul c₀).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  -- Fubini on `Ioo 0 1 × Ioo 0 1` for `K(s, t) = if s < t then g s * deriv η t else 0`
  let μt := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let K : ℝ × ℝ → ℝ := Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p => g p.1 * deriv η p.2)
  have hK_int : Integrable K (μt.prod μt) := by
    have hprod_int : Integrable (fun p : ℝ × ℝ => |g p.1| * M) (μt.prod μt) := by
      have h1 : Integrable (fun x : ℝ => |g x| * M) μt := hg.abs.mul_const M
      have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) μt := integrable_const (1 : ℝ)
      exact (h1.mul_prod h2).congr (Eventually.of_forall fun p => by simp)
    have hK_meas : AEStronglyMeasurable K (μt.prod μt) := by
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * deriv η p.2) (μt.prod μt) :=
        (hg.aestronglyMeasurable.comp_fst).mul
          ((hdη_cont.comp continuous_snd).aestronglyMeasurable)
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      exact hm1.indicator hset
    refine hprod_int.mono' hK_meas ?_
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μt), p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : μt.prod μt = volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
        dsimp [μt]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [h1]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hae_prod] with p hp
    dsimp only [K]
    by_cases hlt : p.1 < p.2
    · rw [Set.indicator_of_mem hlt, Real.norm_eq_abs, abs_mul]
      have hbd : |deriv η p.2| ≤ M := by
        simpa [Real.norm_eq_abs] using hM p.2 (Set.Ioo_subset_Icc_self hp.2)
      exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
    · rw [Set.indicator_of_notMem hlt, norm_zero]
      have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Set.left_mem_Icc.mpr zero_le_one))
      exact mul_nonneg (abs_nonneg _) hMnn
  -- Evaluate `∫ K` both ways
  have hway1 : ∫ p, K p ∂(μt.prod μt) =
      ∫ t in Set.Ioo (0 : ℝ) 1, (∫ s in Set.Ioo (0 : ℝ) t, g s) * deriv η t := by
    rw [integral_prod_symm _ hK_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hslice : (fun s : ℝ => K (s, t)) =
        Set.indicator (Set.Iio t) (fun s => g s * deriv η t) := by
      funext s; simp [K, Set.indicator, Set.mem_Iio]
    rw [hslice, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht.2⟩⟩
    rw [hinter, integral_mul_const]
  have hway2 : ∫ p, K p ∂(μt.prod μt) =
      (∫ s in Set.Ioo (0 : ℝ) 1, g s) * η 1 - ∫ s in Set.Ioo (0 : ℝ) 1, g s * η s := by
    rw [integral_prod _ hK_int]
    have hslice : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (∫ t, K (s, t) ∂μt) = g s * (η 1 - η s) := by
      intro s hs
      have hfn : (fun t : ℝ => K (s, t)) =
          Set.indicator (Set.Ioi s) (fun t => g s * deriv η t) := by
        funext t; simp [K, Set.indicator, Set.mem_Ioi]
      rw [hfn, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hinter : Set.Ioi s ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo s 1 := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hs.1.trans h1, h2⟩⟩
      rw [hinter, integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hs.2.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => (hη.differentiable (by decide) t).hasDerivAt)
          (hdη_cont.intervalIntegrable _ _)]
    rw [setIntegral_congr_fun measurableSet_Ioo hslice]
    have hgη : IntegrableOn (fun s => g s * η s) (Set.Ioo (0 : ℝ) 1) volume := by
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
        hη_cont.continuousOn
      refine (hg.abs.const_mul M₀).mono' (hg.aestronglyMeasurable.mul hη_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hM₀ s (Set.Ioo_subset_Icc_self hs)) (abs_nonneg _)
    have hsplit : (fun s => g s * (η 1 - η s)) = fun s => g s * η 1 - g s * η s := by
      funext s; ring
    rw [hsplit, integral_sub (hg.mul_const (η 1)) hgη, integral_mul_const]
  have hint_tri : IntegrableOn (fun t => (∫ s in Set.Ioo (0 : ℝ) t, g s) * deriv η t)
      (Set.Ioo (0 : ℝ) 1) volume := by
    have h1 := hK_int.integral_prod_right
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hslice : (fun s : ℝ => K (s, t)) =
        Set.indicator (Set.Iio t) (fun s => g s * deriv η t) := by
      funext s; simp [K, Set.indicator, Set.mem_Iio]
    rw [hslice, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht.2⟩⟩
    rw [hinter, integral_mul_const]
  have hc0_int : ∫ t in Set.Ioo (0 : ℝ) 1, c₀ * deriv η t = c₀ * (η 1 - η 0) := by
    rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hη.differentiable (by decide) t).hasDerivAt)
        (hdη_cont.intervalIntegrable _ _)]
  have hadd : (fun t => (c₀ + ∫ s in Set.Ioo (0 : ℝ) t, g s) * deriv η t) =
      fun t => c₀ * deriv η t + (∫ s in Set.Ioo (0 : ℝ) t, g s) * deriv η t := by
    funext t; ring
  rw [hadd, integral_add hint_c0 hint_tri, hc0_int, ← hway1, hway2]
  ring

/-- Symmetric Fubini identity for the square of an `L¹` primitive `F t = c₀ + ∫_0^t g`. -/
lemma primitive_fubini_sq {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume)
    (c₀ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * (c₀ + ∫ s in Set.Ioo (0 : ℝ) t, g s) ^ 2 - (1 / 2 : ℝ) * c₀ ^ 2 =
      ∫ s in Set.Ioo (0 : ℝ) t, (c₀ + ∫ r in Set.Ioo (0 : ℝ) s, g r) * g s := by
  have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right ht.2
  have hgt : IntegrableOn g (Set.Ioo (0 : ℝ) t) volume := hg.mono_set hsub
  let μ := volume.restrict (Set.Ioo (0 : ℝ) t)
  let K : ℝ × ℝ → ℝ := Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p => g p.1 * g p.2)
  let K' : ℝ × ℝ → ℝ := Set.indicator {p : ℝ × ℝ | p.2 < p.1} (fun p => g p.1 * g p.2)
  have hprod_int : Integrable (fun p : ℝ × ℝ => g p.1 * g p.2) (μ.prod μ) :=
    hgt.mul_prod hgt
  have hK_int : Integrable K (μ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    refine hprod_int.norm.mono' (hprod_int.aestronglyMeasurable.indicator hset) ?_
    filter_upwards with p
    dsimp only [K]
    by_cases hlt : p.1 < p.2
    · rw [Set.indicator_of_mem hlt]
    · rw [Set.indicator_of_notMem hlt, norm_zero]; exact norm_nonneg _
  have hK'_int : Integrable K' (μ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    refine hprod_int.norm.mono' (hprod_int.aestronglyMeasurable.indicator hset) ?_
    filter_upwards with p
    dsimp only [K']
    by_cases hlt : p.2 < p.1
    · rw [Set.indicator_of_mem hlt]
    · rw [Set.indicator_of_notMem hlt, norm_zero]; exact norm_nonneg _
  have hswap : ∫ p, K' p ∂(μ.prod μ) = ∫ p, K p ∂(μ.prod μ) := by
    have hmp := Measure.measurePreserving_swap (μ := μ) (ν := μ)
    rw [← hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding K]
    refine integral_congr_ae (Eventually.of_forall fun ⟨a, b⟩ => ?_)
    dsimp only [K, K', MeasurableEquiv.prodComm, MeasurableEquiv.coe_mk, Equiv.prodComm_apply, Prod.swap]
    by_cases hlt : b < a
    · rw [Set.indicator_of_mem hlt, Set.indicator_of_mem hlt]; ring
    · rw [Set.indicator_of_notMem hlt, Set.indicator_of_notMem hlt]
  have hdiag_null : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    have h1 : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} =
        ∫⁻ x, μ {y : ℝ | x = y} ∂μ :=
      Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)
    rw [h1]
    have hzero : ∀ x : ℝ, μ {y : ℝ | x = y} = 0 := fun x => by
      have hset : {y : ℝ | x = y} = {x} := by ext y; simp [eq_comm]
      rw [hset]
      have hle : μ {x} ≤ volume ({x} : Set ℝ) := Measure.restrict_apply_le _ _
      rw [Real.volume_singleton] at hle
      exact le_antisymm hle bot_le
    simp_rw [hzero, lintegral_zero]
  have hsum_ae : (fun p => K p + K' p) =ᵐ[μ.prod μ] (fun p => g p.1 * g p.2) := by
    have hne : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
      rw [ae_iff]; simpa using hdiag_null
    filter_upwards [hne] with p hp
    dsimp only [K, K']
    rcases lt_or_gt_of_ne hp with hlt | hgt'
    · rw [Set.indicator_of_mem hlt, Set.indicator_of_notMem (not_lt.mpr hlt.le), add_zero]
    · rw [Set.indicator_of_notMem (not_lt.mpr hgt'.le), Set.indicator_of_mem hgt', zero_add]
  have h2K : 2 * ∫ p, K p ∂(μ.prod μ) = (∫ s in Set.Ioo (0 : ℝ) t, g s) ^ 2 := by
    have hadd : ∫ p, (K p + K' p) ∂(μ.prod μ) = (∫ s in Set.Ioo (0 : ℝ) t, g s) ^ 2 := by
      rw [integral_congr_ae hsum_ae, integral_prod_mul, sq]
    rw [integral_add hK_int hK'_int, hswap] at hadd
    linarith
  have hK_eval : ∫ p, K p ∂(μ.prod μ) =
      ∫ s in Set.Ioo (0 : ℝ) t, (∫ r in Set.Ioo (0 : ℝ) s, g r) * g s := by
    rw [integral_prod_symm _ hK_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hslice : (fun r : ℝ => K (r, s)) =
        Set.indicator (Set.Iio s) (fun r => g r * g s) := by
      funext r; simp [K, Set.indicator, Set.mem_Iio]
    rw [hslice, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio s ∩ Set.Ioo (0 : ℝ) t = Set.Ioo (0 : ℝ) s := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [hinter, integral_mul_const]
  have hint_tri : IntegrableOn (fun s => (∫ r in Set.Ioo (0 : ℝ) s, g r) * g s)
      (Set.Ioo (0 : ℝ) t) volume := by
    refine hK_int.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hslice : (fun r : ℝ => K (r, s)) =
        Set.indicator (Set.Iio s) (fun r => g r * g s) := by
      funext r; simp [K, Set.indicator, Set.mem_Iio]
    rw [hslice, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio s ∩ Set.Ioo (0 : ℝ) t = Set.Ioo (0 : ℝ) s := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [hinter, integral_mul_const]
  have hexp : (fun s => (c₀ + ∫ r in Set.Ioo (0 : ℝ) s, g r) * g s) =
      fun s => c₀ * g s + (∫ r in Set.Ioo (0 : ℝ) s, g r) * g s := by
    funext s; ring
  rw [hexp, integral_add (hgt.const_mul c₀) hint_tri, integral_const_mul, ← hK_eval]
  linarith

/-- If `h ∈ L²(0, 1)` has zero mean and is orthogonal to `deriv η` for all smooth `η`
vanishing at `0` and `1`, then `h = 0` a.e. on `(0, 1)`. -/
lemma ae_eq_zero_of_ortho_smooth_deriv {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hmean : ∫ t in Set.Ioo (0 : ℝ) 1, h t = 0)
    (hortho : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η 0 = 0 → η 1 = 0 →
      ∫ t in Set.Ioo (0 : ℝ) 1, h t * deriv η t = 0) :
    h =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
  -- Show `∫_0^1 h(t) cos(2πkt) = 0` and `∫_0^1 h(t) sin(2πkt) = 0` for all `k : ℤ`
  have hcos : ∀ k : ℤ, ∫ t in Set.Ioo (0 : ℝ) 1, h t * Real.cos (2 * Real.pi * (k : ℝ) * t) = 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simpa using hmean
    · have hc_ne : (2 * Real.pi * (k : ℝ)) ≠ 0 :=
        mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk)
      let η : ℝ → ℝ := fun t => Real.sin (2 * Real.pi * (k : ℝ) * t) / (2 * Real.pi * (k : ℝ))
      have hη_sm : ContDiff ℝ ∞ η :=
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
      have hη0 : η 0 = 0 := by simp [η]
      have hη1 : η 1 = 0 := by
        dsimp [η]
        have harg : 2 * Real.pi * (k : ℝ) * 1 = 0 + (k : ℝ) * (2 * Real.pi) := by ring
        rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_zero, zero_div]
      have hdη : ∀ t, deriv η t = Real.cos (2 * Real.pi * (k : ℝ) * t) := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * (k : ℝ) * s) (2 * Real.pi * (k : ℝ)) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (k : ℝ))
        have h2 : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * (k : ℝ) * s))
            (Real.cos (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ))) t := h1.sin
        have h3 : HasDerivAt η (Real.cos (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ)) /
            (2 * Real.pi * (k : ℝ))) t := h2.div_const (2 * Real.pi * (k : ℝ))
        rw [h3.deriv]
        exact mul_div_cancel_right₀ _ hc_ne
      simpa only [hdη] using hortho η hη_sm hη0 hη1
  have hsin : ∀ k : ℤ, ∫ t in Set.Ioo (0 : ℝ) 1, h t * Real.sin (2 * Real.pi * (k : ℝ) * t) = 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · have hc_ne : (2 * Real.pi * (k : ℝ)) ≠ 0 :=
        mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk)
      let η : ℝ → ℝ := fun t => (1 - Real.cos (2 * Real.pi * (k : ℝ) * t)) / (2 * Real.pi * (k : ℝ))
      have hη_sm : ContDiff ℝ ∞ η :=
        (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _
      have hη0 : η 0 = 0 := by simp [η]
      have hη1 : η 1 = 0 := by
        dsimp [η]
        have harg : 2 * Real.pi * (k : ℝ) * 1 = 0 + (k : ℝ) * (2 * Real.pi) := by ring
        rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_zero, sub_self, zero_div]
      have hdη : ∀ t, deriv η t = Real.sin (2 * Real.pi * (k : ℝ) * t) := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * (k : ℝ) * s) (2 * Real.pi * (k : ℝ)) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (k : ℝ))
        have h2 : HasDerivAt (fun s : ℝ => 1 - Real.cos (2 * Real.pi * (k : ℝ) * s))
            (-(-Real.sin (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ)))) t :=
          (h1.cos).const_sub 1
        have h3 : HasDerivAt η
            (-(-Real.sin (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ))) /
              (2 * Real.pi * (k : ℝ))) t := h2.div_const (2 * Real.pi * (k : ℝ))
        rw [h3.deriv]
        have hnum : -(-Real.sin (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ))) =
            Real.sin (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ)) := by ring
        rw [hnum]
        exact mul_div_cancel_right₀ _ hc_ne
      simpa only [hdη] using hortho η hη_sm hη0 hη1
  -- Push forward `h` to `torusCell 1` via `cylToCellMap 0` and apply `psi_parseval 1`!
  let e := cylToCellMap 0
  have hmap := cylToCellMap_measure 0
  let μ0 := volume.restrict (torusCell 0 ×ˢ Set.Ioo (0 : ℝ) 1)
  let ν1 := volume.restrict (torusCell 1)
  have hc_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Use `e0 : ℝ ≃ᵐ (Fin 0 → ℝ) × ℝ` sending `t ↦ (0, t)`
  let e0 : ℝ ≃ᵐ ((Fin 0 → ℝ) × ℝ) :=
    { toFun := fun t => (0, t)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, t⟩ => Prod.ext (Subsingleton.elim _ _) rfl
      measurable_toFun := measurable_const.prodMk measurable_id
      measurable_invFun := measurable_snd }
  have he0_mp : MeasurePreserving e0 (volume.restrict (Set.Ioo (0 : ℝ) 1)) μ0 := by
    have hvol0 : (volume.restrict (torusCell 0) : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
      have hcell0 : torusCell 0 = Set.univ := by ext x; simp [torusCell]
      rw [hcell0, Measure.restrict_univ]
      ext s hs
      by_cases h0 : (0 : Fin 0 → ℝ) ∈ s
      · have hsu : s = Set.univ := Set.eq_univ_of_forall fun x => by rwa [Subsingleton.elim x 0]
        rw [hsu, volume_pi, Measure.pi_univ]; simp
      · have hse : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
          h0 (Subsingleton.elim x 0 ▸ hx)
        rw [hse]; simp
    refine ⟨e0.measurable, ?_⟩
    dsimp [μ0]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, hvol0]
    ext s hs
    rw [Measure.map_apply e0.measurable hs, Measure.prod_apply hs, lintegral_dirac]
    rfl
  let e1 : ℝ ≃ᵐ (Fin 1 → ℝ) := e0.trans e
  have he1_apply : ∀ t : ℝ, e1 t 0 = 2 * Real.pi * t - Real.pi := fun t => by
    change 2 * Real.pi * t + (-Real.pi) = 2 * Real.pi * t - Real.pi
    ring
  have he1_map : Measure.map e1 (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) • ν1 := by
    change Measure.map (e ∘ e0) _ = _
    rw [← Measure.map_map e.measurable e0.measurable, he0_mp.map_eq, hmap]
  have he1_map_symm : Measure.map e1.symm ν1 =
      ENNReal.ofReal (2 * Real.pi) • volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    have hinv : Measure.map e1.symm (Measure.map e1 (volume.restrict (Set.Ioo (0 : ℝ) 1))) =
        volume.restrict (Set.Ioo (0 : ℝ) 1) := by
      rw [Measure.map_map e1.symm.measurable e1.measurable]; simp
    rw [he1_map, Measure.map_smul (hf := e1.symm.measurable.aemeasurable)] at hinv
    calc Measure.map e1.symm ν1
        = ENNReal.ofReal (2 * Real.pi) • (ENNReal.ofReal (2 * Real.pi)⁻¹ • Measure.map e1.symm ν1) := by
            rw [smul_smul, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
              ENNReal.ofReal_one, one_smul]
      _ = ENNReal.ofReal (2 * Real.pi) • volume.restrict (Set.Ioo (0 : ℝ) 1) := by rw [hinv]
  let g : (Fin 1 → ℝ) → ℝ := fun y => h (e1.symm y)
  have hg_mem : MemLp g 2 ν1 := by
    have hmeas : AEStronglyMeasurable g ν1 := by
      have h1 : AEStronglyMeasurable h (Measure.map e1.symm ν1) := by
        rw [he1_map_symm]
        exact hh.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
      exact h1.comp_measurable e1.symm.measurable
    have hsq_base : Integrable (fun t => ‖h t‖ ^ 2) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hh.integrable_mul hh).congr (Eventually.of_forall fun t => by
        change h t * h t = ‖h t‖ ^ 2; rw [Real.norm_eq_abs, sq_abs, sq])
    have hsq_map : Integrable (fun t => ‖h t‖ ^ 2) (Measure.map e1.symm ν1) := by
      rw [he1_map_symm]; exact hsq_base.smul_measure ENNReal.ofReal_ne_top
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr
      ((integrable_map_measure hsq_map.aestronglyMeasurable e1.symm.measurable.aemeasurable).mp hsq_map)
  have hint_tr : ∀ f : (Fin 1 → ℝ) → ℝ, Integrable f ν1 →
      ∫ t in Set.Ioo (0 : ℝ) 1, f (e1 t) = (2 * Real.pi)⁻¹ * ∫ y, f y ∂ν1 := by
    intro f hf
    have hf_map : Integrable f (Measure.map e1 (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      rw [he1_map]; exact hf.smul_measure ENNReal.ofReal_ne_top
    have heq := integral_map e1.measurable.aemeasurable hf_map.aestronglyMeasurable
    rw [he1_map, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at heq
    simpa [smul_eq_mul] using heq.symm
  have hg_zero : ∀ β : BasisIdx 1, ∫ y in torusCell 1, g y * psi 1 β y = 0 := by
    intro β
    have htr := hint_tr (fun y => g y * psi 1 β y) (hg_mem.integrable_mul (psi_memLp 1 β))
    suffices hlhs : ∫ t in Set.Ioo (0 : ℝ) 1, g (e1 t) * psi 1 β (e1 t) = 0 by
      rw [hlhs] at htr
      exact (mul_eq_zero.mp htr.symm).resolve_left (inv_ne_zero hc_pos.ne')
    have hg_e1 : ∀ t, g (e1 t) = h t := fun t => by simp [g]
    simp_rw [hg_e1]
    cases β with
    | zero =>
      dsimp only [psi]
      rw [integral_mul_const, hmean, zero_mul]
    | cos k _ =>
      dsimp only [psi]
      have harg : ∀ t : ℝ, ∑ i : Fin 1, (k i : ℝ) * e1 t i =
          2 * Real.pi * (k 0 : ℝ) * t - (k 0 : ℝ) * Real.pi := fun t => by
        rw [Fin.sum_univ_one, he1_apply]; ring
      simp_rw [harg, Real.cos_sub]
      have hsplit : (fun t => h t * (Real.sqrt 2 * normConst 1 *
          (Real.cos (2 * Real.pi * (k 0 : ℝ) * t) * Real.cos ((k 0 : ℝ) * Real.pi) +
           Real.sin (2 * Real.pi * (k 0 : ℝ) * t) * Real.sin ((k 0 : ℝ) * Real.pi)))) =
          fun t => (Real.sqrt 2 * normConst 1 * Real.cos ((k 0 : ℝ) * Real.pi)) *
              (h t * Real.cos (2 * Real.pi * (k 0 : ℝ) * t)) +
            (Real.sqrt 2 * normConst 1 * Real.sin ((k 0 : ℝ) * Real.pi)) *
              (h t * Real.sin (2 * Real.pi * (k 0 : ℝ) * t)) := by
        funext t; ring
      have hμt_fin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have hcos_mem : MemLp (fun t => Real.cos (2 * Real.pi * (k 0 : ℝ) * t)) 2
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
          (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      have hsin_mem : MemLp (fun t => Real.sin (2 * Real.pi * (k 0 : ℝ) * t)) 2
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
          (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
      have hi1 : IntegrableOn (fun t => h t * Real.cos (2 * Real.pi * (k 0 : ℝ) * t))
          (Set.Ioo (0 : ℝ) 1) volume := hh.integrable_mul hcos_mem
      have hi2 : IntegrableOn (fun t => h t * Real.sin (2 * Real.pi * (k 0 : ℝ) * t))
          (Set.Ioo (0 : ℝ) 1) volume := hh.integrable_mul hsin_mem
      rw [hsplit, integral_add (hi1.const_mul _) (hi2.const_mul _),
        integral_const_mul, integral_const_mul, hcos (k 0), hsin (k 0), mul_zero, mul_zero, add_zero]
    | sin k _ =>
      dsimp only [psi]
      have harg : ∀ t : ℝ, ∑ i : Fin 1, (k i : ℝ) * e1 t i =
          2 * Real.pi * (k 0 : ℝ) * t - (k 0 : ℝ) * Real.pi := fun t => by
        rw [Fin.sum_univ_one, he1_apply]; ring
      simp_rw [harg, Real.sin_sub]
      have hsplit : (fun t => h t * (Real.sqrt 2 * normConst 1 *
          (Real.sin (2 * Real.pi * (k 0 : ℝ) * t) * Real.cos ((k 0 : ℝ) * Real.pi) -
           Real.cos (2 * Real.pi * (k 0 : ℝ) * t) * Real.sin ((k 0 : ℝ) * Real.pi)))) =
          fun t => (Real.sqrt 2 * normConst 1 * Real.cos ((k 0 : ℝ) * Real.pi)) *
              (h t * Real.sin (2 * Real.pi * (k 0 : ℝ) * t)) -
            (Real.sqrt 2 * normConst 1 * Real.sin ((k 0 : ℝ) * Real.pi)) *
              (h t * Real.cos (2 * Real.pi * (k 0 : ℝ) * t)) := by
        funext t; ring
      have hμt_fin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have hsin_mem : MemLp (fun t => Real.sin (2 * Real.pi * (k 0 : ℝ) * t)) 2
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
          (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
      have hcos_mem : MemLp (fun t => Real.cos (2 * Real.pi * (k 0 : ℝ) * t)) 2
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
          (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      have hi1 : IntegrableOn (fun t => h t * Real.sin (2 * Real.pi * (k 0 : ℝ) * t))
          (Set.Ioo (0 : ℝ) 1) volume := hh.integrable_mul hsin_mem
      have hi2 : IntegrableOn (fun t => h t * Real.cos (2 * Real.pi * (k 0 : ℝ) * t))
          (Set.Ioo (0 : ℝ) 1) volume := hh.integrable_mul hcos_mem
      rw [hsplit, integral_sub (hi1.const_mul _) (hi2.const_mul _),
        integral_const_mul, integral_const_mul, hsin (k 0), hcos (k 0), mul_zero, mul_zero, sub_self]
  have hpars := psi_parseval 1 hg_mem hg_mem
  simp_rw [hg_zero, mul_zero] at hpars
  have hgsq : ∫ y in torusCell 1, g y * g y = 0 := hpars.unique hasSum_zero
  have hhsq : ∫ t in Set.Ioo (0 : ℝ) 1, h t * h t = 0 := by
    have htr := hint_tr (fun y => g y * g y) (hg_mem.integrable_mul hg_mem)
    rw [hgsq, mul_zero] at htr
    simpa [g] using htr
  have hae_sq : (fun t => h t * h t) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun t => mul_self_nonneg (h t))
      (hh.integrable_mul hh)).mp hhsq
  filter_upwards [hae_sq] with t ht
  exact mul_self_eq_zero.mp ht

/-- `C¹` version of `primitive_fubini_ibp`: works for any continuously differentiable `η`
with derivative `η'`. -/
lemma primitive_fubini_ibp_C1 {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume)
    (c₀ : ℝ) {η η' : ℝ → ℝ} (hderiv : ∀ t, HasDerivAt η (η' t) t) (hη'_cont : Continuous η') :
    (c₀ + ∫ s in Set.Ioo (0 : ℝ) 1, g s) * η 1 - c₀ * η 0 -
      ∫ t in Set.Ioo (0 : ℝ) 1, (c₀ + ∫ s in Set.Ioo (0 : ℝ) t, g s) * η' t =
    ∫ s in Set.Ioo (0 : ℝ) 1, g s * η s := by
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hη'_cont.continuousOn
  have hμt_fin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hint_c0 : IntegrableOn (fun t => c₀ * η' t) (Set.Ioo (0 : ℝ) 1) volume :=
    ((hη'_cont.const_mul c₀).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  let μt := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let K : ℝ × ℝ → ℝ := Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p => g p.1 * η' p.2)
  have hK_int : Integrable K (μt.prod μt) := by
    have hprod_int : Integrable (fun p : ℝ × ℝ => |g p.1| * M) (μt.prod μt) := by
      have h1 : Integrable (fun x : ℝ => |g x| * M) μt := hg.abs.mul_const M
      have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) μt := integrable_const (1 : ℝ)
      exact (h1.mul_prod h2).congr (Eventually.of_forall fun p => by simp)
    have hK_meas : AEStronglyMeasurable K (μt.prod μt) := by
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * η' p.2) (μt.prod μt) :=
        (hg.aestronglyMeasurable.comp_fst).mul
          ((hη'_cont.comp continuous_snd).aestronglyMeasurable)
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      exact hm1.indicator hset
    refine hprod_int.mono' hK_meas ?_
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μt), p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : μt.prod μt = volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
        dsimp [μt]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [h1]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hae_prod] with p hp
    dsimp only [K]
    by_cases hlt : p.1 < p.2
    · rw [Set.indicator_of_mem hlt, Real.norm_eq_abs, abs_mul]
      have hbd : |η' p.2| ≤ M := by
        simpa [Real.norm_eq_abs] using hM p.2 (Set.Ioo_subset_Icc_self hp.2)
      exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
    · rw [Set.indicator_of_notMem hlt, norm_zero]
      have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Set.left_mem_Icc.mpr zero_le_one))
      exact mul_nonneg (abs_nonneg _) hMnn
  have hway1 : ∫ p, K p ∂(μt.prod μt) =
      ∫ t in Set.Ioo (0 : ℝ) 1, (∫ s in Set.Ioo (0 : ℝ) t, g s) * η' t := by
    rw [integral_prod_symm _ hK_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hslice : (fun s : ℝ => K (s, t)) =
        Set.indicator (Set.Iio t) (fun s => g s * η' t) := by
      funext s; simp [K, Set.indicator, Set.mem_Iio]
    rw [hslice, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht.2⟩⟩
    rw [hinter, integral_mul_const]
  have hway2 : ∫ p, K p ∂(μt.prod μt) =
      (∫ s in Set.Ioo (0 : ℝ) 1, g s) * η 1 - ∫ s in Set.Ioo (0 : ℝ) 1, g s * η s := by
    rw [integral_prod _ hK_int]
    have hslice : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (∫ t, K (s, t) ∂μt) = g s * (η 1 - η s) := by
      intro s hs
      have hfn : (fun t : ℝ => K (s, t)) =
          Set.indicator (Set.Ioi s) (fun t => g s * η' t) := by
        funext t; simp [K, Set.indicator, Set.mem_Ioi]
      rw [hfn, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hinter : Set.Ioi s ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo s 1 := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hs.1.trans h1, h2⟩⟩
      rw [hinter, integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hs.2.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hderiv t) (hη'_cont.intervalIntegrable _ _)]
    rw [setIntegral_congr_fun measurableSet_Ioo hslice]
    have hgη : IntegrableOn (fun s => g s * η s) (Set.Ioo (0 : ℝ) 1) volume := by
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
        hη_cont.continuousOn
      refine (hg.abs.const_mul M₀).mono' (hg.aestronglyMeasurable.mul hη_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hM₀ s (Set.Ioo_subset_Icc_self hs)) (abs_nonneg _)
    have hsplit : (fun s => g s * (η 1 - η s)) = fun s => g s * η 1 - g s * η s := by
      funext s; ring
    rw [hsplit, integral_sub (hg.mul_const (η 1)) hgη, integral_mul_const]
  have hint_tri : IntegrableOn (fun t => (∫ s in Set.Ioo (0 : ℝ) t, g s) * η' t)
      (Set.Ioo (0 : ℝ) 1) volume := by
    have h1 := hK_int.integral_prod_right
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hslice : (fun s : ℝ => K (s, t)) =
        Set.indicator (Set.Iio t) (fun s => g s * η' t) := by
      funext s; simp [K, Set.indicator, Set.mem_Iio]
    rw [hslice, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht.2⟩⟩
    rw [hinter, integral_mul_const]
  have hc0_int : ∫ t in Set.Ioo (0 : ℝ) 1, c₀ * η' t = c₀ * (η 1 - η 0) := by
    rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (hη'_cont.intervalIntegrable _ _)]
  have hadd : (fun t => (c₀ + ∫ s in Set.Ioo (0 : ℝ) t, g s) * η' t) =
      fun t => c₀ * η' t + (∫ s in Set.Ioo (0 : ℝ) t, g s) * η' t := by
    funext t; ring
  rw [hadd, integral_add hint_c0 hint_tri, hc0_int, ← hway1, hway2]
  ring

/-! ## 2. Cylinder `L²` Projection & Tensor Helpers -/

/-- If `f ∈ L²(torusCell n × Ioo 0 1)` and `g` is bounded measurable on `torusCell n`,
then `t ↦ ∫ x in torusCell n, f (x, t) * g x` is in `L²(Ioo 0 1)`. -/
private lemma memLp_proj_time {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
    {g : (Fin n → ℝ) → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (torusCell n)))
    {C : ℝ} (_hC : 0 ≤ C) (hg_bd : ∀ x, |g x| ≤ C) :
    MemLp (fun t => ∫ x in torusCell n, f (x, t) * g x) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  let μx := volume.restrict (torusCell n)
  let μt := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hprod_eq : volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) = μx.prod μt := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have : IsFiniteMeasure μx :=
    ⟨by dsimp [μx]; rw [Measure.restrict_apply_univ]; exact torusCell_volume_lt_top n⟩
  have : IsFiniteMeasure μt :=
    ⟨by dsimp [μt]; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  rw [hprod_eq] at hf
  have hg_mem : MemLp g 2 μx :=
    MemLp.of_bound hg_meas C (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hg_bd x)
  have hg_prod : MemLp (fun p : (Fin n → ℝ) × ℝ => g p.1) 2 (μx.prod μt) :=
    MemLp.of_bound hg_meas.comp_fst C (Eventually.of_forall fun p => by
      simpa [Real.norm_eq_abs] using hg_bd p.1)
  have hfg : Integrable (fun p : (Fin n → ℝ) × ℝ => f p * g p.1) (μx.prod μt) :=
    hf.integrable_mul hg_prod
  have hmeas : AEStronglyMeasurable (fun t => ∫ x, f (x, t) * g x ∂μx) μt :=
    hfg.integral_prod_right.aestronglyMeasurable
  have hff : Integrable (fun p => f p * f p) (μx.prod μt) := hf.integrable_mul hf
  have hslice : ∀ᵐ t ∂μt, MemLp (fun x => f (x, t)) 2 μx := by
    have h1 : ∀ᵐ t ∂μt, Integrable (fun x => f (x, t) * f (x, t)) μx := hff.prod_left_ae
    have h2 : ∀ᵐ t ∂μt, AEStronglyMeasurable (fun x => f (x, t)) μx := by
      have hswap : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) => f (p.2, p.1)) (μt.prod μx) :=
        hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving
      exact hswap.prodMk_left
    filter_upwards [h1, h2] with t ht1 ht2
    exact (memLp_two_iff_integrable_sq_norm ht2).mpr
      (by simpa [Real.norm_eq_abs, sq] using ht1)
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hdom : Integrable (fun t => ‖hg_mem.toLp g‖ ^ 2 * ∫ x, f (x, t) * f (x, t) ∂μx) μt :=
    hff.integral_prod_right.const_mul (‖hg_mem.toLp g‖ ^ 2)
  refine hdom.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [hslice] with t hft
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  have hinner : ⟪hft.toLp (fun x => f (x, t)), hg_mem.toLp g⟫_ℝ = ∫ x, f (x, t) * g x ∂μx := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hft.coeFn_toLp, hg_mem.coeFn_toLp] with x hx1 hx2
    change (hg_mem.toLp g : (Fin n → ℝ) → ℝ) x * (hft.toLp (fun x => f (x, t)) : (Fin n → ℝ) → ℝ) x = _
    rw [hx1, hx2, mul_comm]
  have hnorm_f : ‖hft.toLp (fun x => f (x, t))‖ ^ 2 = ∫ x, f (x, t) * f (x, t) ∂μx := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hft.coeFn_toLp] with x hx
    simp [hx, sq]
  have hcs := abs_real_inner_le_norm (hft.toLp (fun x => f (x, t))) (hg_mem.toLp g)
  rw [hinner] at hcs
  have hsq : |∫ x, f (x, t) * g x ∂μx| ^ 2 ≤ (‖hft.toLp (fun x => f (x, t))‖ * ‖hg_mem.toLp g‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, hnorm_f, mul_comm] at hsq
  exact hsq

/-- Product of a bounded measurable spatial function and an `L²(Ioo 0 1)` time function
is in `L²(torusCell n × Ioo 0 1)`. -/
private lemma memLp_prod_of_bound_memLp {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (torusCell n)))
    {C : ℝ} (hC : 0 ≤ C) (hg_bd : ∀ x, |g x| ≤ C)
    {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    MemLp (fun p : (Fin n → ℝ) × ℝ => g p.1 * h p.2) 2
      (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  let μx := volume.restrict (torusCell n)
  let μt := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hprod_eq : volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) = μx.prod μt := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have : IsFiniteMeasure μx :=
    ⟨by dsimp [μx]; rw [Measure.restrict_apply_univ]; exact torusCell_volume_lt_top n⟩
  rw [hprod_eq]
  have hmeas : AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => g p.1 * h p.2) (μx.prod μt) :=
    hg_meas.comp_fst.mul hh.aestronglyMeasurable.comp_snd
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have h1 : Integrable (fun _ : Fin n → ℝ => C ^ 2) μx := integrable_const (C ^ 2)
  have h2 : Integrable (fun t : ℝ => h t * h t) μt := hh.integrable_mul hh
  refine (h1.mul_prod h2).mono' (hmeas.norm.pow 2) ?_
  filter_upwards with p
  change ‖‖g p.1 * h p.2‖ ^ 2‖ ≤ C ^ 2 * (h p.2 * h p.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul, mul_pow, sq_abs,
    sq_abs, sq (h p.2)]
  exact mul_le_mul_of_nonneg_right
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd p.1) 2) (mul_self_nonneg _)

/-! ## 3. Minty's Monotonicity Identification Trick -/

/-- If `d_k ⇀ dLim` and `fluxOf F ∘ d_k ⇀ bLim` weakly in `L²(torusCell n × Ioo 0 1)`
and `limsup_k ∬ fluxOf F(d_k) : d_k ≤ ∬ bLim : dLim`, then `bLim = fluxOf F ∘ dLim` a.e. -/
private lemma minty_flux_ident {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam)
    (dSeq : ℕ → ((Fin n → ℝ) × ℝ) → Mat m n)
    (dLim bLim : ((Fin n → ℝ) × ℝ) → Mat m n)
    (hdSeq : ∀ k a j, MemLp (fun p => dSeq k p a j) 2
      (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
    (hbSeq : ∀ k a j, MemLp (fun p => fluxOf F (dSeq k p) a j) 2
      (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
    (hdLim : ∀ a j, MemLp (fun p => dLim p a j) 2
      (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
    (hbLim : ∀ a j, MemLp (fun p => bLim p a j) 2
      (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
    (hd_weak : ∀ a j (y : ((Fin n → ℝ) × ℝ) → ℝ),
      MemLp y 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) →
      Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, dSeq k p a j * y p) atTop
        (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, dLim p a j * y p)))
    (hb_weak : ∀ a j (y : ((Fin n → ℝ) × ℝ) → ℝ),
      MemLp y 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) →
      Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, fluxOf F (dSeq k p) a j * y p) atTop
        (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, bLim p a j * y p)))
    (hlimsup : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobInner (fluxOf F (dSeq k p)) (dSeq k p) ≤
        (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobInner (bLim p) (dLim p)) + ε) :
    ∀ᵐ p ∂(volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)), bLim p = fluxOf F (dLim p) := by
  let μcyl := volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μcyl := ⟨by
    dsimp [μcyl]; rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top⟩
  have hflux_memLp : ∀ (P : ((Fin n → ℝ) × ℝ) → Mat m n),
      (∀ a j, MemLp (fun p => P p a j) 2 μcyl) →
      ∀ a j, MemLp (fun p => fluxOf F (P p) a j) 2 μcyl := by
    intro P hP a j
    have hcont_f : Continuous (fun Q : Mat m n => fluxOf F Q a j) :=
      (hF.2.2.1.continuous_fderiv (by decide)).clm_apply continuous_const
    have hP_eq : P = fun p =>
        ∑ b : Fin m, ∑ l : Fin n, P p b l • (Pi.single b (Pi.single l (1 : ℝ)) : Mat m n) := by
      funext p b l
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single b]
      · rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single l]
        · simp
        · intro l' _ hl'; simp [hl']
        · intro hl; exact absurd (Finset.mem_univ l) hl
      · intro b' _ hb'; simp [hb']
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hP_meas : AEStronglyMeasurable P μcyl := by
      rw [hP_eq]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ =>
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ =>
          (hP b l).aestronglyMeasurable.smul_const _
    have hmeas : AEStronglyMeasurable (fun p => fluxOf F (P p) a j) μcyl :=
      hcont_f.comp_aestronglyMeasurable hP_meas
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    have hdom_int : Integrable (fun p =>
        2 * (fluxOf F 0 a j) ^ 2 + 2 * Lam ^ 2 * frobNormSq (P p)) μcyl := by
      have h1 : Integrable (fun _ : (Fin n → ℝ) × ℝ => 2 * (fluxOf F 0 a j) ^ 2) μcyl :=
        integrable_const _
      have h2 : Integrable (fun p => frobNormSq (P p)) μcyl := by
        unfold frobNormSq frobInner
        exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun l _ =>
          (hP b l).integrable_mul (hP b l)
      exact h1.add (h2.const_mul (2 * Lam ^ 2))
    refine hdom_int.mono' (hmeas.norm.pow 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    have hlip := (flux_monotone_and_lipschitz hF (P p) 0).2
    rw [sub_zero] at hlip
    have hsingle : (fluxOf F (P p) a j - fluxOf F 0 a j) ^ 2 ≤
        frobNormSq (fluxOf F (P p) - fluxOf F 0) := by
      unfold frobNormSq frobInner
      have hrow : (fluxOf F (P p) a j - fluxOf F 0 a j) ^ 2 ≤
          ∑ l : Fin n, (fluxOf F (P p) a l - fluxOf F 0 a l) *
            (fluxOf F (P p) a l - fluxOf F 0 a l) := by
        rw [sq]
        exact Finset.single_le_sum (f := fun l =>
            (fluxOf F (P p) a l - fluxOf F 0 a l) * (fluxOf F (P p) a l - fluxOf F 0 a l))
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
      have hmat : (∑ l : Fin n, (fluxOf F (P p) a l - fluxOf F 0 a l) *
          (fluxOf F (P p) a l - fluxOf F 0 a l)) ≤
          ∑ b : Fin m, ∑ l : Fin n, (fluxOf F (P p) b l - fluxOf F 0 b l) *
            (fluxOf F (P p) b l - fluxOf F 0 b l) :=
        Finset.single_le_sum (f := fun b => ∑ l : Fin n,
            (fluxOf F (P p) b l - fluxOf F 0 b l) * (fluxOf F (P p) b l - fluxOf F 0 b l))
          (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
      exact hrow.trans hmat
    have hdiff_le : (fluxOf F (P p) a j - fluxOf F 0 a j) ^ 2 ≤ Lam ^ 2 * frobNormSq (P p) :=
      hsingle.trans hlip
    nlinarith [sq_nonneg (fluxOf F (P p) a j - 2 * fluxOf F 0 a j)]
  have hint_frob : ∀ (A B : ((Fin n → ℝ) × ℝ) → Mat m n),
      (∀ a j, MemLp (fun p => A p a j) 2 μcyl) →
      (∀ a j, MemLp (fun p => B p a j) 2 μcyl) →
      Integrable (fun p => frobInner (A p) (B p)) μcyl := by
    intro A B hA hB
    unfold frobInner
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ =>
      (hA a j).integrable_mul (hB a j)
  -- Step 1: For any `P ∈ L²(μcyl; Mat m n)`, `0 ≤ ∫ frobInner (bLim - fluxOf F P) (dLim - P)`
  have hminty_ineq : ∀ (P : ((Fin n → ℝ) × ℝ) → Mat m n),
      (∀ a j, MemLp (fun p => P p a j) 2 μcyl) →
      0 ≤ ∫ p, frobInner (bLim p - fluxOf F (P p)) (dLim p - P p) ∂μcyl := by
    intro P hP
    have hFP := hflux_memLp P hP
    -- Prove `0 ≤ RHS + ε` for every `ε > 0`
    suffices hε : ∀ ε : ℝ, 0 < ε →
        0 ≤ (∫ p, frobInner (bLim p - fluxOf F (P p)) (dLim p - P p) ∂μcyl) + 3 * ε by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < -(∫ p, frobInner (bLim p - fluxOf F (P p)) (dLim p - P p) ∂μcyl) / 6 := by
        linarith
      linarith [hε _ hpos]
    intro ε hε
    have hlim1 : Tendsto (fun k => ∫ p, frobInner (fluxOf F (dSeq k p)) (P p) ∂μcyl) atTop
        (nhds (∫ p, frobInner (bLim p) (P p) ∂μcyl)) := by
      have hexp : ∀ (A : ((Fin n → ℝ) × ℝ) → Mat m n),
          (∀ a j, MemLp (fun p => A p a j) 2 μcyl) →
          ∫ p, frobInner (A p) (P p) ∂μcyl =
          ∑ a : Fin m, ∑ j : Fin n, ∫ p, A p a j * P p a j ∂μcyl := by
        intro A hA
        unfold frobInner
        have hmul : ∀ a j, Integrable (fun p => A p a j * P p a j) μcyl :=
          fun a j => (hA a j).integrable_mul (hP a j)
        rw [integral_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun j _ => hmul a j]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact integral_finsetSum Finset.univ fun j _ => hmul a j
      simp_rw [hexp (fun p => fluxOf F (dSeq _ p)) (hbSeq _), hexp bLim hbLim]
      exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun j _ => hb_weak a j _ (hP a j)
    have hlim2 : Tendsto (fun k => ∫ p, frobInner (fluxOf F (P p)) (dSeq k p) ∂μcyl) atTop
        (nhds (∫ p, frobInner (fluxOf F (P p)) (dLim p) ∂μcyl)) := by
      have hexp : ∀ (A : ((Fin n → ℝ) × ℝ) → Mat m n),
          (∀ a j, MemLp (fun p => A p a j) 2 μcyl) →
          ∫ p, frobInner (fluxOf F (P p)) (A p) ∂μcyl =
          ∑ a : Fin m, ∑ j : Fin n, ∫ p, A p a j * fluxOf F (P p) a j ∂μcyl := by
        intro A hA
        unfold frobInner
        have hmul : ∀ a j, Integrable (fun p => fluxOf F (P p) a j * A p a j) μcyl :=
          fun a j => (hFP a j).integrable_mul (hA a j)
        rw [integral_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun j _ => hmul a j]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum Finset.univ fun j _ => hmul a j]
        refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
      simp_rw [hexp (dSeq _) (hdSeq _), hexp dLim hdLim]
      exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun j _ => hd_weak a j _ (hFP a j)
    have hev0 := hlimsup ε hε
    have hev1 : ∀ᶠ k in atTop,
        (∫ p, frobInner (bLim p) (P p) ∂μcyl) - ε ≤
        ∫ p, frobInner (fluxOf F (dSeq k p)) (P p) ∂μcyl := by
      have h := (Metric.tendsto_atTop.mp hlim1) ε hε
      rw [eventually_atTop]
      obtain ⟨N, hN⟩ := h
      refine ⟨N, fun k hk => ?_⟩
      have hd := hN k hk
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have hev2 : ∀ᶠ k in atTop,
        (∫ p, frobInner (fluxOf F (P p)) (dLim p) ∂μcyl) - ε ≤
        ∫ p, frobInner (fluxOf F (P p)) (dSeq k p) ∂μcyl := by
      have h := (Metric.tendsto_atTop.mp hlim2) ε hε
      rw [eventually_atTop]
      obtain ⟨N, hN⟩ := h
      refine ⟨N, fun k hk => ?_⟩
      have hd := hN k hk
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    obtain ⟨k, hk0, hk1, hk2⟩ := (hev0.and (hev1.and hev2)).exists
    have hmon_k : 0 ≤ ∫ p, frobInner (fluxOf F (dSeq k p) - fluxOf F (P p)) (dSeq k p - P p) ∂μcyl := by
      refine integral_nonneg fun p => ?_
      have hm := (flux_monotone_and_lipschitz hF (dSeq k p) (P p)).1
      have hnn : 0 ≤ frobNormSq (dSeq k p - P p) := by
        unfold frobNormSq frobInner
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      exact (mul_nonneg hF.1.le hnn).trans hm
    have hsplit : ∀ (A B C D : ((Fin n → ℝ) × ℝ) → Mat m n),
        (∀ a j, MemLp (fun p => A p a j) 2 μcyl) →
        (∀ a j, MemLp (fun p => B p a j) 2 μcyl) →
        (∀ a j, MemLp (fun p => C p a j) 2 μcyl) →
        (∀ a j, MemLp (fun p => D p a j) 2 μcyl) →
        ∫ p, frobInner (A p - B p) (C p - D p) ∂μcyl =
          (∫ p, frobInner (A p) (C p) ∂μcyl) - (∫ p, frobInner (A p) (D p) ∂μcyl) -
          (∫ p, frobInner (B p) (C p) ∂μcyl) + (∫ p, frobInner (B p) (D p) ∂μcyl) := by
      intro A B C D hA hB hC hD
      have hpw : (fun p => frobInner (A p - B p) (C p - D p)) =
          fun p => ((frobInner (A p) (C p) - frobInner (A p) (D p)) -
            frobInner (B p) (C p)) + frobInner (B p) (D p) := by
        funext p; unfold frobInner
        simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
        ring
      have h1 : Integrable (fun p => frobInner (A p) (C p) - frobInner (A p) (D p)) μcyl :=
        (hint_frob A C hA hC).sub (hint_frob A D hA hD)
      have h2 : Integrable (fun p => (frobInner (A p) (C p) - frobInner (A p) (D p)) -
          frobInner (B p) (C p)) μcyl :=
        h1.sub (hint_frob B C hB hC)
      rw [hpw, integral_add h2 (hint_frob B D hB hD),
        integral_sub h1 (hint_frob B C hB hC),
        integral_sub (hint_frob A C hA hC) (hint_frob A D hA hD)]
    rw [hsplit (fun p => fluxOf F (dSeq k p)) (fun p => fluxOf F (P p)) (dSeq k) P
        (hbSeq k) hFP (hdSeq k) hP] at hmon_k
    rw [hsplit bLim (fun p => fluxOf F (P p)) dLim P hbLim hFP hdLim hP]
    linarith
  -- Step 2: Plug in `P = dLim + δ • W` with `W = bLim - fluxOf F dLim`, `δ = 1 / (2 * (Lam + 1))`!
  let W : ((Fin n → ℝ) × ℝ) → Mat m n := fun p => bLim p - fluxOf F (dLim p)
  have hW_mem : ∀ a j, MemLp (fun p => W p a j) 2 μcyl := fun a j =>
    (hbLim a j).sub (hflux_memLp dLim hdLim a j)
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hF.1 hF.2.1
  set δ : ℝ := 1 / (2 * (Lam + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let P : ((Fin n → ℝ) × ℝ) → Mat m n := fun p => dLim p + δ • W p
  have hP_mem : ∀ a j, MemLp (fun p => P p a j) 2 μcyl := fun a j =>
    (hdLim a j).add ((hW_mem a j).const_mul δ)
  have hFP_mem := hflux_memLp P hP_mem
  have hineq := hminty_ineq P hP_mem
  have hneg_pull : ∫ p, frobInner (bLim p - fluxOf F (P p)) (dLim p - P p) ∂μcyl =
      -δ * ∫ p, frobInner (bLim p - fluxOf F (P p)) (W p) ∂μcyl := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    have hdiff : dLim p - P p = -(δ • W p) := by dsimp [P]; abel
    rw [hdiff]
    unfold frobInner
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hneg_pull] at hineq
  have hnonpos : ∫ p, frobInner (bLim p - fluxOf F (P p)) (W p) ∂μcyl ≤ 0 := by
    nlinarith
  have hpw_lb : ∀ p, (1 - Lam * δ) * frobNormSq (W p) ≤
      frobInner (bLim p - fluxOf F (P p)) (W p) := by
    intro p
    have hsplit : frobInner (bLim p - fluxOf F (P p)) (W p) =
        frobNormSq (W p) + frobInner (fluxOf F (dLim p) - fluxOf F (P p)) (W p) := by
      unfold frobNormSq frobInner
      simp only [W, Pi.sub_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    -- Use `frobNormSq (A + c • B) ≥ 0` with `c = Lam * δ > 0`
    let A : Mat m n := fluxOf F (dLim p) - fluxOf F (P p)
    have hcs_sq : 0 ≤ frobNormSq (A + (Lam * δ) • W p) := by
      unfold frobNormSq frobInner
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hexp : frobNormSq (A + (Lam * δ) • W p) =
        frobNormSq A + 2 * (Lam * δ) * frobInner A (W p) + (Lam * δ) ^ 2 * frobNormSq (W p) := by
      unfold frobNormSq frobInner
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hlip := (flux_monotone_and_lipschitz hF (dLim p) (P p)).2
    have hdp_sq : frobNormSq (dLim p - P p) = δ ^ 2 * frobNormSq (W p) := by
      have hdiff : dLim p - P p = -(δ • W p) := by dsimp [P]; abel
      rw [hdiff]; unfold frobNormSq frobInner
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    have hA_bd : frobNormSq A ≤ (Lam * δ) ^ 2 * frobNormSq (W p) := by
      calc frobNormSq A ≤ Lam ^ 2 * frobNormSq (dLim p - P p) := hlip
        _ = (Lam * δ) ^ 2 * frobNormSq (W p) := by rw [hdp_sq]; ring
    have hc_pos : 0 < Lam * δ := mul_pos hLam_pos hδ_pos
    have hneg_bd : -(Lam * δ) * frobNormSq (W p) ≤ frobInner A (W p) := by
      nlinarith
    nlinarith
  have hint_W2 : Integrable (fun p => frobNormSq (W p)) μcyl := hint_frob W W hW_mem hW_mem
  have hint_rhs : Integrable (fun p => frobInner (bLim p - fluxOf F (P p)) (W p)) μcyl :=
    hint_frob (fun p => bLim p - fluxOf F (P p)) W
      (fun a j => (hbLim a j).sub (hFP_mem a j)) hW_mem
  have hint_lb : (1 - Lam * δ) * ∫ p, frobNormSq (W p) ∂μcyl ≤ 0 := by
    calc (1 - Lam * δ) * ∫ p, frobNormSq (W p) ∂μcyl
        = ∫ p, (1 - Lam * δ) * frobNormSq (W p) ∂μcyl := (integral_const_mul _ _).symm
      _ ≤ ∫ p, frobInner (bLim p - fluxOf F (P p)) (W p) ∂μcyl :=
          integral_mono (hint_W2.const_mul _) hint_rhs hpw_lb
      _ ≤ 0 := hnonpos
  have h1m_pos : 0 < 1 - Lam * δ := by
    dsimp [δ]
    have hden : (0 : ℝ) < 2 * (Lam + 1) := by positivity
    rw [sub_pos, mul_one_div, div_lt_one hden]
    linarith
  have hW_nn : ∀ p, 0 ≤ frobNormSq (W p) := fun p => by
    unfold frobNormSq frobInner
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hint_eq0 : ∫ p, frobNormSq (W p) ∂μcyl = 0 := by
    have hge : 0 ≤ ∫ p, frobNormSq (W p) ∂μcyl := integral_nonneg hW_nn
    nlinarith
  have hae0 : (fun p => frobNormSq (W p)) =ᵐ[μcyl] 0 :=
    (integral_eq_zero_iff_of_nonneg hW_nn hint_W2).mp hint_eq0
  filter_upwards [hae0] with p hp
  funext a j
  have hrow0 : ∑ l : Fin n, W p a l * W p a l = 0 := by
    have hsum0 : ∑ b : Fin m, ∑ l : Fin n, W p b l * W p b l = 0 := hp
    have hle := Finset.single_le_sum
      (f := fun b => ∑ l : Fin n, W p b l * W p b l)
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
    have hge : 0 ≤ ∑ l : Fin n, W p a l * W p a l :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  have hentry0 : W p a j * W p a j = 0 := by
    have hle := Finset.single_le_sum (f := fun l => W p a l * W p a l)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
    have hge : 0 ≤ W p a j * W p a j := mul_self_nonneg _
    linarith
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hentry0)

/-! ## 4. Weak Limit Extraction from the Galerkin Sequence -/

/-- `L²` membership and uniform `Lp` norm bounds for a Galerkin ODE sequence `c`. -/
private lemma galerkin_seq_memLp {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam)
    (v₀ : (Fin n → ℝ) → (Fin m → ℝ))
    (c : ∀ N : ℕ, ℝ → GalSpace m n N)
    (hc_deriv : ∀ N t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (c N) (galRHS F (c N t)) (Set.Icc (0 : ℝ) 1) t)
    (hc_bd : ∀ N t, t ∈ Set.Icc (0 : ℝ) 1 → ‖c N t‖ ^ 2 ≤ ∫ x in torusCell n, vecNormSq (v₀ x))
    (hc_u_bd : ∀ N, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, vecNormSq (galU (c N p.2) p.1) ≤
      ∫ x in torusCell n, vecNormSq (v₀ x))
    (hc_du_bd : ∀ N, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (galDU (c N p.2) p.1) ≤
      (∫ x in torusCell n, vecNormSq (v₀ x)) / (2 * lam))
    (hc_b_bd : ∀ N, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (fluxOf F (galDU (c N p.2) p.1)) ≤
      Lam ^ 2 * (∫ x in torusCell n, vecNormSq (v₀ x)) / (2 * lam)) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∃ (hu_mem : ∀ N a, MemLp (fun p : (Fin n → ℝ) × ℝ => galU (c N p.2) p.1 a) 2
          (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
        (hd_mem : ∀ N a j, MemLp (fun p : (Fin n → ℝ) × ℝ => galDU (c N p.2) p.1 a j) 2
          (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
        (hb_mem : ∀ N a j, MemLp (fun p : (Fin n → ℝ) × ℝ => fluxOf F (galDU (c N p.2) p.1) a j) 2
          (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
        (hu1_mem : ∀ N a, MemLp (fun x : Fin n → ℝ => galU (c N 1) x a) 2
          (volume.restrict (torusCell n))),
        (∀ (a : Fin m) (N : ℕ), ‖(hu_mem N a).toLp _‖ ≤ M) ∧
        (∀ (a : Fin m) (j : Fin n) (N : ℕ), ‖(hd_mem N a j).toLp _‖ ≤ M) ∧
        (∀ (a : Fin m) (j : Fin n) (N : ℕ), ‖(hb_mem N a j).toLp _‖ ≤ M) ∧
        (∀ (a : Fin m) (N : ℕ), ‖(hu1_mem N a).toLp _‖ ≤ M) := by
  let μx := volume.restrict (torusCell n)
  let μcyl := volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μx :=
    ⟨by dsimp [μx]; rw [Measure.restrict_apply_univ]; exact torusCell_volume_lt_top n⟩
  have : IsFiniteMeasure μcyl := ⟨by
    dsimp [μcyl]; rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top⟩
  have hcompact_cell : IsCompact (closure (torusCell n)) := by
    have hsub : torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
      fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))
  have hcompact_cyl : IsCompact (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) :=
    hcompact_cell.prod isCompact_Icc
  have hcyl_sub : torusCell n ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono subset_closure Set.Ioo_subset_Icc_self
  have hmeas_cyl : MeasurableSet (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioo
  have hmeas_cell : MeasurableSet (torusCell n) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hc_cont : ∀ N, ContinuousOn (c N) (Set.Icc (0 : ℝ) 1) :=
    fun N t ht => (hc_deriv N t ht).continuousWithinAt
  have hgalU_cont : ∀ N, ContinuousOn (fun p : (Fin n → ℝ) × ℝ => galU (c N p.2) p.1)
      (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro N
    rw [continuousOn_pi]; intro a
    refine continuousOn_finsetSum _ fun β _ => ContinuousOn.mul ?_ ?_
    · have hcoord : Continuous (fun v : GalSpace m n N => v (a, β)) :=
        (continuous_apply (a, β)).comp
          (WithLp.linearEquiv 2 ℝ (GalIdx m n N → ℝ)).toContinuousLinearMap.continuous
      exact hcoord.comp_continuousOn ((hc_cont N).comp continuousOn_snd fun p hp => hp.2)
    · exact ((psi_contDiff n β.1).continuous.comp continuous_fst).continuousOn
  have hgalDU_cont : ∀ N, ContinuousOn (fun p : (Fin n → ℝ) × ℝ => galDU (c N p.2) p.1)
      (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro N
    rw [continuousOn_pi]; intro a; rw [continuousOn_pi]; intro j
    refine continuousOn_finsetSum _ fun β _ => ContinuousOn.mul ?_ ?_
    · have hcoord : Continuous (fun v : GalSpace m n N => v (a, β)) :=
        (continuous_apply (a, β)).comp
          (WithLp.linearEquiv 2 ℝ (GalIdx m n N → ℝ)).toContinuousLinearMap.continuous
      exact hcoord.comp_continuousOn ((hc_cont N).comp continuousOn_snd fun p hp => hp.2)
    · have hdx : Continuous (partialX (psi n β.1) j) := by
        have heq : partialX (psi n β.1) j = fun x => freqCoeff β.1 j * psi n (flipIdx β.1) x :=
          funext (partialX_psi n β.1 j)
        rw [heq]; exact continuous_const.mul (psi_contDiff n (flipIdx β.1)).continuous
      exact (hdx.comp continuous_fst).continuousOn
  have hgalB_cont : ∀ N, ContinuousOn (fun p : (Fin n → ℝ) × ℝ => fluxOf F (galDU (c N p.2) p.1))
      (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro N
    have hf : Continuous (fluxOf F) :=
      continuous_pi fun a => continuous_pi fun j =>
        (hF.2.2.1.continuous_fderiv (by decide)).clm_apply continuous_const
    exact hf.comp_continuousOn (hgalDU_cont N)
  have hmem_of_cont_cyl : ∀ {f : (Fin n → ℝ) × ℝ → ℝ},
      ContinuousOn f (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) → MemLp f 2 μcyl := by
    intro f hf
    obtain ⟨C, hC⟩ := hcompact_cyl.exists_bound_of_continuousOn hf
    exact MemLp.of_bound
      ((hf.mono hcyl_sub).aestronglyMeasurable hmeas_cyl) C
      ((ae_restrict_mem hmeas_cyl).mono fun p hp => hC p (hcyl_sub hp))
  have hu_mem : ∀ N a, MemLp (fun p : (Fin n → ℝ) × ℝ => galU (c N p.2) p.1 a) 2 μcyl :=
    fun N a => hmem_of_cont_cyl ((continuous_apply a).comp_continuousOn (hgalU_cont N))
  have hd_mem : ∀ N a j, MemLp (fun p : (Fin n → ℝ) × ℝ => galDU (c N p.2) p.1 a j) 2 μcyl :=
    fun N a j => hmem_of_cont_cyl
      ((continuous_apply j).comp_continuousOn ((continuous_apply a).comp_continuousOn (hgalDU_cont N)))
  have hb_mem : ∀ N a j,
      MemLp (fun p : (Fin n → ℝ) × ℝ => fluxOf F (galDU (c N p.2) p.1) a j) 2 μcyl :=
    fun N a j => hmem_of_cont_cyl
      ((continuous_apply j).comp_continuousOn ((continuous_apply a).comp_continuousOn (hgalB_cont N)))
  have hu1_mem : ∀ N a, MemLp (fun x : Fin n → ℝ => galU (c N 1) x a) 2 μx := by
    intro N a
    have hc1 : Continuous (fun x : Fin n → ℝ => galU (c N 1) x a) :=
      continuous_finsetSum _ fun β _ => continuous_const.mul (psi_contDiff n β.1).continuous
    obtain ⟨C, hC⟩ := hcompact_cell.exists_bound_of_continuousOn hc1.continuousOn
    exact MemLp.of_bound hc1.aestronglyMeasurable C
      ((ae_restrict_mem hmeas_cell).mono fun x hx => hC x (subset_closure hx))
  set E₀ : ℝ := ∫ x in torusCell n, vecNormSq (v₀ x)
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun x => by
    unfold vecNormSq vecInner; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hlam_pos : 0 < lam := hF.1
  set M : ℝ := Real.sqrt E₀ + Real.sqrt (E₀ / (2 * lam)) +
      Real.sqrt (Lam ^ 2 * E₀ / (2 * lam)) + 1
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hnorm_sq_eq : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
      (hf : MemLp f 2 μ), ‖hf.toLp f‖ ^ 2 = ∫ p, f p * f p ∂μ := by
    intro α _ μ f hf
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with p hp
    simp [hp, sq]
  have huLp_bd : ∀ (a : Fin m) (N : ℕ), ‖(hu_mem N a).toLp _‖ ≤ M := by
    intro a N
    have hsq : ‖(hu_mem N a).toLp _‖ ^ 2 ≤ E₀ := by
      rw [hnorm_sq_eq]
      calc ∫ p, galU (c N p.2) p.1 a * galU (c N p.2) p.1 a ∂μcyl
          ≤ ∫ p, vecNormSq (galU (c N p.2) p.1) ∂μcyl := by
            refine integral_mono ((hu_mem N a).integrable_mul (hu_mem N a)) ?_ fun p => ?_
            · unfold vecNormSq vecInner
              exact integrable_finsetSum _ fun b _ => (hu_mem N b).integrable_mul (hu_mem N b)
            · unfold vecNormSq vecInner
              exact Finset.single_le_sum (f := fun b => galU (c N p.2) p.1 b * galU (c N p.2) p.1 b)
                (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
        _ ≤ E₀ := hc_u_bd N
    have hle_sqrt : ‖(hu_mem N a).toLp _‖ ≤ Real.sqrt E₀ :=
      (Real.le_sqrt (norm_nonneg _) hE₀_nn).mpr hsq
    dsimp [M]; linarith [Real.sqrt_nonneg (E₀ / (2 * lam)), Real.sqrt_nonneg (Lam ^ 2 * E₀ / (2 * lam))]
  have hdLp_bd : ∀ (a : Fin m) (j : Fin n) (N : ℕ), ‖(hd_mem N a j).toLp _‖ ≤ M := by
    intro a j N
    have hsq : ‖(hd_mem N a j).toLp _‖ ^ 2 ≤ E₀ / (2 * lam) := by
      rw [hnorm_sq_eq]
      calc ∫ p, galDU (c N p.2) p.1 a j * galDU (c N p.2) p.1 a j ∂μcyl
          ≤ ∫ p, frobNormSq (galDU (c N p.2) p.1) ∂μcyl := by
            refine integral_mono ((hd_mem N a j).integrable_mul (hd_mem N a j)) ?_ fun p => ?_
            · unfold frobNormSq frobInner
              exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun l _ =>
                (hd_mem N b l).integrable_mul (hd_mem N b l)
            · unfold frobNormSq frobInner
              exact (Finset.single_le_sum (f := fun l =>
                  galDU (c N p.2) p.1 a l * galDU (c N p.2) p.1 a l)
                (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans
                (Finset.single_le_sum (f := fun b => ∑ l : Fin n,
                  galDU (c N p.2) p.1 b l * galDU (c N p.2) p.1 b l)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a))
        _ ≤ E₀ / (2 * lam) := hc_du_bd N
    have hle_sqrt : ‖(hd_mem N a j).toLp _‖ ≤
        Real.sqrt (E₀ / (2 * lam)) :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq
    dsimp [M]; linarith [Real.sqrt_nonneg E₀, Real.sqrt_nonneg (Lam ^ 2 * E₀ / (2 * lam))]
  have hbLp_bd : ∀ (a : Fin m) (j : Fin n) (N : ℕ),
      ‖(hb_mem N a j).toLp _‖ ≤ M := by
    intro a j N
    have hsq : ‖(hb_mem N a j).toLp _‖ ^ 2 ≤
        Lam ^ 2 * E₀ / (2 * lam) := by
      rw [hnorm_sq_eq]
      calc ∫ p, fluxOf F (galDU (c N p.2) p.1) a j * fluxOf F (galDU (c N p.2) p.1) a j ∂μcyl
          ≤ ∫ p, frobNormSq (fluxOf F (galDU (c N p.2) p.1)) ∂μcyl := by
            refine integral_mono ((hb_mem N a j).integrable_mul (hb_mem N a j)) ?_ fun p => ?_
            · unfold frobNormSq frobInner
              exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun l _ =>
                (hb_mem N b l).integrable_mul (hb_mem N b l)
            · unfold frobNormSq frobInner
              exact (Finset.single_le_sum (f := fun l =>
                  fluxOf F (galDU (c N p.2) p.1) a l * fluxOf F (galDU (c N p.2) p.1) a l)
                (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans
                (Finset.single_le_sum (f := fun b => ∑ l : Fin n,
                  fluxOf F (galDU (c N p.2) p.1) b l * fluxOf F (galDU (c N p.2) p.1) b l)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a))
        _ ≤ Lam ^ 2 * E₀ / (2 * lam) := hc_b_bd N
    have hle_sqrt : ‖(hb_mem N a j).toLp _‖ ≤
        Real.sqrt (Lam ^ 2 * E₀ / (2 * lam)) :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq
    dsimp [M]; linarith [Real.sqrt_nonneg E₀, Real.sqrt_nonneg (E₀ / (2 * lam))]
  have hu1Lp_bd : ∀ (a : Fin m) (N : ℕ), ‖(hu1_mem N a).toLp _‖ ≤ M := by
    intro a N
    have hsq : ‖(hu1_mem N a).toLp _‖ ^ 2 ≤ E₀ := by
      rw [hnorm_sq_eq]
      calc ∫ x, galU (c N 1) x a * galU (c N 1) x a ∂μx
          ≤ ∫ x, vecNormSq (galU (c N 1) x) ∂μx := by
            refine integral_mono ((hu1_mem N a).integrable_mul (hu1_mem N a)) ?_ fun x => ?_
            · unfold vecNormSq vecInner
              exact integrable_finsetSum _ fun b _ => (hu1_mem N b).integrable_mul (hu1_mem N b)
            · unfold vecNormSq vecInner
              exact Finset.single_le_sum (f := fun b => galU (c N 1) x b * galU (c N 1) x b)
                (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
        _ = ‖c N 1‖ ^ 2 := galU_l2_norm_sq (c N 1)
        _ ≤ E₀ := hc_bd N 1 (Set.right_mem_Icc.mpr zero_le_one)
    have hle_sqrt : ‖(hu1_mem N a).toLp _‖ ≤ Real.sqrt E₀ :=
      (Real.le_sqrt (norm_nonneg _) hE₀_nn).mpr hsq
    dsimp [M]; linarith [Real.sqrt_nonneg (E₀ / (2 * lam)), Real.sqrt_nonneg (Lam ^ 2 * E₀ / (2 * lam))]
  exact ⟨M, hM_nn, hu_mem, hd_mem, hb_mem, hu1_mem, huLp_bd, hdLp_bd, hbLp_bd, hu1Lp_bd⟩

set_option maxHeartbeats 600000 in
/-- Core weak-subsequence extraction from a given family `c` of Galerkin solutions. -/
private lemma galerkin_weak_extract_of_seq {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam)
    (v₀ : (Fin n → ℝ) → (Fin m → ℝ))
    (c : ∀ N : ℕ, ℝ → GalSpace m n N)
    (hc_deriv : ∀ N t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (c N) (galRHS F (c N t)) (Set.Icc (0 : ℝ) 1) t)
    (hc0_bd : ∀ N, ‖c N 0‖ ^ 2 ≤ ∫ x in torusCell n, vecNormSq (v₀ x))
    (hc_bd : ∀ N t, t ∈ Set.Icc (0 : ℝ) 1 → ‖c N t‖ ^ 2 ≤ ∫ x in torusCell n, vecNormSq (v₀ x))
    (hc_energy : ∀ N, (1 / 2 : ℝ) * ‖c N 1‖ ^ 2 +
      ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
        frobInner (fluxOf F (galDU (c N p.2) p.1)) (galDU (c N p.2) p.1) =
      (1 / 2 : ℝ) * ‖c N 0‖ ^ 2)
    (hc_u_bd : ∀ N, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, vecNormSq (galU (c N p.2) p.1) ≤
      ∫ x in torusCell n, vecNormSq (v₀ x))
    (hc_du_bd : ∀ N, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (galDU (c N p.2) p.1) ≤
      (∫ x in torusCell n, vecNormSq (v₀ x)) / (2 * lam))
    (hc_b_bd : ∀ N, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (fluxOf F (galDU (c N p.2) p.1)) ≤
      Lam ^ 2 * (∫ x in torusCell n, vecNormSq (v₀ x)) / (2 * lam)) :
    ∃ (φ : ℕ → ℕ)
      (uLim : Fin m → ((Fin n → ℝ) × ℝ) → ℝ)
      (dLim bLim : ((Fin n → ℝ) × ℝ) → Mat m n)
      (u1Lim : Fin m → (Fin n → ℝ) → ℝ),
      StrictMono φ ∧
      (∀ a, MemLp (uLim a) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a j, MemLp (fun p => dLim p a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a j, MemLp (fun p => bLim p a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a, MemLp (u1Lim a) 2 (volume.restrict (torusCell n))) ∧
      (∀ k a, MemLp (fun p => galU (c (φ k) p.2) p.1 a) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ k a j, MemLp (fun p => galDU (c (φ k) p.2) p.1 a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ k a j, MemLp (fun p => fluxOf F (galDU (c (φ k) p.2) p.1) a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a (y : ((Fin n → ℝ) × ℝ) → ℝ),
        MemLp y 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) →
        Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, galU (c (φ k) p.2) p.1 a * y p) atTop
          (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, uLim a p * y p))) ∧
      (∀ a j (y : ((Fin n → ℝ) × ℝ) → ℝ),
        MemLp y 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) →
        Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, galDU (c (φ k) p.2) p.1 a j * y p) atTop
          (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, dLim p a j * y p))) ∧
      (∀ a j (y : ((Fin n → ℝ) × ℝ) → ℝ),
        MemLp y 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) →
        Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, fluxOf F (galDU (c (φ k) p.2) p.1) a j * y p) atTop
          (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, bLim p a j * y p))) ∧
      (∀ a (β : BasisIdx n),
        Tendsto (fun k => ∫ x in torusCell n, galU (c (φ k) 1) x a * psi n β x) atTop
          (nhds (∫ x in torusCell n, u1Lim a x * psi n β x))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            frobInner (fluxOf F (galDU (c (φ k) p.2) p.1)) (galDU (c (φ k) p.2) p.1) ≤
          (1 / 2 : ℝ) * (∫ x in torusCell n, vecNormSq (v₀ x)) -
          (1 / 2 : ℝ) * (∑ a : Fin m, ∫ x in torusCell n, u1Lim a x * u1Lim a x) + ε) := by
  let μx := volume.restrict (torusCell n)
  let μcyl := volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)
  obtain ⟨M, hM_nn, hu_mem, hd_mem, hb_mem, hu1_mem, huLp_bd, hdLp_bd, hbLp_bd, hu1Lp_bd⟩ :=
    galerkin_seq_memLp hF v₀ c hc_deriv hc_bd hc_u_bd hc_du_bd hc_b_bd
  set E₀ : ℝ := ∫ x in torusCell n, vecNormSq (v₀ x)
  have hnorm_sq_eq : ∀ {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 μx),
      ‖hf.toLp f‖ ^ 2 = ∫ p, f p * f p ∂μx := by
    intro f hf
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with p hp
    simp [hp, sq]
  -- Pack the three cylinder families into one finite index type and extract weak subsequence
  let Xcyl : (Fin m ⊕ (Fin m × Fin n) ⊕ (Fin m × Fin n)) → ℕ → Lp ℝ 2 μcyl
    | Sum.inl a, N => (hu_mem N a).toLp _
    | Sum.inr (Sum.inl (a, j)), N => (hd_mem N a j).toLp _
    | Sum.inr (Sum.inr (a, j)), N => (hb_mem N a j).toLp _
  obtain ⟨φ₁, XLim, hφ₁_mono, _, hφ₁_lim⟩ :=
    hilbert_weak_subseq_finset (cylinder01HilbertBasis n) Finset.univ Xcyl M hM_nn (fun idx _ N => by
      rcases idx with a | (⟨a, j⟩ | ⟨a, j⟩)
      · exact huLp_bd a N
      · exact hdLp_bd a j N
      · exact hbLp_bd a j N)
  obtain ⟨φ₂, u1LimLp, hφ₂_mono, _, hφ₂_lim⟩ :=
    hilbert_weak_subseq_finset (torusHilbertBasis n) Finset.univ
      (fun a k => (hu1_mem (φ₁ k) a).toLp _) M hM_nn
      (fun a _ k => hu1Lp_bd a (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  -- Concrete function representatives of the weak limits
  let uLim : Fin m → ((Fin n → ℝ) × ℝ) → ℝ := fun a => (XLim (Sum.inl a) : ((Fin n → ℝ) × ℝ) → ℝ)
  let dLim : ((Fin n → ℝ) × ℝ) → Mat m n :=
    fun p a j => (XLim (Sum.inr (Sum.inl (a, j))) : ((Fin n → ℝ) × ℝ) → ℝ) p
  let bLim : ((Fin n → ℝ) × ℝ) → Mat m n :=
    fun p a j => (XLim (Sum.inr (Sum.inr (a, j))) : ((Fin n → ℝ) × ℝ) → ℝ) p
  let u1Lim : Fin m → (Fin n → ℝ) → ℝ := fun a => (u1LimLp a : (Fin n → ℝ) → ℝ)
  let dSeq : ℕ → ((Fin n → ℝ) × ℝ) → Mat m n := fun k p => galDU (c (φ k) p.2) p.1
  -- Inner-product weak convergence in integral form
  have hinner_toLp : ∀ {f g : ((Fin n → ℝ) × ℝ) → ℝ} (hf : MemLp f 2 μcyl) (hg : MemLp g 2 μcyl),
      ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ p, f p * g p ∂μcyl := fun hf hg => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hp1 hp2
    rw [RCLike.inner_apply, conj_trivial, hp1, hp2, mul_comm]
  have hinner_lim : ∀ (L : Lp ℝ 2 μcyl) {g : ((Fin n → ℝ) × ℝ) → ℝ} (hg : MemLp g 2 μcyl),
      ⟪L, hg.toLp g⟫_ℝ = ∫ p, (L : ((Fin n → ℝ) × ℝ) → ℝ) p * g p ∂μcyl := fun L {_g} hg => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with p hp2
    rw [RCLike.inner_apply, conj_trivial, hp2, mul_comm]
  have hu_weak : ∀ a (y : ((Fin n → ℝ) × ℝ) → ℝ), MemLp y 2 μcyl →
      Tendsto (fun k => ∫ p, galU (c (φ k) p.2) p.1 a * y p ∂μcyl) atTop
        (nhds (∫ p, uLim a p * y p ∂μcyl)) := by
    intro a y hy
    have h := (hφ₁_lim (Sum.inl a) (Finset.mem_univ _) (hy.toLp y)).comp hφ₂_mono.tendsto_atTop
    have hlhs : ∀ k, ((fun k => ⟪Xcyl (Sum.inl a) (φ₁ k), hy.toLp y⟫_ℝ) ∘ φ₂) k =
        ∫ p, galU (c (φ k) p.2) p.1 a * y p ∂μcyl := fun k => by
      dsimp only [Function.comp_apply, Xcyl, φ]
      exact hinner_toLp (hu_mem (φ k) a) hy
    have hrhs : ⟪XLim (Sum.inl a), hy.toLp y⟫_ℝ = ∫ p, uLim a p * y p ∂μcyl :=
      hinner_lim (XLim (Sum.inl a)) hy
    rw [hrhs] at h
    exact h.congr hlhs
  have hd_weak : ∀ a j (y : ((Fin n → ℝ) × ℝ) → ℝ), MemLp y 2 μcyl →
      Tendsto (fun k => ∫ p, dSeq k p a j * y p ∂μcyl) atTop
        (nhds (∫ p, dLim p a j * y p ∂μcyl)) := by
    intro a j y hy
    have h := (hφ₁_lim (Sum.inr (Sum.inl (a, j))) (Finset.mem_univ _) (hy.toLp y)).comp
      hφ₂_mono.tendsto_atTop
    have hlhs : ∀ k, ((fun k => ⟪Xcyl (Sum.inr (Sum.inl (a, j))) (φ₁ k), hy.toLp y⟫_ℝ) ∘ φ₂) k =
        ∫ p, dSeq k p a j * y p ∂μcyl := fun k => by
      dsimp only [Function.comp_apply, Xcyl, dSeq, φ]
      exact hinner_toLp (hd_mem (φ k) a j) hy
    have hrhs : ⟪XLim (Sum.inr (Sum.inl (a, j))), hy.toLp y⟫_ℝ = ∫ p, dLim p a j * y p ∂μcyl :=
      hinner_lim (XLim (Sum.inr (Sum.inl (a, j)))) hy
    rw [hrhs] at h
    exact h.congr hlhs
  have hb_weak : ∀ a j (y : ((Fin n → ℝ) × ℝ) → ℝ), MemLp y 2 μcyl →
      Tendsto (fun k => ∫ p, fluxOf F (dSeq k p) a j * y p ∂μcyl) atTop
        (nhds (∫ p, bLim p a j * y p ∂μcyl)) := by
    intro a j y hy
    have h := (hφ₁_lim (Sum.inr (Sum.inr (a, j))) (Finset.mem_univ _) (hy.toLp y)).comp
      hφ₂_mono.tendsto_atTop
    have hlhs : ∀ k, ((fun k => ⟪Xcyl (Sum.inr (Sum.inr (a, j))) (φ₁ k), hy.toLp y⟫_ℝ) ∘ φ₂) k =
        ∫ p, fluxOf F (dSeq k p) a j * y p ∂μcyl := fun k => by
      dsimp only [Function.comp_apply, Xcyl, dSeq, φ]
      exact hinner_toLp (hb_mem (φ k) a j) hy
    have hrhs : ⟪XLim (Sum.inr (Sum.inr (a, j))), hy.toLp y⟫_ℝ = ∫ p, bLim p a j * y p ∂μcyl :=
      hinner_lim (XLim (Sum.inr (Sum.inr (a, j)))) hy
    rw [hrhs] at h
    exact h.congr hlhs
  have hu1_weak : ∀ a (β : BasisIdx n),
      Tendsto (fun k => ∫ x in torusCell n, galU (c (φ k) 1) x a * psi n β x) atTop
        (nhds (∫ x in torusCell n, u1Lim a x * psi n β x)) := by
    intro a β
    have h := hφ₂_lim a (Finset.mem_univ a) (psiLp n β)
    have hlhs : ∀ k, ⟪(hu1_mem (φ₁ (φ₂ k)) a).toLp _, psiLp n β⟫_ℝ =
        ∫ x in torusCell n, galU (c (φ k) 1) x a * psi n β x := fun k => by
      rw [inner_psiLp_eq]
      refine integral_congr_ae ?_
      filter_upwards [(hu1_mem (φ₁ (φ₂ k)) a).coeFn_toLp] with x hx
      rw [hx]; rfl
    have hrhs : ⟪u1LimLp a, psiLp n β⟫_ℝ = ∫ x in torusCell n, u1Lim a x * psi n β x :=
      inner_psiLp_eq (u1LimLp a) β
    rw [hrhs] at h
    exact h.congr hlhs
  -- Energy limsup inequality from Galerkin energy identity + `weak_norm_sq_lsc`
  have hlimsup : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobInner (fluxOf F (dSeq k p)) (dSeq k p) ≤
        (1 / 2 : ℝ) * E₀ - (1 / 2 : ℝ) * (∑ a : Fin m, ∫ x in torusCell n, u1Lim a x * u1Lim a x) + ε := by
    intro ε hε
    set ε' : ℝ := 2 * ε / ((m : ℝ) + 1)
    have hε'_pos : 0 < ε' := div_pos (by linarith) (by positivity)
    have hlsc : ∀ a : Fin m, ∀ᶠ k in atTop,
        ‖u1LimLp a‖ ^ 2 - ε' ≤ ‖(hu1_mem (φ k) a).toLp (fun x => galU (c (φ k) 1) x a)‖ ^ 2 :=
      fun a => weak_norm_sq_lsc (hφ₂_lim a (Finset.mem_univ a)) ε' hε'_pos
    have hlsc_all : ∀ᶠ k in atTop, ∀ a : Fin m,
        ‖u1LimLp a‖ ^ 2 - ε' ≤ ‖(hu1_mem (φ k) a).toLp (fun x => galU (c (φ k) 1) x a)‖ ^ 2 :=
      eventually_all.mpr hlsc
    filter_upwards [hlsc_all] with k hk
    have hsum_lsc : (∑ a : Fin m, ‖u1LimLp a‖ ^ 2) - (m : ℝ) * ε' ≤
        ∑ a : Fin m, ‖(hu1_mem (φ k) a).toLp (fun x => galU (c (φ k) 1) x a)‖ ^ 2 := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun a _ => hk a
      simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using h1
    have hsum_k : ∑ a : Fin m, ‖(hu1_mem (φ k) a).toLp (fun x => galU (c (φ k) 1) x a)‖ ^ 2 =
        ‖c (φ k) 1‖ ^ 2 := by
      simp_rw [hnorm_sq_eq]
      have hmul_a : ∀ a : Fin m,
          Integrable (fun p : Fin n → ℝ => galU (c (φ k) 1) p a * galU (c (φ k) 1) p a) μx :=
        fun a => (hu1_mem (φ k) a).integrable_mul (hu1_mem (φ k) a)
      rw [← integral_finsetSum Finset.univ fun a _ => hmul_a a]
      exact galU_l2_norm_sq (c (φ k) 1)
    have hsum_lim : ∑ a : Fin m, ‖u1LimLp a‖ ^ 2 =
        ∑ a : Fin m, ∫ x in torusCell n, u1Lim a x * u1Lim a x := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      rfl
    have hm_le : (m : ℝ) * ε' ≤ 2 * ε := by
      dsimp [ε']
      have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    have hen := hc_energy (φ k)
    have hc0_le := hc0_bd (φ k)
    dsimp [dSeq]
    linarith
  exact ⟨φ, uLim, dLim, bLim, u1Lim, hφ_mono,
    fun a => Lp.memLp (XLim (Sum.inl a)),
    fun a j => Lp.memLp (XLim (Sum.inr (Sum.inl (a, j)))),
    fun a j => Lp.memLp (XLim (Sum.inr (Sum.inr (a, j)))),
    fun a => Lp.memLp (u1LimLp a),
    fun k a => hu_mem (φ k) a,
    fun k a j => hd_mem (φ k) a j,
    fun k a j => hb_mem (φ k) a j,
    hu_weak, hd_weak, hb_weak, hu1_weak, hlimsup⟩

/-- Wrapper calling `galerkin_approx` and `galerkin_weak_extract_of_seq`. -/
private lemma galerkin_weak_extract {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam) (hF0 : fluxOf F 0 = 0)
    (v₀ : (Fin n → ℝ) → (Fin m → ℝ))
    (hv₀ : ∀ a : Fin m, MemLp (fun x => v₀ x a) 2 (volume.restrict (torusCell n))) :
    ∃ (c : ∀ N : ℕ, ℝ → GalSpace m n N)
      (φ : ℕ → ℕ)
      (uLim : Fin m → ((Fin n → ℝ) × ℝ) → ℝ)
      (dLim bLim : ((Fin n → ℝ) × ℝ) → Mat m n)
      (u1Lim : Fin m → (Fin n → ℝ) → ℝ),
      StrictMono φ ∧
      (∀ N (a : Fin m) (β : { β : BasisIdx n // β ∈ basisUpTo n N }),
        c N 0 (a, β) = ∫ x in torusCell n, v₀ x a * psi n β.1 x) ∧
      (∀ N (a : Fin m) (β : { β : BasisIdx n // β ∈ basisUpTo n N }) (η : ℝ → ℝ),
        ContDiff ℝ ∞ η →
        c N 1 (a, β) * η 1 - c N 0 (a, β) * η 0 -
          ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, galU (c N p.2) p.1 a * psi n β.1 p.1 * deriv η p.2 =
        - ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            fluxOf F (galDU (c N p.2) p.1) a j * partialX (psi n β.1) j p.1 * η p.2) ∧
      (∀ a, MemLp (uLim a) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a j, MemLp (fun p => dLim p a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a j, MemLp (fun p => bLim p a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a, MemLp (u1Lim a) 2 (volume.restrict (torusCell n))) ∧
      (∀ k a, MemLp (fun p => galU (c (φ k) p.2) p.1 a) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ k a j, MemLp (fun p => galDU (c (φ k) p.2) p.1 a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ k a j, MemLp (fun p => fluxOf F (galDU (c (φ k) p.2) p.1) a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a (y : ((Fin n → ℝ) × ℝ) → ℝ),
        MemLp y 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) →
        Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, galU (c (φ k) p.2) p.1 a * y p) atTop
          (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, uLim a p * y p))) ∧
      (∀ a j (y : ((Fin n → ℝ) × ℝ) → ℝ),
        MemLp y 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) →
        Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, galDU (c (φ k) p.2) p.1 a j * y p) atTop
          (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, dLim p a j * y p))) ∧
      (∀ a j (y : ((Fin n → ℝ) × ℝ) → ℝ),
        MemLp y 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) →
        Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, fluxOf F (galDU (c (φ k) p.2) p.1) a j * y p) atTop
          (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, bLim p a j * y p))) ∧
      (∀ a (β : BasisIdx n),
        Tendsto (fun k => ∫ x in torusCell n, galU (c (φ k) 1) x a * psi n β x) atTop
          (nhds (∫ x in torusCell n, u1Lim a x * psi n β x))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            frobInner (fluxOf F (galDU (c (φ k) p.2) p.1)) (galDU (c (φ k) p.2) p.1) ≤
          (1 / 2 : ℝ) * (∫ x in torusCell n, vecNormSq (v₀ x)) -
          (1 / 2 : ℝ) * (∑ a : Fin m, ∫ x in torusCell n, u1Lim a x * u1Lim a x) + ε) := by
  choose c hc0 hc_deriv hc0_bd hc_bd hc_energy hc_u_bd hc_du_bd hc_b_bd hc_ibp using
    fun N : ℕ => galerkin_approx hF hF0 v₀ hv₀ N
  obtain ⟨φ, uLim, dLim, bLim, u1Lim, hφ_mono, huLim, hdLim, hbLim, hu1Lim,
    hu_mem, hd_mem, hb_mem, hu_weak, hd_weak, hb_weak, hu1_weak, hlimsup⟩ :=
    galerkin_weak_extract_of_seq hF v₀ c hc_deriv hc0_bd hc_bd hc_energy hc_u_bd hc_du_bd hc_b_bd
  exact ⟨c, φ, uLim, dLim, bLim, u1Lim, hφ_mono, hc0, hc_ibp, huLim, hdLim, hbLim, hu1Lim,
    hu_mem, hd_mem, hb_mem, hu_weak, hd_weak, hb_weak, hu1_weak, hlimsup⟩

/-- Extract a jointly weakly convergent subsequence of Galerkin approximations `(u_N, Du_N, B_N, u_N(·, 1))`,
preserving the spatial weak gradient, modewise IBP identity, and energy limsup bound. -/
private lemma galerkin_weak_limit {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam) (hF0 : fluxOf F 0 = 0)
    (v₀ : (Fin n → ℝ) → (Fin m → ℝ))
    (hv₀ : ∀ a : Fin m, MemLp (fun x => v₀ x a) 2 (volume.restrict (torusCell n))) :
    ∃ (uLim : Fin m → ((Fin n → ℝ) × ℝ) → ℝ)
      (dLim bLim : ((Fin n → ℝ) × ℝ) → Mat m n)
      (u1Lim : Fin m → (Fin n → ℝ) → ℝ)
      (dSeq : ℕ → ((Fin n → ℝ) × ℝ) → Mat m n),
      (∀ a, MemLp (uLim a) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a j, MemLp (fun p => dLim p a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a j, MemLp (fun p => bLim p a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a, MemLp (u1Lim a) 2 (volume.restrict (torusCell n))) ∧
      (∀ k a j, MemLp (fun p => dSeq k p a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ k a j, MemLp (fun p => fluxOf F (dSeq k p) a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) ∧
      (∀ a j (y : ((Fin n → ℝ) × ℝ) → ℝ),
        MemLp y 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) →
        Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, dSeq k p a j * y p) atTop
          (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, dLim p a j * y p))) ∧
      (∀ a j (y : ((Fin n → ℝ) × ℝ) → ℝ),
        MemLp y 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) →
        Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, fluxOf F (dSeq k p) a j * y p) atTop
          (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, bLim p a j * y p))) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ a j (β : BasisIdx n),
        ∫ x in torusCell n, dLim (x, t) a j * psi n β x =
          -(∫ x in torusCell n, uLim a (x, t) * partialX (psi n β) j x)) ∧
      (∀ (a : Fin m) (β : BasisIdx n) (η : ℝ → ℝ), ContDiff ℝ ∞ η →
        (∫ x in torusCell n, u1Lim a x * psi n β x) * η 1 -
          (∫ x in torusCell n, v₀ x a * psi n β x) * η 0 -
          ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, uLim a p * psi n β p.1 * deriv η p.2 =
        - ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            bLim p a j * partialX (psi n β) j p.1 * η p.2) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobInner (fluxOf F (dSeq k p)) (dSeq k p) ≤
          (1 / 2 : ℝ) * (∫ x in torusCell n, vecNormSq (v₀ x)) -
          (1 / 2 : ℝ) * (∑ a : Fin m, ∫ x in torusCell n, u1Lim a x * u1Lim a x) + ε) := by
  let μx := volume.restrict (torusCell n)
  let μt := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μcyl := volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)
  have hprod_eq : μcyl = μx.prod μt := by
    dsimp [μcyl, μx, μt]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have : IsFiniteMeasure μt :=
    ⟨by dsimp [μt]; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨c, φ, uLim, dLim, bLim, u1Lim, hφ_mono, hc0, hc_ibp,
    huLim, hdLim, hbLim, hu1Lim, hu_mem, hd_mem, hb_mem,
    hu_weak, hd_weak, hb_weak, hu1_weak, hlimsup⟩ := galerkin_weak_extract hF hF0 v₀ hv₀
  let dSeq : ℕ → ((Fin n → ℝ) × ℝ) → Mat m n := fun k p => galDU (c (φ k) p.2) p.1
  -- Spatial weak gradient on basis via `h(t) = ∫ dLim * psi + ∫ uLim * ∂_j psi`
  have hgrad_basis : ∀ᵐ t ∂μt, ∀ a j (β : BasisIdx n),
      ∫ x in torusCell n, dLim (x, t) a j * psi n β x =
        -(∫ x in torusCell n, uLim a (x, t) * partialX (psi n β) j x) := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro β
    let h : ℝ → ℝ := fun t =>
      (∫ x in torusCell n, dLim (x, t) a j * psi n β x) +
      (∫ x in torusCell n, uLim a (x, t) * partialX (psi n β) j x)
    have hpsi_bd : ∀ x, |psi n β x| ≤ Real.sqrt 2 * normConst n := psi_bound n β
    have hdx_eq : partialX (psi n β) j = fun x => freqCoeff β j * psi n (flipIdx β) x :=
      funext (partialX_psi n β j)
    have hdx_cont : Continuous (partialX (psi n β) j) := by
      rw [hdx_eq]; exact continuous_const.mul (psi_contDiff n (flipIdx β)).continuous
    have hdx_bd : ∀ x, |partialX (psi n β) j x| ≤ |freqCoeff β j| * (Real.sqrt 2 * normConst n) := fun x => by
      rw [partialX_psi, abs_mul]
      exact mul_le_mul_of_nonneg_left (psi_bound n (flipIdx β) x) (abs_nonneg _)
    have hC1_nn : 0 ≤ Real.sqrt 2 * normConst n := by unfold normConst; positivity
    have hC2_nn : 0 ≤ |freqCoeff β j| * (Real.sqrt 2 * normConst n) :=
      mul_nonneg (abs_nonneg _) hC1_nn
    have hh_mem : MemLp h 2 μt :=
      (memLp_proj_time (hdLim a j)
          (psi_contDiff n β).continuous.aestronglyMeasurable hC1_nn hpsi_bd).add
        (memLp_proj_time (huLim a) hdx_cont.aestronglyMeasurable hC2_nn hdx_bd)
    let yD : (Fin n → ℝ) × ℝ → ℝ := fun p => psi n β p.1 * h p.2
    let yU : (Fin n → ℝ) × ℝ → ℝ := fun p => partialX (psi n β) j p.1 * h p.2
    have hyD_mem : MemLp yD 2 μcyl :=
      memLp_prod_of_bound_memLp (psi_contDiff n β).continuous.aestronglyMeasurable hC1_nn hpsi_bd hh_mem
    have hyU_mem : MemLp yU 2 μcyl :=
      memLp_prod_of_bound_memLp hdx_cont.aestronglyMeasurable hC2_nn hdx_bd hh_mem
    have hzero_k : ∀ k,
        (∫ p, dSeq k p a j * yD p ∂μcyl) + (∫ p, galU (c (φ k) p.2) p.1 a * yU p ∂μcyl) = 0 := by
      intro k
      have hiD : Integrable (fun p => dSeq k p a j * yD p) (μx.prod μt) := by
        rw [← hprod_eq]; exact (hd_mem k a j).integrable_mul hyD_mem
      have hiU : Integrable (fun p => galU (c (φ k) p.2) p.1 a * yU p) (μx.prod μt) := by
        rw [← hprod_eq]; exact (hu_mem k a).integrable_mul hyU_mem
      rw [hprod_eq, integral_prod_symm _ hiD, integral_prod_symm _ hiU,
        ← integral_add hiD.integral_prod_right hiU.integral_prod_right]
      apply integral_eq_zero_of_ae
      refine Eventually.of_forall fun t => ?_
      change (∫ x in torusCell n, galDU (c (φ k) t) x a j * (psi n β x * h t)) +
        (∫ x in torusCell n, galU (c (φ k) t) x a * (partialX (psi n β) j x * h t)) = 0
      have hre1 : (fun x => galDU (c (φ k) t) x a j * (psi n β x * h t)) =
          fun x => (galDU (c (φ k) t) x a j * psi n β x) * h t := funext fun x => by ring
      have hre2 : (fun x => galU (c (φ k) t) x a * (partialX (psi n β) j x * h t)) =
          fun x => (galU (c (φ k) t) x a * partialX (psi n β) j x) * h t := funext fun x => by ring
      rw [hre1, hre2, integral_mul_const, integral_mul_const]
      have hgal_eq : ∀ x, galDU (c (φ k) t) x a j = partialX (fun y => galU (c (φ k) t) y a) j x := by
        intro x
        unfold galDU galU partialX
        have hsum_fd : HasFDerivAt
            (fun y => ∑ γ : { γ : BasisIdx n // γ ∈ basisUpTo n (φ k) },
              c (φ k) t (a, γ) * psi n γ.1 y)
            (∑ γ : { γ : BasisIdx n // γ ∈ basisUpTo n (φ k) },
              c (φ k) t (a, γ) • fderiv ℝ (psi n γ.1) x) x :=
          HasFDerivAt.fun_sum fun γ _ =>
            ((psi_contDiff n γ.1).differentiable (by decide) x).hasFDerivAt.const_mul _
        have hclm_sum : ∀ (s : Finset { γ : BasisIdx n // γ ∈ basisUpTo n (φ k) })
            (L : { γ : BasisIdx n // γ ∈ basisUpTo n (φ k) } → (Fin n → ℝ) →L[ℝ] ℝ)
            (v : Fin n → ℝ), (∑ γ ∈ s, L γ) v = ∑ γ ∈ s, L γ v := by
          intro s L v
          induction s using Finset.induction_on with
          | empty => simp
          | @insert γ s hγ ih => simp [Finset.sum_insert hγ, ih]
        rw [hsum_fd.fderiv, hclm_sum]
        refine Finset.sum_congr rfl fun γ _ => rfl
      have hgal_sm : ContDiff ℝ ∞ (fun y => galU (c (φ k) t) y a) :=
        ContDiff.sum fun γ _ => contDiff_const.mul (psi_contDiff n γ.1)
      have hgal_per : IsPeriodic2Pi n (fun y => galU (c (φ k) t) y a) := fun x l => by
        unfold galU
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [psi_periodic n γ.1 x l]
      simp_rw [hgal_eq]
      rw [torusCell_ibp j hgal_sm hgal_per (psi_contDiff n β) (psi_periodic n β)]
      ring
    have hlim_zero : (∫ p, dLim p a j * yD p ∂μcyl) + (∫ p, uLim a p * yU p ∂μcyl) = 0 := by
      have hadd := (hd_weak a j yD hyD_mem).add (hu_weak a yU hyU_mem)
      have hzero_lim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
          (nhds ((∫ p, dLim p a j * yD p ∂μcyl) + (∫ p, uLim a p * yU p ∂μcyl))) :=
        hadd.congr (fun k => hzero_k k)
      exact tendsto_nhds_unique hzero_lim tendsto_const_nhds
    have hiD_lim : Integrable (fun p => dLim p a j * yD p) (μx.prod μt) := by
      rw [← hprod_eq]; exact (hdLim a j).integrable_mul hyD_mem
    have hiU_lim : Integrable (fun p => uLim a p * yU p) (μx.prod μt) := by
      rw [← hprod_eq]; exact (huLim a).integrable_mul hyU_mem
    rw [hprod_eq, integral_prod_symm _ hiD_lim, integral_prod_symm _ hiU_lim,
      ← integral_add hiD_lim.integral_prod_right hiU_lim.integral_prod_right] at hlim_zero
    have hsq_zero : ∫ t, h t * h t ∂μt = 0 := by
      rw [← hlim_zero]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      have hre1 : (fun x => dLim (x, t) a j * (psi n β x * h t)) =
          fun x => (dLim (x, t) a j * psi n β x) * h t := funext fun x => by ring
      have hre2 : (fun x => uLim a (x, t) * (partialX (psi n β) j x * h t)) =
          fun x => (uLim a (x, t) * partialX (psi n β) j x) * h t := funext fun x => by ring
      change h t * h t = (∫ x in torusCell n, dLim (x, t) a j * (psi n β x * h t)) +
        (∫ x in torusCell n, uLim a (x, t) * (partialX (psi n β) j x * h t))
      rw [hre1, hre2, integral_mul_const, integral_mul_const]
      dsimp [h]; ring
    have hae_sq : (fun t => h t * h t) =ᵐ[μt] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t => mul_self_nonneg (h t))
        (hh_mem.integrable_mul hh_mem)).mp hsq_zero
    filter_upwards [hae_sq] with t ht
    have h0 : h t = 0 := mul_self_eq_zero.mp ht
    dsimp [h] at h0; linarith
  -- Modewise IBP in the limit
  have hmode_ibp : ∀ (a : Fin m) (β : BasisIdx n) (η : ℝ → ℝ), ContDiff ℝ ∞ η →
      (∫ x in torusCell n, u1Lim a x * psi n β x) * η 1 -
        (∫ x in torusCell n, v₀ x a * psi n β x) * η 0 -
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, uLim a p * psi n β p.1 * deriv η p.2 =
      - ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          bLim p a j * partialX (psi n β) j p.1 * η p.2 := by
    intro a β η hη
    have hdη_cont : Continuous (deriv η) := hη.continuous_deriv (by decide)
    have hη_mem : MemLp η 2 μt := by
      obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
        hη.continuous.continuousOn
      exact MemLp.of_bound hη.continuous.aestronglyMeasurable C
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Set.Ioo_subset_Icc_self ht))
    have hdη_mem : MemLp (deriv η) 2 μt := by
      obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
        hdη_cont.continuousOn
      exact MemLp.of_bound hdη_cont.aestronglyMeasurable C
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Set.Ioo_subset_Icc_self ht))
    have hC1_nn : 0 ≤ Real.sqrt 2 * normConst n := by unfold normConst; positivity
    have hyU_mem : MemLp (fun p : (Fin n → ℝ) × ℝ => psi n β p.1 * deriv η p.2) 2 μcyl :=
      memLp_prod_of_bound_memLp (psi_contDiff n β).continuous.aestronglyMeasurable hC1_nn
        (psi_bound n β) hdη_mem
    have hyB_mem : ∀ j : Fin n,
        MemLp (fun p : (Fin n → ℝ) × ℝ => partialX (psi n β) j p.1 * η p.2) 2 μcyl := fun j => by
      have hdx_eq : partialX (psi n β) j = fun x => freqCoeff β j * psi n (flipIdx β) x :=
        funext (partialX_psi n β j)
      have hdx_cont : Continuous (partialX (psi n β) j) := by
        rw [hdx_eq]; exact continuous_const.mul (psi_contDiff n (flipIdx β)).continuous
      exact memLp_prod_of_bound_memLp hdx_cont.aestronglyMeasurable
        (mul_nonneg (abs_nonneg _) hC1_nn)
        (fun x => by rw [partialX_psi, abs_mul]; exact mul_le_mul_of_nonneg_left (psi_bound n (flipIdx β) x) (abs_nonneg _))
        hη_mem
    have hL_lim : Tendsto (fun k =>
        (∫ x in torusCell n, galU (c (φ k) 1) x a * psi n β x) * η 1 -
          (∫ x in torusCell n, v₀ x a * psi n β x) * η 0 -
          ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            galU (c (φ k) p.2) p.1 a * (psi n β p.1 * deriv η p.2)) atTop
        (nhds ((∫ x in torusCell n, u1Lim a x * psi n β x) * η 1 -
          (∫ x in torusCell n, v₀ x a * psi n β x) * η 0 -
          ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            uLim a p * (psi n β p.1 * deriv η p.2))) :=
      (((hu1_weak a β).mul_const (η 1)).sub tendsto_const_nhds).sub (hu_weak a _ hyU_mem)
    have hR_lim : Tendsto (fun k =>
        - ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            fluxOf F (dSeq k p) a j * (partialX (psi n β) j p.1 * η p.2)) atTop
        (nhds (- ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            bLim p a j * (partialX (psi n β) j p.1 * η p.2))) :=
      (tendsto_finsetSum _ fun j _ => hb_weak a j _ (hyB_mem j)).neg
    have hev_eq : ∀ᶠ k in atTop,
        (∫ x in torusCell n, galU (c (φ k) 1) x a * psi n β x) * η 1 -
          (∫ x in torusCell n, v₀ x a * psi n β x) * η 0 -
          ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            galU (c (φ k) p.2) p.1 a * (psi n β p.1 * deriv η p.2) =
        - ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            fluxOf F (dSeq k p) a j * (partialX (psi n β) j p.1 * η p.2) := by
      rw [eventually_atTop]
      refine ⟨maxFreq β, fun k hk => ?_⟩
      have hβ_mem : β ∈ basisUpTo n (φ k) :=
        (mem_basisUpTo_iff β).mpr (hk.trans (hφ_mono.id_le k))
      let β' : { γ : BasisIdx n // γ ∈ basisUpTo n (φ k) } := ⟨β, hβ_mem⟩
      have hibp_k := hc_ibp (φ k) a β' η hη
      have hc1_eq : c (φ k) 1 (a, β') = ∫ x in torusCell n, galU (c (φ k) 1) x a * psi n β x :=
        (galU_coeff (c (φ k) 1) a β').symm
      have hc0_eq : c (φ k) 0 (a, β') = ∫ x in torusCell n, v₀ x a * psi n β x :=
        hc0 (φ k) a β'
      rw [hc1_eq, hc0_eq] at hibp_k
      simpa only [mul_assoc] using hibp_k
    have heq := tendsto_nhds_unique (hL_lim.congr' hev_eq) hR_lim
    simpa only [mul_assoc] using heq
  exact ⟨uLim, dLim, bLim, u1Lim, dSeq, huLim, hdLim, hbLim, hu1Lim,
    hd_mem, hb_mem, hd_weak, hb_weak, hgrad_basis, hmode_ibp, hlimsup⟩

/-! ## 5. Modewise Continuous Primitive, Exact Energy Identity, and Distributional PDE -/

/-- Differentiation under the spatial integral on `torusCell n` for a smooth function `φ`
against `psi n β`, proved directly from the mean value theorem and uniform continuity. -/
private lemma hasDerivAt_integral_torusCell_psi {m n : ℕ}
    {φ : (Fin n → ℝ) × ℝ → (Fin m → ℝ)} (hφ : ContDiff ℝ ∞ φ)
    (a : Fin m) (β : BasisIdx n) (t : ℝ) :
    HasDerivAt
      (fun s => ∫ x in torusCell n, φ (x, s) a * psi n β x)
      (∫ x in torusCell n, deriv (fun r => φ (x, r) a) t * psi n β x) t := by
  have hφa : ContDiff ℝ ∞ (fun p => φ p a) := contDiff_pi.mp hφ a
  let dtφ : (Fin n → ℝ) × ℝ → ℝ := fun p => deriv (fun r => φ (p.1, r) a) p.2
  have hdtφ_eq : ∀ x s, dtφ (x, s) = fderiv ℝ (fun p => φ p a) (x, s) (0, 1) := fun x s => by
    dsimp [dtφ]
    have hcomp : HasDerivAt (fun r : ℝ => φ (x, r) a)
        (fderiv ℝ (fun p => φ p a) (x, s) (0, 1)) s := by
      have hfd := (hφa.differentiable (by decide) (x, s)).hasFDerivAt
      have hpath : HasDerivAt (fun r : ℝ => (x, r)) ((0 : Fin n → ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
      exact hfd.comp_hasDerivAt s hpath
    exact hcomp.deriv
  have hdtφ_cont : Continuous dtφ := by
    have heq : dtφ = fun p => fderiv ℝ (fun q => φ q a) p (0, 1) := funext fun ⟨x, s⟩ => hdtφ_eq x s
    rw [heq]
    exact (hφa.continuous_fderiv (by decide)).clm_apply continuous_const
  have hcompact_cell : IsCompact (closure (torusCell n)) := by
    have hsub : torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
      fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))
  have hK_comp : IsCompact (closure (torusCell n) ×ˢ Set.Icc (t - 1) (t + 1)) :=
    hcompact_cell.prod isCompact_Icc
  have hunif := hK_comp.uniformContinuousOn_of_continuous hdtφ_cont.continuousOn
  have hint_φ : ∀ s, IntegrableOn (fun x => φ (x, s) a * psi n β x) (torusCell n) volume := fun s => by
    have hc : Continuous (fun x => φ (x, s) a * psi n β x) :=
      (((continuous_apply a).comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))).mul
        (psi_contDiff n β).continuous)
    exact (hc.continuousOn.integrableOn_compact hcompact_cell).mono_set subset_closure
  have hint_dt : IntegrableOn (fun x => dtφ (x, t) * psi n β x) (torusCell n) volume := by
    have hc : Continuous (fun x => dtφ (x, t) * psi n β x) :=
      (hdtφ_cont.comp (continuous_id.prodMk continuous_const)).mul (psi_contDiff n β).continuous
    exact (hc.continuousOn.integrableOn_compact hcompact_cell).mono_set subset_closure
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set Cψ : ℝ := Real.sqrt 2 * normConst n
  have hCψ_nn : 0 ≤ Cψ := by dsimp [Cψ]; unfold normConst; positivity
  have hV_pos : 0 < volCell n := volCell_pos n
  set η : ℝ := ε / (volCell n * Cψ + 1)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hunif η hη_pos
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun s hs_ne hs_dist => ?_⟩
  have hne : s ≠ t := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hs_ne
  have hst_lt1 : |s - t| < 1 := by
    rw [Real.dist_eq] at hs_dist
    exact lt_of_lt_of_le hs_dist (min_le_right _ _)
  have hst_ltδ : |s - t| < δ₀ := by
    rw [Real.dist_eq] at hs_dist
    exact lt_of_lt_of_le hs_dist (min_le_left _ _)
  rw [Real.dist_eq, slope_def_field]
  have hsub_int :
      ((∫ x in torusCell n, φ (x, s) a * psi n β x) -
        ∫ x in torusCell n, φ (x, t) a * psi n β x) / (s - t) -
      ∫ x in torusCell n, dtφ (x, t) * psi n β x =
      ∫ x in torusCell n, (((φ (x, s) a - φ (x, t) a) / (s - t)) - dtφ (x, t)) * psi n β x := by
    have hsub_i : IntegrableOn
        (fun x => (φ (x, s) a * psi n β x - φ (x, t) a * psi n β x) / (s - t))
        (torusCell n) volume := ((hint_φ s).sub (hint_φ t)).div_const (s - t)
    rw [← integral_sub (hint_φ s) (hint_φ t), ← integral_div, ← integral_sub hsub_i hint_dt]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  rw [hsub_int]
  have hpw_bd : ∀ x ∈ torusCell n,
      |(((φ (x, s) a - φ (x, t) a) / (s - t)) - dtφ (x, t)) * psi n β x| ≤ η * Cψ := by
    intro x hx
    have hdiff_line : ∀ r : ℝ, HasDerivAt (fun u => φ (x, u) a) (dtφ (x, r)) r := fun r => by
      have hfd := (hφa.differentiable (by decide) (x, r)).hasFDerivAt
      have hpath : HasDerivAt (fun u : ℝ => (x, u)) ((0 : Fin n → ℝ), (1 : ℝ)) r :=
        (hasDerivAt_const r x).prodMk (hasDerivAt_id r)
      rw [hdtφ_eq]
      exact hfd.comp_hasDerivAt r hpath
    have hcont_line : Continuous (fun u => φ (x, u) a) :=
      (continuous_apply a).comp (hφ.continuous.comp (continuous_const.prodMk continuous_id))
    have hmvt : ∃ ξ : ℝ, |ξ - t| < δ₀ ∧ ξ ∈ Set.Icc (t - 1) (t + 1) ∧
        (φ (x, s) a - φ (x, t) a) / (s - t) = dtφ (x, ξ) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u => φ (x, u) a)
          (fun r => dtφ (x, r)) hlt hcont_line.continuousOn
          (fun r _ => hdiff_line r)
        have hξ_dist : |ξ - t| < |s - t| := by
          rw [abs_of_neg (by linarith [hξ_mem.2]), abs_of_neg (by linarith)]
          linarith [hξ_mem.1]
        have hξ_icc : ξ ∈ Set.Icc (t - 1) (t + 1) := by
          have hs_ge : t - 1 < s := by linarith [(abs_lt.mp hst_lt1).1]
          exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
        refine ⟨ξ, hξ_dist.trans hst_ltδ, hξ_icc, ?_⟩
        have hflip : (φ (x, s) a - φ (x, t) a) / (s - t) = (φ (x, t) a - φ (x, s) a) / (t - s) := by
          have h1 : s - t ≠ 0 := sub_ne_zero.mpr hne
          have h2 : t - s ≠ 0 := sub_ne_zero.mpr hne.symm
          field_simp [h1, h2]; ring
        rw [hflip, hξ_eq]
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u => φ (x, u) a)
          (fun r => dtφ (x, r)) hgt hcont_line.continuousOn
          (fun r _ => hdiff_line r)
        have hξ_dist : |ξ - t| < |s - t| := by
          rw [abs_of_pos (by linarith [hξ_mem.1]), abs_of_pos (by linarith)]
          linarith [hξ_mem.2]
        have hξ_icc : ξ ∈ Set.Icc (t - 1) (t + 1) := by
          have hs_le : s < t + 1 := by linarith [(abs_lt.mp hst_lt1).2]
          exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
        exact ⟨ξ, hξ_dist.trans hst_ltδ, hξ_icc, hξ_eq.symm⟩
    obtain ⟨ξ, hξ_δ, hξ_icc, hξ_eq⟩ := hmvt
    rw [hξ_eq, abs_mul]
    have hdt_lt : |dtφ (x, ξ) - dtφ (x, t)| < η := by
      have h1 : (x, ξ) ∈ closure (torusCell n) ×ˢ Set.Icc (t - 1) (t + 1) :=
        ⟨subset_closure hx, hξ_icc⟩
      have h2 : (x, t) ∈ closure (torusCell n) ×ˢ Set.Icc (t - 1) (t + 1) :=
        ⟨subset_closure hx, by linarith, by linarith⟩
      have hdist : dist (x, ξ) (x, t) < δ₀ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        exact hξ_δ
      simpa [Real.dist_eq] using hδ₀ (x, ξ) h1 (x, t) h2 hdist
    exact mul_le_mul hdt_lt.le (psi_bound n β x) (abs_nonneg _) hη_pos.le
  have hint_diff : IntegrableOn
      (fun x => (((φ (x, s) a - φ (x, t) a) / (s - t)) - dtφ (x, t)) * psi n β x)
      (torusCell n) volume := by
    have heq : (fun x => (((φ (x, s) a - φ (x, t) a) / (s - t)) - dtφ (x, t)) * psi n β x) =
        fun x => (φ (x, s) a * psi n β x - φ (x, t) a * psi n β x) / (s - t) -
          dtφ (x, t) * psi n β x := funext fun x => by ring
    rw [heq]
    exact (((hint_φ s).sub (hint_φ t)).div_const (s - t)).sub hint_dt
  have hmeas_cell : MeasurableSet (torusCell n) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hint_const : IntegrableOn (fun _ : Fin n → ℝ => η * Cψ) (torusCell n) volume :=
    integrableOn_const (hs := (torusCell_volume_lt_top n).ne)
  calc |∫ x in torusCell n, (((φ (x, s) a - φ (x, t) a) / (s - t)) - dtφ (x, t)) * psi n β x|
      ≤ ∫ x in torusCell n, |(((φ (x, s) a - φ (x, t) a) / (s - t)) - dtφ (x, t)) * psi n β x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _x in torusCell n, η * Cψ :=
        integral_mono_ae hint_diff.abs hint_const
          ((ae_restrict_mem hmeas_cell).mono hpw_bd)
    _ = volCell n * (η * Cψ) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, torusCell_volume_real]
    _ < ε := by
        dsimp [η]
        have hden : (0 : ℝ) < volCell n * Cψ + 1 := by positivity
        have hmul : volCell n * (ε / (volCell n * Cψ + 1) * Cψ) =
            ε * (volCell n * Cψ / (volCell n * Cψ + 1)) := by ring
        rw [hmul]
        have hfrac : volCell n * Cψ / (volCell n * Cψ + 1) < 1 := by
          rw [div_lt_one hden]; linarith
        nlinarith

set_option maxHeartbeats 800000 in
/-- From the limit spatial weak gradient and modewise IBP, construct the continuous mode
primitives `coeff a β t` and `L²`-valued curves `vSliceLp a : [0, 1] → L²(torusCell n)`,
and prove the exact Hilbert-triple energy identity and full distributional PDE. -/
private lemma modewise_primitive_and_energy {m n : ℕ}
    {v₀ : (Fin n → ℝ) → (Fin m → ℝ)}
    (hv₀ : ∀ a : Fin m, MemLp (fun x => v₀ x a) 2 (volume.restrict (torusCell n)))
    {uLim : Fin m → ((Fin n → ℝ) × ℝ) → ℝ}
    {dLim bLim : ((Fin n → ℝ) × ℝ) → Mat m n}
    {u1Lim : Fin m → (Fin n → ℝ) → ℝ}
    (huLim : ∀ a, MemLp (uLim a) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
    (hdLim : ∀ a j, MemLp (fun p => dLim p a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
    (hbLim : ∀ a j, MemLp (fun p => bLim p a j) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
    (hu1Lim : ∀ a, MemLp (u1Lim a) 2 (volume.restrict (torusCell n)))
    (hgrad_basis : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ a j (β : BasisIdx n),
      ∫ x in torusCell n, dLim (x, t) a j * psi n β x =
        -(∫ x in torusCell n, uLim a (x, t) * partialX (psi n β) j x))
    (hmode_ibp : ∀ (a : Fin m) (β : BasisIdx n) (η : ℝ → ℝ), ContDiff ℝ ∞ η →
      (∫ x in torusCell n, u1Lim a x * psi n β x) * η 1 -
        (∫ x in torusCell n, v₀ x a * psi n β x) * η 0 -
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, uLim a p * psi n β p.1 * deriv η p.2 =
      - ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          bLim p a j * partialX (psi n β) j p.1 * η p.2) :
    ∃ (coeff : Fin m → BasisIdx n → ℝ → ℝ)
      (vSliceLp : Fin m → ℝ → Lp ℝ 2 (volume.restrict (torusCell n))),
      (∀ a β, (fun t => ∫ x in torusCell n, uLim a (x, t) * psi n β x)
        =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] coeff a β) ∧
      (∀ a t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ β, ⟪vSliceLp a t, psiLp n β⟫_ℝ = coeff a β t) ∧
      (∀ a, vSliceLp a 0 = (hv₀ a).toLp (fun x => v₀ x a)) ∧
      (∀ a, ContinuousOn (vSliceLp a) (Set.Icc (0 : ℝ) 1)) ∧
      ((1 / 2 : ℝ) * (∑ a : Fin m, ∫ x in torusCell n, u1Lim a x * u1Lim a x) -
        (1 / 2 : ℝ) * (∫ x in torusCell n, vecNormSq (v₀ x)) =
        - ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobInner (bLim p) (dLim p)) ∧
      (∀ (φ : (Fin n → ℝ) × ℝ → (Fin m → ℝ)),
        ContDiff ℝ ∞ φ →
        (∀ t : ℝ, IsPeriodic2Pi n (fun x => φ (x, t))) →
        (∃ a₀ b₀ : ℝ, 0 < a₀ ∧ a₀ ≤ b₀ ∧ b₀ < 1 ∧ ∀ x t, t ∉ Set.Icc a₀ b₀ → φ (x, t) = 0) →
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          vecInner (fun a => uLim a p) (deriv (fun s => φ (p.1, s)) p.2) =
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          frobInner (bLim p) (spatialGradAt (fun x => φ (x, p.2)) p.1)) := by
  let μx := volume.restrict (torusCell n)
  let μt := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μcyl := volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)
  have hprod_eq : μcyl = μx.prod μt := by
    dsimp [μcyl, μx, μt]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have : IsFiniteMeasure μx :=
    ⟨by dsimp [μx]; rw [Measure.restrict_apply_univ]; exact torusCell_volume_lt_top n⟩
  have : IsFiniteMeasure μt :=
    ⟨by dsimp [μt]; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μcyl := ⟨by
    dsimp [μcyl]; rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top⟩
  have hC1_nn : 0 ≤ Real.sqrt 2 * normConst n := by unfold normConst; positivity
  let c0 : Fin m → BasisIdx n → ℝ := fun a β => ∫ x in torusCell n, v₀ x a * psi n β x
  let c1 : Fin m → BasisIdx n → ℝ := fun a β => ∫ x in torusCell n, u1Lim a x * psi n β x
  let uHat : Fin m → BasisIdx n → ℝ → ℝ := fun a β t => ∫ x in torusCell n, uLim a (x, t) * psi n β x
  let dHat : Fin m → Fin n → BasisIdx n → ℝ → ℝ :=
    fun a j β t => ∫ x in torusCell n, dLim (x, t) a j * psi n β x
  let bHat : Fin m → Fin n → BasisIdx n → ℝ → ℝ :=
    fun a j β t => ∫ x in torusCell n, bLim (x, t) a j * psi n β x
  let g : Fin m → BasisIdx n → ℝ → ℝ := fun a β t =>
    - ∑ j : Fin n, ∫ x in torusCell n, bLim (x, t) a j * partialX (psi n β) j x
  let coeff : Fin m → BasisIdx n → ℝ → ℝ := fun a β t =>
    c0 a β + ∫ s in Set.Ioo (0 : ℝ) t, g a β s
  have huHat_mem : ∀ a β, MemLp (uHat a β) 2 μt := fun a β =>
    memLp_proj_time (huLim a) (psi_contDiff n β).continuous.aestronglyMeasurable hC1_nn (psi_bound n β)
  have hdHat_mem : ∀ a j β, MemLp (dHat a j β) 2 μt := fun a j β =>
    memLp_proj_time (hdLim a j) (psi_contDiff n β).continuous.aestronglyMeasurable hC1_nn (psi_bound n β)
  have hbHat_mem : ∀ a j β, MemLp (bHat a j β) 2 μt := fun a j β =>
    memLp_proj_time (hbLim a j) (psi_contDiff n β).continuous.aestronglyMeasurable hC1_nn (psi_bound n β)
  have hg_eq_bHat : ∀ a β t, g a β t = - ∑ j : Fin n, freqCoeff β j * bHat a j (flipIdx β) t := by
    intro a β t
    dsimp [g, bHat]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [partialX_psi]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hg_mem : ∀ a β, MemLp (g a β) 2 μt := fun a β => by
    have heq : g a β = fun t => - ∑ j : Fin n, freqCoeff β j * bHat a j (flipIdx β) t :=
      funext (hg_eq_bHat a β)
    rw [heq]
    have hsum_mem : ∀ s : Finset (Fin n),
        MemLp (fun t => ∑ j ∈ s, freqCoeff β j * bHat a j (flipIdx β) t) 2 μt := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (MemLp.zero : MemLp (fun _ : ℝ => (0 : ℝ)) 2 μt)
      | @insert j s hj ih =>
        have h1 : (fun t => ∑ l ∈ insert j s, freqCoeff β l * bHat a l (flipIdx β) t) =
            fun t => freqCoeff β j * bHat a j (flipIdx β) t +
              ∑ l ∈ s, freqCoeff β l * bHat a l (flipIdx β) t :=
          funext fun t => Finset.sum_insert hj
        rw [h1]
        exact ((hbHat_mem a j (flipIdx β)).const_mul _).add ih
    exact (hsum_mem Finset.univ).neg
  have hg_int : ∀ a β, IntegrableOn (g a β) (Set.Ioo (0 : ℝ) 1) volume :=
    fun a β => (hg_mem a β).integrable one_le_two
  -- Rewrite modewise IBP in 1D form on `(0, 1)`
  have hmode_1d : ∀ (a : Fin m) (β : BasisIdx n) (η : ℝ → ℝ), ContDiff ℝ ∞ η →
      c1 a β * η 1 - c0 a β * η 0 - ∫ t in Set.Ioo (0 : ℝ) 1, uHat a β t * deriv η t =
      ∫ t in Set.Ioo (0 : ℝ) 1, g a β t * η t := by
    intro a β η hη
    have hibp := hmode_ibp a β η hη
    have hdη_cont : Continuous (deriv η) := hη.continuous_deriv (by decide)
    have hη_mem : MemLp η 2 μt := by
      obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
        hη.continuous.continuousOn
      exact MemLp.of_bound hη.continuous.aestronglyMeasurable C
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Set.Ioo_subset_Icc_self ht))
    have hdη_mem : MemLp (deriv η) 2 μt := by
      obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
        hdη_cont.continuousOn
      exact MemLp.of_bound hdη_cont.aestronglyMeasurable C
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Set.Ioo_subset_Icc_self ht))
    have hL_fub : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, uLim a p * psi n β p.1 * deriv η p.2 =
        ∫ t in Set.Ioo (0 : ℝ) 1, uHat a β t * deriv η t := by
      have hi : Integrable (fun p : (Fin n → ℝ) × ℝ => uLim a p * (psi n β p.1 * deriv η p.2))
          (μx.prod μt) := by
        rw [← hprod_eq]
        exact (huLim a).integrable_mul
          (memLp_prod_of_bound_memLp (psi_contDiff n β).continuous.aestronglyMeasurable hC1_nn
            (psi_bound n β) hdη_mem)
      have hi' : Integrable (fun p : (Fin n → ℝ) × ℝ => uLim a p * psi n β p.1 * deriv η p.2)
          (μx.prod μt) := hi.congr (Eventually.of_forall fun p => by ring)
      change ∫ p, uLim a p * psi n β p.1 * deriv η p.2 ∂μcyl = _
      rw [hprod_eq, integral_prod_symm _ hi']
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change ∫ x in torusCell n, uLim a (x, t) * psi n β x * deriv η t = _
      rw [integral_mul_const]
    have hR_fub : - ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          bLim p a j * partialX (psi n β) j p.1 * η p.2 =
        ∫ t in Set.Ioo (0 : ℝ) 1, g a β t * η t := by
      have hterm : ∀ j : Fin n,
          ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, bLim p a j * partialX (psi n β) j p.1 * η p.2 =
          ∫ t in Set.Ioo (0 : ℝ) 1,
            (∫ x in torusCell n, bLim (x, t) a j * partialX (psi n β) j x) * η t := fun j => by
        have hdx_eq : partialX (psi n β) j = fun x => freqCoeff β j * psi n (flipIdx β) x :=
          funext (partialX_psi n β j)
        have hdx_cont : Continuous (partialX (psi n β) j) := by
          rw [hdx_eq]; exact continuous_const.mul (psi_contDiff n (flipIdx β)).continuous
        have hi : Integrable (fun p : (Fin n → ℝ) × ℝ =>
            bLim p a j * (partialX (psi n β) j p.1 * η p.2)) (μx.prod μt) := by
          rw [← hprod_eq]
          exact (hbLim a j).integrable_mul
            (memLp_prod_of_bound_memLp hdx_cont.aestronglyMeasurable
              (mul_nonneg (abs_nonneg _) hC1_nn)
              (fun x => by rw [partialX_psi, abs_mul]; exact mul_le_mul_of_nonneg_left (psi_bound n (flipIdx β) x) (abs_nonneg _))
              hη_mem)
        have hi' : Integrable (fun p : (Fin n → ℝ) × ℝ =>
            bLim p a j * partialX (psi n β) j p.1 * η p.2) (μx.prod μt) :=
          hi.congr (Eventually.of_forall fun p => by ring)
        change ∫ p, bLim p a j * partialX (psi n β) j p.1 * η p.2 ∂μcyl = _
        rw [hprod_eq, integral_prod_symm _ hi']
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        change ∫ x in torusCell n, bLim (x, t) a j * partialX (psi n β) j x * η t = _
        rw [integral_mul_const]
      simp_rw [hterm]
      have hint_j : ∀ j : Fin n, IntegrableOn
          (fun t => (∫ x in torusCell n, bLim (x, t) a j * partialX (psi n β) j x) * η t)
          (Set.Ioo (0 : ℝ) 1) volume := fun j => by
        have heq : (fun t => (∫ x in torusCell n, bLim (x, t) a j * partialX (psi n β) j x) * η t) =
            fun t => (freqCoeff β j * bHat a j (flipIdx β) t) * η t := by
          funext t; simp_rw [partialX_psi]
          have h1 : (∫ x in torusCell n, bLim (x, t) a j * (freqCoeff β j * psi n (flipIdx β) x)) =
              freqCoeff β j * bHat a j (flipIdx β) t := by
            rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
          rw [h1]
        rw [heq]
        exact ((hbHat_mem a j (flipIdx β)).const_mul _).integrable_mul hη_mem
      rw [← integral_finsetSum Finset.univ fun j _ => hint_j j, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only [g]
      rw [neg_mul, Finset.sum_mul]
    rw [hL_fub, hR_fub] at hibp
    exact hibp
  -- Step 1: `coeff a β 1 = c1 a β` (plug `η ≡ 1`)
  have hcoeff1 : ∀ a β, coeff a β 1 = c1 a β := fun a β => by
    have h1 := hmode_1d a β (fun _ => (1 : ℝ)) contDiff_const
    simp only [deriv_const', mul_zero, integral_zero, mul_one, sub_zero] at h1
    dsimp [coeff]; linarith
  -- Step 2: Uniform continuity of `coeff a β` on `Icc 0 1` (via AM-GM!)
  have hcoeff_cont : ∀ a β, ContinuousOn (coeff a β) (Set.Icc (0 : ℝ) 1) := by
    intro a β
    have hg2_int : IntegrableOn (fun s => g a β s * g a β s) (Set.Ioo (0 : ℝ) 1) volume :=
      (hg_mem a β).integrable_mul (hg_mem a β)
    have hG2_nn : 0 ≤ ∫ s in Set.Ioo (0 : ℝ) 1, g a β s * g a β s :=
      integral_nonneg fun s => mul_self_nonneg _
    have hdiff_bd : ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        ∀ K : ℝ, 0 < K →
          |coeff a β t - coeff a β s| ≤
            (1 / (2 * K)) * (∫ r in Set.Ioo (0 : ℝ) 1, g a β r * g a β r) + (K / 2) * |t - s| := by
      have hord : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ K : ℝ, 0 < K →
          |coeff a β t - coeff a β s| ≤
            (1 / (2 * K)) * (∫ r in Set.Ioo (0 : ℝ) 1, g a β r * g a β r) + (K / 2) * (t - s) := by
        intro s t hs hst ht K hK
        have hsub_eq : coeff a β t - coeff a β s = ∫ r in Set.Ioc s t, g a β r := by
          dsimp [coeff]
          rw [add_sub_add_left_eq_sub, setIntegral_congr_set Ioo_ae_eq_Ioc,
            setIntegral_congr_set Ioo_ae_eq_Ioc]
          have hunion : Set.Ioc (0 : ℝ) s ∪ Set.Ioc s t = Set.Ioc (0 : ℝ) t :=
            Set.Ioc_union_Ioc_eq_Ioc hs hst
          have hdisj : Disjoint (Set.Ioc (0 : ℝ) s) (Set.Ioc s t) := by
            rw [Set.disjoint_left]; intro r hr1 hr2; linarith [hr1.2, hr2.1]
          have hi1 : IntegrableOn (g a β) (Set.Ioc (0 : ℝ) s) volume :=
            ((hg_int a β).congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Set.Ioc_subset_Ioc_right (hst.trans ht))
          have hi2 : IntegrableOn (g a β) (Set.Ioc s t) volume :=
            ((hg_int a β).congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Set.Ioc_subset_Ioc hs ht)
          rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
          ring
        rw [hsub_eq]
        have hi_st : IntegrableOn (g a β) (Set.Ioc s t) volume :=
          ((hg_int a β).congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Set.Ioc_subset_Ioc hs ht)
        have hi2_st : IntegrableOn (fun r => g a β r * g a β r) (Set.Ioc s t) volume :=
          (hg2_int.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Set.Ioc_subset_Ioc hs ht)
        have hconst_st : IntegrableOn (fun _ : ℝ => K / 2) (Set.Ioc s t) volume :=
          integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        calc |∫ r in Set.Ioc s t, g a β r|
            ≤ ∫ r in Set.Ioc s t, |g a β r| := abs_integral_le_integral_abs
          _ ≤ ∫ r in Set.Ioc s t, ((1 / (2 * K)) * (g a β r * g a β r) + K / 2) := by
              refine integral_mono hi_st.abs ((hi2_st.const_mul _).add hconst_st) fun r => ?_
              have hsq : 0 ≤ (|g a β r| - K) ^ 2 := sq_nonneg _
              have habs : |g a β r| ^ 2 = g a β r * g a β r := by rw [sq_abs, sq]
              have h2K : 0 < 2 * K := by positivity
              have hmul : (2 * K) * |g a β r| ≤ g a β r * g a β r + K ^ 2 := by nlinarith
              have hdiv := (le_div_iff₀ h2K).mpr (by linarith : |g a β r| * (2 * K) ≤ g a β r * g a β r + K ^ 2)
              calc |g a β r| ≤ (g a β r * g a β r + K ^ 2) / (2 * K) := hdiv
                _ = (1 / (2 * K)) * (g a β r * g a β r) + K / 2 := by field_simp [hK.ne']
          _ = (1 / (2 * K)) * (∫ r in Set.Ioc s t, g a β r * g a β r) + (K / 2) * (t - s) := by
              rw [integral_add (hi2_st.const_mul _) hconst_st, integral_const_mul,
                MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith)]
              ring
          _ ≤ (1 / (2 * K)) * (∫ r in Set.Ioo (0 : ℝ) 1, g a β r * g a β r) + (K / 2) * (t - s) := by
              have hmono : ∫ r in Set.Ioc s t, g a β r * g a β r ≤
                  ∫ r in Set.Ioc (0 : ℝ) 1, g a β r * g a β r :=
                setIntegral_mono_set (hg2_int.congr_set_ae Ioo_ae_eq_Ioc.symm)
                  (Eventually.of_forall fun r => mul_self_nonneg _)
                  (Eventually.of_forall (Set.Ioc_subset_Ioc hs ht))
              rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
              have hnn : 0 ≤ 1 / (2 * K) := by positivity
              linarith [mul_le_mul_of_nonneg_left hmono hnn]
      intro s t hs ht K hK
      rcases le_total s t with hst | hts
      · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hord s t hs.1 hst ht.2 K hK
      · rw [abs_sub_comm (coeff a β t), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
        exact hord t s ht.1 hts hs.2 K hK
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    set G2 : ℝ := ∫ r in Set.Ioo (0 : ℝ) 1, g a β r * g a β r
    set K : ℝ := (G2 + 1) / ε
    have hK_pos : 0 < K := div_pos (by linarith) hε
    refine ⟨ε / (K + 1), div_pos hε (by positivity), fun s hs hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hbd := hdiff_bd t s ht hs K hK_pos
    have h1 : (1 / (2 * K)) * G2 < ε / 2 := by
      have hden : 0 < 2 * K := by positivity
      calc (1 / (2 * K)) * G2 = G2 / (2 * K) := by ring
        _ < (G2 + 1) / (2 * K) := div_lt_div_of_pos_right (by linarith) hden
        _ = ε / 2 := by dsimp [K]; field_simp [hε.ne', (by linarith : G2 + 1 ≠ 0)]
    have h2 : (K / 2) * |s - t| < ε / 2 := by
      calc (K / 2) * |s - t| < (K / 2) * (ε / (K + 1)) :=
            mul_lt_mul_of_pos_left hdist (by positivity)
        _ = (ε / 2) * (K / (K + 1)) := by ring
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith))
            (half_pos hε)
        _ = ε / 2 := mul_one _
    linarith
  -- Step 3: `uHat a β =ᵐ[μt] coeff a β`
  have huHat_eq_coeff : ∀ a β, uHat a β =ᵐ[μt] coeff a β := by
    intro a β
    have hcoeff_mem : MemLp (coeff a β) 2 μt := by
      obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
        (hcoeff_cont a β)
      exact MemLp.of_bound
        (((hcoeff_cont a β).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Set.Ioo_subset_Icc_self ht))
    have hdiff_ortho : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
        ∫ t in Set.Ioo (0 : ℝ) 1, (uHat a β t - coeff a β t) * deriv η t = 0 := by
      intro η hη
      have h1 := hmode_1d a β η hη
      have h2 := primitive_fubini_ibp (hg_int a β) (c0 a β) hη
      have hc1_eq : c0 a β + ∫ s in Set.Ioo (0 : ℝ) 1, g a β s = c1 a β := hcoeff1 a β
      rw [hc1_eq] at h2
      have hdη_mem : MemLp (deriv η) 2 μt := by
        obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
          (hη.continuous_deriv (by decide)).continuousOn
        exact MemLp.of_bound (hη.continuous_deriv (by decide)).aestronglyMeasurable C
          ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Set.Ioo_subset_Icc_self ht))
      have hi1 : IntegrableOn (fun t => uHat a β t * deriv η t) (Set.Ioo (0 : ℝ) 1) volume :=
        (huHat_mem a β).integrable_mul hdη_mem
      have hi2 : IntegrableOn (fun t => coeff a β t * deriv η t) (Set.Ioo (0 : ℝ) 1) volume :=
        hcoeff_mem.integrable_mul hdη_mem
      have hsplit : (fun t => (uHat a β t - coeff a β t) * deriv η t) =
          fun t => uHat a β t * deriv η t - coeff a β t * deriv η t := funext fun t => by ring
      rw [hsplit, integral_sub hi1 hi2]
      dsimp [coeff] at h2 ⊢
      linarith
    have hmean : ∫ t in Set.Ioo (0 : ℝ) 1, (uHat a β t - coeff a β t) = 0 := by
      have h := hdiff_ortho id contDiff_id
      simpa using h
    have hzero := ae_eq_zero_of_ortho_smooth_deriv ((huHat_mem a β).sub hcoeff_mem) hmean
      (fun η hη _ _ => hdiff_ortho η hη)
    filter_upwards [hzero] with t ht
    exact sub_eq_zero.mp ht
  -- Step 4: Modewise product identity `coeff a β s * g a β s = - ∑ j, bHat a j (flipIdx β) s * dHat a j (flipIdx β) s` a.e.
  have hprod_ae : ∀ a β,
      (fun s => coeff a β s * g a β s) =ᵐ[μt]
      (fun s => - ∑ j : Fin n, bHat a j (flipIdx β) s * dHat a j (flipIdx β) s) := by
    intro a β
    filter_upwards [huHat_eq_coeff a β, hgrad_basis] with s hs_eq hs_grad
    rw [← hs_eq, hg_eq_bHat a β s, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdj : dHat a j (flipIdx β) s = freqCoeff β j * uHat a β s := by
      dsimp [dHat, uHat]
      rw [hs_grad a j (flipIdx β)]
      simp_rw [partialX_psi n (flipIdx β) j, flipIdx_involutive n β, freqCoeff_flipIdx]
      have hpull : ∫ x in torusCell n, uLim a (x, s) * (-freqCoeff β j * psi n β x) =
          -freqCoeff β j * ∫ x in torusCell n, uLim a (x, s) * psi n β x := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [hpull]; ring
    rw [hdj]; ring
  -- Step 5: Modewise energy identity on `[0, t]` for every `t ∈ [0, 1]`
  have hmode_sq : ∀ a β t, t ∈ Set.Icc (0 : ℝ) 1 →
      (1 / 2 : ℝ) * (coeff a β t) ^ 2 - (1 / 2 : ℝ) * (c0 a β) ^ 2 =
      - ∑ j : Fin n, ∫ s in Set.Ioo (0 : ℝ) t, bHat a j (flipIdx β) s * dHat a j (flipIdx β) s := by
    intro a β t ht
    have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right ht.2
    have hsq := primitive_fubini_sq (hg_int a β) (c0 a β) ht
    have hae_sub : (fun s => coeff a β s * g a β s) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) t)]
        (fun s => - ∑ j : Fin n, bHat a j (flipIdx β) s * dHat a j (flipIdx β) s) :=
      ae_restrict_of_ae_restrict_of_subset hsub (hprod_ae a β)
    have hint_bd : ∀ j : Fin n, IntegrableOn
        (fun s => bHat a j (flipIdx β) s * dHat a j (flipIdx β) s) (Set.Ioo (0 : ℝ) t) volume :=
      fun j => Integrable.mono_measure
        ((hbHat_mem a j (flipIdx β)).integrable_mul (hdHat_mem a j (flipIdx β)))
        (Measure.restrict_mono hsub le_rfl)
    change (1 / 2 : ℝ) * (coeff a β t) ^ 2 - (1 / 2 : ℝ) * (c0 a β) ^ 2 = _
    rw [hsq]
    change ∫ s in Set.Ioo (0 : ℝ) t, coeff a β s * g a β s = _
    rw [integral_congr_ae hae_sub, integral_neg, integral_finsetSum Finset.univ fun j _ => hint_bd j]
  -- Step 6: Exact Hilbert-triple energy identity at `t = 1`
  have henergy_lim :
      (1 / 2 : ℝ) * (∑ a : Fin m, ∫ x in torusCell n, u1Lim a x * u1Lim a x) -
        (1 / 2 : ℝ) * (∫ x in torusCell n, vecNormSq (v₀ x)) =
      - ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobInner (bLim p) (dLim p) := by
    let eFlip : BasisIdx n ≃ BasisIdx n :=
      { toFun := flipIdx, invFun := flipIdx,
        left_inv := flipIdx_involutive n, right_inv := flipIdx_involutive n }
    have hcomp : ∀ a : Fin m,
        (1 / 2 : ℝ) * (∫ x in torusCell n, u1Lim a x * u1Lim a x) -
          (1 / 2 : ℝ) * (∫ x in torusCell n, v₀ x a * v₀ x a) =
        - ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, bLim p a j * dLim p a j := by
      intro a
      have hL1 : HasSum (fun β => (1 / 2 : ℝ) * (c1 a β) ^ 2)
          ((1 / 2 : ℝ) * ∫ x in torusCell n, u1Lim a x * u1Lim a x) := by
        simpa only [sq] using (psi_parseval n (hu1Lim a) (hu1Lim a)).mul_left (1 / 2 : ℝ)
      have hL0 : HasSum (fun β => (1 / 2 : ℝ) * (c0 a β) ^ 2)
          ((1 / 2 : ℝ) * ∫ x in torusCell n, v₀ x a * v₀ x a) := by
        simpa only [sq] using (psi_parseval n (hv₀ a) (hv₀ a)).mul_left (1 / 2 : ℝ)
      have hL := hL1.sub hL0
      have hRj : ∀ j : Fin n, HasSum
          (fun β => ∫ s in Set.Ioo (0 : ℝ) 1, bHat a j (flipIdx β) s * dHat a j (flipIdx β) s)
          (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, bLim p a j * dLim p a j) := fun j =>
        (eFlip.hasSum_iff).mpr (parseval_time_basis (hbLim a j) (hdLim a j))
      have hR := (hasSum_sum fun j (_ : j ∈ Finset.univ) => hRj j).neg
      have hterm_eq : ∀ β : BasisIdx n,
          (1 / 2 : ℝ) * (c1 a β) ^ 2 - (1 / 2 : ℝ) * (c0 a β) ^ 2 =
          - ∑ j : Fin n, ∫ s in Set.Ioo (0 : ℝ) 1, bHat a j (flipIdx β) s * dHat a j (flipIdx β) s :=
        fun β => by
          rw [← hcoeff1 a β]
          exact hmode_sq a β 1 (Set.right_mem_Icc.mpr zero_le_one)
      have hL' : HasSum (fun β => - ∑ j : Fin n,
            ∫ s in Set.Ioo (0 : ℝ) 1, bHat a j (flipIdx β) s * dHat a j (flipIdx β) s)
          ((1 / 2 : ℝ) * (∫ x in torusCell n, u1Lim a x * u1Lim a x) -
            (1 / 2 : ℝ) * (∫ x in torusCell n, v₀ x a * v₀ x a)) := by
        simpa only [hterm_eq] using hL
      exact hL'.unique hR
    have hsum_comp := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      fun a _ => hcomp a
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib] at hsum_comp
    have hv₀_eq : ∑ a : Fin m, ∫ x in torusCell n, v₀ x a * v₀ x a =
        ∫ x in torusCell n, vecNormSq (v₀ x) := by
      unfold vecNormSq vecInner
      exact (integral_finsetSum Finset.univ fun a _ => (hv₀ a).integrable_mul (hv₀ a)).symm
    have hfrob_eq : ∑ a : Fin m, ∑ j : Fin n,
          ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, bLim p a j * dLim p a j =
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobInner (bLim p) (dLim p) := by
      unfold frobInner
      have hmul : ∀ a j, IntegrableOn (fun p => bLim p a j * dLim p a j)
          (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume :=
        fun a j => (hbLim a j).integrable_mul (hdLim a j)
      rw [integral_finsetSum Finset.univ fun a _ =>
        integrable_finsetSum Finset.univ fun j _ => hmul a j]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact (integral_finsetSum Finset.univ fun j _ => hmul a j).symm
    rw [hv₀_eq, hfrob_eq] at hsum_comp
    exact hsum_comp
  -- Step 7: Uniform summable majorant `Mβ a β` for `(coeff a β t) ^ 2` across `t ∈ [0, 1]`
  let Mβ : Fin m → BasisIdx n → ℝ := fun a β =>
    (c0 a β) ^ 2 + ∑ j : Fin n,
      ((∫ s in Set.Ioo (0 : ℝ) 1, bHat a j (flipIdx β) s * bHat a j (flipIdx β) s) +
       (∫ s in Set.Ioo (0 : ℝ) 1, dHat a j (flipIdx β) s * dHat a j (flipIdx β) s))
  have hMβ_nn : ∀ a β, 0 ≤ Mβ a β := fun a β => by
    dsimp [Mβ]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ =>
      add_nonneg (integral_nonneg fun _ => mul_self_nonneg _)
        (integral_nonneg fun _ => mul_self_nonneg _))
  have hMβ_summ : ∀ a : Fin m, Summable (Mβ a) := by
    intro a
    let eFlip : BasisIdx n ≃ BasisIdx n :=
      { toFun := flipIdx, invFun := flipIdx,
        left_inv := flipIdx_involutive n, right_inv := flipIdx_involutive n }
    have hs0 : Summable (fun β => (c0 a β) ^ 2) := by
      simpa only [sq] using (psi_parseval n (hv₀ a) (hv₀ a)).summable
    have hsb : ∀ j : Fin n, Summable (fun β =>
        ∫ s in Set.Ioo (0 : ℝ) 1, bHat a j (flipIdx β) s * bHat a j (flipIdx β) s) := fun j =>
      ((eFlip.hasSum_iff).mpr (parseval_time_basis (hbLim a j) (hbLim a j))).summable
    have hsd : ∀ j : Fin n, Summable (fun β =>
        ∫ s in Set.Ioo (0 : ℝ) 1, dHat a j (flipIdx β) s * dHat a j (flipIdx β) s) := fun j =>
      ((eFlip.hasSum_iff).mpr (parseval_time_basis (hdLim a j) (hdLim a j))).summable
    exact hs0.add (summable_sum fun j _ => (hsb j).add (hsd j))
  have hcoeff_sq_le : ∀ a β t, t ∈ Set.Icc (0 : ℝ) 1 → (coeff a β t) ^ 2 ≤ Mβ a β := by
    intro a β t ht
    have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right ht.2
    have hsq := hmode_sq a β t ht
    have hbd_j : ∀ j : Fin n,
        -(∫ s in Set.Ioo (0 : ℝ) t, bHat a j (flipIdx β) s * dHat a j (flipIdx β) s) ≤
        (1 / 2 : ℝ) * ((∫ s in Set.Ioo (0 : ℝ) 1, bHat a j (flipIdx β) s * bHat a j (flipIdx β) s) +
          (∫ s in Set.Ioo (0 : ℝ) 1, dHat a j (flipIdx β) s * dHat a j (flipIdx β) s)) := by
      intro j
      have hb2 : IntegrableOn (fun s => bHat a j (flipIdx β) s * bHat a j (flipIdx β) s)
          (Set.Ioo (0 : ℝ) 1) volume := (hbHat_mem a j (flipIdx β)).integrable_mul (hbHat_mem a j (flipIdx β))
      have hd2 : IntegrableOn (fun s => dHat a j (flipIdx β) s * dHat a j (flipIdx β) s)
          (Set.Ioo (0 : ℝ) 1) volume := (hdHat_mem a j (flipIdx β)).integrable_mul (hdHat_mem a j (flipIdx β))
      have hbd_int : IntegrableOn (fun s => bHat a j (flipIdx β) s * dHat a j (flipIdx β) s)
          (Set.Ioo (0 : ℝ) t) volume :=
        Integrable.mono_measure
          ((hbHat_mem a j (flipIdx β)).integrable_mul (hdHat_mem a j (flipIdx β)))
          (Measure.restrict_mono hsub le_rfl)
      have hle1 : -(∫ s in Set.Ioo (0 : ℝ) t, bHat a j (flipIdx β) s * dHat a j (flipIdx β) s) ≤
          ∫ s in Set.Ioo (0 : ℝ) t, (1 / 2 : ℝ) * (bHat a j (flipIdx β) s * bHat a j (flipIdx β) s +
            dHat a j (flipIdx β) s * dHat a j (flipIdx β) s) := by
        rw [← integral_neg]
        refine integral_mono hbd_int.neg (((hb2.mono_set hsub).add (hd2.mono_set hsub)).const_mul _)
          fun s => ?_
        nlinarith [sq_nonneg (bHat a j (flipIdx β) s + dHat a j (flipIdx β) s)]
      have hsum_i : IntegrableOn
          (fun s => bHat a j (flipIdx β) s * bHat a j (flipIdx β) s +
            dHat a j (flipIdx β) s * dHat a j (flipIdx β) s) (Set.Ioo (0 : ℝ) 1) volume :=
        hb2.add hd2
      have hle2 : ∫ s in Set.Ioo (0 : ℝ) t, (1 / 2 : ℝ) * (bHat a j (flipIdx β) s * bHat a j (flipIdx β) s +
            dHat a j (flipIdx β) s * dHat a j (flipIdx β) s) ≤
          (1 / 2 : ℝ) * ((∫ s in Set.Ioo (0 : ℝ) 1, bHat a j (flipIdx β) s * bHat a j (flipIdx β) s) +
            (∫ s in Set.Ioo (0 : ℝ) 1, dHat a j (flipIdx β) s * dHat a j (flipIdx β) s)) := by
        have hstep : ∫ s in Set.Ioo (0 : ℝ) t, (1 / 2 : ℝ) * (bHat a j (flipIdx β) s * bHat a j (flipIdx β) s +
              dHat a j (flipIdx β) s * dHat a j (flipIdx β) s) ≤
            ∫ s in Set.Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * (bHat a j (flipIdx β) s * bHat a j (flipIdx β) s +
              dHat a j (flipIdx β) s * dHat a j (flipIdx β) s) :=
          setIntegral_mono_set (hsum_i.const_mul (1 / 2 : ℝ))
            (Eventually.of_forall fun s =>
              mul_nonneg (by norm_num) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
            (Eventually.of_forall hsub)
        have hrhs : ∫ s in Set.Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * (bHat a j (flipIdx β) s * bHat a j (flipIdx β) s +
              dHat a j (flipIdx β) s * dHat a j (flipIdx β) s) =
            (1 / 2 : ℝ) * ((∫ s in Set.Ioo (0 : ℝ) 1, bHat a j (flipIdx β) s * bHat a j (flipIdx β) s) +
              (∫ s in Set.Ioo (0 : ℝ) 1, dHat a j (flipIdx β) s * dHat a j (flipIdx β) s)) := by
          rw [integral_const_mul, integral_add hb2 hd2]
        exact hstep.trans_eq hrhs
      exact hle1.trans hle2
    have hsum_bd := Finset.sum_le_sum (s := Finset.univ) fun j _ => hbd_j j
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum_bd
    dsimp [Mβ]
    linarith
  -- Step 8: Construct `vSliceLp a t ∈ L²(torusCell n)` and prove `C([0, 1]; L²)` continuity!
  have hmem_l2 : ∀ a t, t ∈ Set.Icc (0 : ℝ) 1 → Memℓp (fun β => coeff a β t) 2 := fun a t ht => by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun β => ?_) (hMβ_summ a)
    simpa [Real.norm_eq_abs, sq_abs] using hcoeff_sq_le a β t ht
  let vSliceLp : Fin m → ℝ → Lp ℝ 2 μx := fun a t =>
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      (torusHilbertBasis n).repr.symm ⟨fun β => coeff a β t, hmem_l2 a t ht⟩
    else 0
  have hvSlice_inner : ∀ a t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ β,
      ⟪vSliceLp a t, psiLp n β⟫_ℝ = coeff a β t := by
    intro a t ht β
    dsimp [vSliceLp]
    rw [dif_pos ht, ← torusHilbertBasis_apply n β, real_inner_comm,
      ← (torusHilbertBasis n).repr_apply_apply]
    simp
  have hvSlice0 : ∀ a, vSliceLp a 0 = (hv₀ a).toLp (fun x => v₀ x a) := by
    intro a
    apply (torusHilbertBasis n).repr.injective
    ext β
    rw [(torusHilbertBasis n).repr_apply_apply, (torusHilbertBasis n).repr_apply_apply,
      real_inner_comm, torusHilbertBasis_apply, hvSlice_inner a 0 (Set.left_mem_Icc.mpr zero_le_one) β,
      real_inner_comm, inner_psiLp_eq]
    have hcoeff0 : coeff a β 0 = c0 a β := by
      dsimp [coeff]; simp [Set.Ioo_self]
    rw [hcoeff0]
    dsimp [c0]
    refine integral_congr_ae ?_
    filter_upwards [(hv₀ a).coeFn_toLp] with x hx
    rw [hx]
  have hvSlice_cont : ∀ a, ContinuousOn (vSliceLp a) (Set.Icc (0 : ℝ) 1) := by
    intro a
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    have hMsum := (hMβ_summ a).hasSum
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hMsum (ε ^ 2 / 16) (by positivity)
    have htail_bd : ∀ F : Finset (BasisIdx n), s₀ ⊆ F →
        ∑ β ∈ F \ s₀, Mβ a β ≤ ε ^ 2 / 16 := by
      intro F hF
      have h1 : ∑ β ∈ F \ s₀, Mβ a β = (∑ β ∈ F, Mβ a β) - ∑ β ∈ s₀, Mβ a β := by
        have := Finset.sum_sdiff hF (f := Mβ a)
        linarith
      have h2 : ∑ β ∈ F, Mβ a β ≤ ∑' β, Mβ a β :=
        (hMβ_summ a).sum_le_tsum F fun β _ => hMβ_nn a β
      have h3 : (∑' β, Mβ a β) - ∑ β ∈ s₀, Mβ a β < ε ^ 2 / 16 := by
        have hd := hs₀ s₀ subset_rfl
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]
      linarith
    have hfin_cont : ContinuousOn (fun s => ∑ β ∈ s₀, (coeff a β s - coeff a β t) ^ 2)
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum s₀ fun β _ => ((hcoeff_cont a β).sub continuousOn_const).pow 2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hfin_cont t ht (ε ^ 2 / 4) (by positivity)
    refine ⟨δ, hδ_pos, fun s hs hst => ?_⟩
    rw [dist_eq_norm]
    suffices hsq : ‖vSliceLp a s - vSliceLp a t‖ ^ 2 ≤ ε ^ 2 / 2 by
      have hnn : 0 ≤ ‖vSliceLp a s - vSliceLp a t‖ := norm_nonneg _
      nlinarith
    have htsum_eq : ‖vSliceLp a s - vSliceLp a t‖ ^ 2 = ∑' β : BasisIdx n, (coeff a β s - coeff a β t) ^ 2 := by
      have h1 : ‖vSliceLp a s - vSliceLp a t‖ ^ 2 =
          ‖(torusHilbertBasis n).repr (vSliceLp a s - vSliceLp a t)‖ ^ 2 := by
        rw [(torusHilbertBasis n).repr.norm_map]
      rw [h1]
      have h3 := lp.hasSum_inner (𝕜 := ℝ) ((torusHilbertBasis n).repr (vSliceLp a s - vSliceLp a t))
        ((torusHilbertBasis n).repr (vSliceLp a s - vSliceLp a t))
      rw [real_inner_self_eq_norm_sq] at h3
      have h5 : (fun β => ⟪((torusHilbertBasis n).repr (vSliceLp a s - vSliceLp a t)) β,
          ((torusHilbertBasis n).repr (vSliceLp a s - vSliceLp a t)) β⟫_ℝ) =
          fun β => (coeff a β s - coeff a β t) ^ 2 := by
        funext β
        rw [map_sub, FunLike.coe_sub, Pi.sub_apply, (torusHilbertBasis n).repr_apply_apply,
          (torusHilbertBasis n).repr_apply_apply, torusHilbertBasis_apply,
          real_inner_comm (vSliceLp a s) (psiLp n β), real_inner_comm (vSliceLp a t) (psiLp n β),
          hvSlice_inner a s hs β, hvSlice_inner a t ht β]
        change (coeff a β s - coeff a β t) * (coeff a β s - coeff a β t) = _
        rw [sq]
      rw [h5] at h3
      exact h3.tsum_eq.symm
    have hsumm_diff : Summable (fun β : BasisIdx n => (coeff a β s - coeff a β t) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun β => ?_) ((hMβ_summ a).mul_left 4)
      have h1 := hcoeff_sq_le a β s hs
      have h2 := hcoeff_sq_le a β t ht
      nlinarith [sq_nonneg (coeff a β s + coeff a β t)]
    rw [htsum_eq]
    refine hsumm_diff.tsum_le_of_sum_le fun F => ?_
    classical
    have hF_le : ∑ β ∈ F, (coeff a β s - coeff a β t) ^ 2 ≤
        ∑ β ∈ F ∪ s₀, (coeff a β s - coeff a β t) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _
    have hsplit : ∑ β ∈ F ∪ s₀, (coeff a β s - coeff a β t) ^ 2 =
        (∑ β ∈ (F ∪ s₀) \ s₀, (coeff a β s - coeff a β t) ^ 2) +
        ∑ β ∈ s₀, (coeff a β s - coeff a β t) ^ 2 :=
      (Finset.sum_sdiff Finset.subset_union_right).symm
    have htail : ∑ β ∈ (F ∪ s₀) \ s₀, (coeff a β s - coeff a β t) ^ 2 ≤ ε ^ 2 / 4 := by
      calc ∑ β ∈ (F ∪ s₀) \ s₀, (coeff a β s - coeff a β t) ^ 2
          ≤ ∑ β ∈ (F ∪ s₀) \ s₀, (4 * Mβ a β) := by
            refine Finset.sum_le_sum fun β _ => ?_
            have h1 := hcoeff_sq_le a β s hs
            have h2 := hcoeff_sq_le a β t ht
            nlinarith [sq_nonneg (coeff a β s + coeff a β t)]
        _ = 4 * ∑ β ∈ (F ∪ s₀) \ s₀, Mβ a β := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * (ε ^ 2 / 16) := mul_le_mul_of_nonneg_left (htail_bd (F ∪ s₀) Finset.subset_union_right)
            (by norm_num)
        _ = ε ^ 2 / 4 := by ring
    have hhead : ∑ β ∈ s₀, (coeff a β s - coeff a β t) ^ 2 < ε ^ 2 / 4 := by
      have hd := hδ s hs hst
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, Real.dist_eq,
        sub_zero] at hd
      exact lt_of_le_of_lt (le_abs_self _) hd
    linarith
  -- Step 9: Full distributional PDE via `parseval_time_basis` + `primitive_fubini_ibp_C1`
  have hpde : ∀ (φ : (Fin n → ℝ) × ℝ → (Fin m → ℝ)),
      ContDiff ℝ ∞ φ →
      (∀ t : ℝ, IsPeriodic2Pi n (fun x => φ (x, t))) →
      (∃ a₀ b₀ : ℝ, 0 < a₀ ∧ a₀ ≤ b₀ ∧ b₀ < 1 ∧ ∀ x t, t ∉ Set.Icc a₀ b₀ → φ (x, t) = 0) →
      ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
        vecInner (fun a => uLim a p) (deriv (fun s => φ (p.1, s)) p.2) =
      ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
        frobInner (bLim p) (spatialGradAt (fun x => φ (x, p.2)) p.1) := by
    intro φ hφ hφ_per ⟨a₀, b₀, ha₀, _, hb₀, hsupp⟩
    have hcompact_cell : IsCompact (closure (torusCell n)) := by
      have hsub : torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
        fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
        (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))
    have hcompact_cyl : IsCompact (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) :=
      hcompact_cell.prod isCompact_Icc
    have hcyl_sub : torusCell n ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.prod_mono subset_closure Set.Ioo_subset_Icc_self
    have hmeas_cyl : MeasurableSet (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) :=
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioo
    have hdt_eq : ∀ (p : (Fin n → ℝ) × ℝ) (a : Fin m),
        deriv (fun s => φ (p.1, s)) p.2 a = deriv (fun s => φ (p.1, s) a) p.2 := fun p a => by
      have hfd := (hφ.differentiable (by decide) p).hasFDerivAt
      have hpath : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : Fin n → ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have h1 : HasDerivAt (fun s => φ (p.1, s)) (fderiv ℝ φ p (0, 1)) p.2 :=
        hfd.comp_hasDerivAt p.2 hpath
      have h2 : HasDerivAt (fun s => φ (p.1, s) a) ((fderiv ℝ φ p (0, 1)) a) p.2 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a).hasFDerivAt.comp_hasDerivAt
          p.2 h1
      rw [h1.deriv, h2.deriv]
    have hφa_all : ∀ a : Fin m, ContDiff ℝ ∞ (fun p => φ p a) :=
      fun a => contDiff_pi.mp hφ a
    have hdt_mem : ∀ a : Fin m, MemLp (fun p : (Fin n → ℝ) × ℝ => deriv (fun s => φ (p.1, s) a) p.2) 2 μcyl := by
      intro a
      have hc : Continuous (fun p : (Fin n → ℝ) × ℝ => deriv (fun s => φ (p.1, s) a) p.2) := by
        have heq : (fun p : (Fin n → ℝ) × ℝ => deriv (fun s => φ (p.1, s) a) p.2) =
            fun p => fderiv ℝ (fun q => φ q a) p (0, 1) := funext fun ⟨x, t⟩ => by
          have hfd := ((hφa_all a).differentiable (by decide) (x, t)).hasFDerivAt
          have hpath : HasDerivAt (fun s : ℝ => (x, s)) ((0 : Fin n → ℝ), (1 : ℝ)) t :=
            (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
          exact (hfd.comp_hasDerivAt t hpath).deriv
        rw [heq]
        exact ((hφa_all a).continuous_fderiv (by decide)).clm_apply continuous_const
      obtain ⟨C, hC⟩ := hcompact_cyl.exists_bound_of_continuousOn hc.continuousOn
      exact MemLp.of_bound hc.aestronglyMeasurable C
        ((ae_restrict_mem hmeas_cyl).mono fun p hp => hC p (hcyl_sub hp))
    have hdx_mem : ∀ a j, MemLp (fun p : (Fin n → ℝ) × ℝ => partialX (fun x => φ (x, p.2) a) j p.1) 2 μcyl := by
      intro a j
      have hc : Continuous (fun p : (Fin n → ℝ) × ℝ => partialX (fun x => φ (x, p.2) a) j p.1) := by
        have heq : (fun p : (Fin n → ℝ) × ℝ => partialX (fun x => φ (x, p.2) a) j p.1) =
            fun p => fderiv ℝ (fun q => φ q a) p (Pi.single j (1 : ℝ), 0) := funext fun ⟨x, t⟩ => by
          unfold partialX
          dsimp only
          have hfd := ((hφa_all a).differentiable (by decide) (x, t)).hasFDerivAt
          have hpath : HasFDerivAt (fun y : Fin n → ℝ => (y, t))
              (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) x :=
            (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
          have hcomp := hfd.comp x hpath
          rw [show (fun y : Fin n → ℝ => φ (y, t) a) = (fun p => φ p a) ∘ (fun y => (y, t)) from rfl,
            hcomp.fderiv]
          rfl
        rw [heq]
        exact ((hφa_all a).continuous_fderiv (by decide)).clm_apply continuous_const
      obtain ⟨C, hC⟩ := hcompact_cyl.exists_bound_of_continuousOn hc.continuousOn
      exact MemLp.of_bound hc.aestronglyMeasurable C
        ((ae_restrict_mem hmeas_cyl).mono fun p hp => hC p (hcyl_sub hp))
    -- Prove componentwise for each `a : Fin m`
    have hcomp_pde : ∀ a : Fin m,
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, uLim a p * deriv (fun s => φ (p.1, s) a) p.2 =
        ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          bLim p a j * partialX (fun x => φ (x, p.2) a) j p.1 := by
      intro a
      let eFlip : BasisIdx n ≃ BasisIdx n :=
        { toFun := flipIdx, invFun := flipIdx,
          left_inv := flipIdx_involutive n, right_inv := flipIdx_involutive n }
      have hL := parseval_time_basis (huLim a) (hdt_mem a)
      have hRj : ∀ j : Fin n, HasSum
          (fun β => ∫ t in Set.Ioo (0 : ℝ) 1,
            bHat a j (flipIdx β) t *
            (∫ x in torusCell n, partialX (fun y => φ (y, t) a) j x * psi n (flipIdx β) x))
          (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            bLim p a j * partialX (fun x => φ (x, p.2) a) j p.1) := fun j =>
        (eFlip.hasSum_iff).mpr (parseval_time_basis (hbLim a j) (hdx_mem a j))
      have hR := hasSum_sum fun j (_ : j ∈ Finset.univ) => hRj j
      have hterm_eq : ∀ β : BasisIdx n,
          (∫ t in Set.Ioo (0 : ℝ) 1,
            uHat a β t * (∫ x in torusCell n, deriv (fun s => φ (x, s) a) t * psi n β x)) =
          ∑ j : Fin n, ∫ t in Set.Ioo (0 : ℝ) 1,
            bHat a j (flipIdx β) t *
            (∫ x in torusCell n, partialX (fun y => φ (y, t) a) j x * psi n (flipIdx β) x) := by
        intro β
        let η : ℝ → ℝ := fun t => ∫ x in torusCell n, φ (x, t) a * psi n β x
        let η' : ℝ → ℝ := fun t => ∫ x in torusCell n, deriv (fun s => φ (x, s) a) t * psi n β x
        have hη_deriv : ∀ t, HasDerivAt η (η' t) t :=
          hasDerivAt_integral_torusCell_psi hφ a β
        have hη'_cont : Continuous η' := by
          have hdt_cont : Continuous (fun p : (Fin n → ℝ) × ℝ => deriv (fun s => φ (p.1, s) a) p.2) := by
            have heq : (fun p : (Fin n → ℝ) × ℝ => deriv (fun s => φ (p.1, s) a) p.2) =
                fun p => fderiv ℝ (fun q => φ q a) p (0, 1) := funext fun ⟨x, t⟩ => by
              have hfd := ((hφa_all a).differentiable (by decide) (x, t)).hasFDerivAt
              have hpath : HasDerivAt (fun s : ℝ => (x, s)) ((0 : Fin n → ℝ), (1 : ℝ)) t :=
                (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
              exact (hfd.comp_hasDerivAt t hpath).deriv
            rw [heq]
            exact ((hφa_all a).continuous_fderiv (by decide)).clm_apply continuous_const
          rw [continuous_iff_continuousAt]
          intro t
          have hK : IsCompact (closure (torusCell n) ×ˢ Set.Icc (t - 1) (t + 1)) :=
            hcompact_cell.prod isCompact_Icc
          obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hdt_cont.continuousOn
          have hdom_int : IntegrableOn (fun _ : Fin n → ℝ => M * (Real.sqrt 2 * normConst n))
              (torusCell n) volume :=
            integrableOn_const (hs := (torusCell_volume_lt_top n).ne)
          have hmeas_cell : MeasurableSet (torusCell n) :=
            MeasurableSet.univ_pi fun _ => measurableSet_Ioc
          refine continuousAt_of_dominated
            (bound := fun _ => M * (Real.sqrt 2 * normConst n)) ?_ ?_ hdom_int ?_
          · exact Eventually.of_forall fun s =>
              ((hdt_cont.comp (continuous_id.prodMk continuous_const)).mul
                (psi_contDiff n β).continuous).aestronglyMeasurable
          · filter_upwards [Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)] with s hs
            filter_upwards [ae_restrict_mem hmeas_cell] with x hx
            rw [Real.norm_eq_abs, abs_mul]
            have hbd1 : |deriv (fun r => φ (x, r) a) s| ≤ M := by
              simpa [Real.norm_eq_abs] using hM (x, s) ⟨subset_closure hx, hs⟩
            exact mul_le_mul hbd1 (psi_bound n β x) (abs_nonneg _)
              (le_trans (norm_nonneg _) (hM (x, s) ⟨subset_closure hx, hs⟩))
          · exact Eventually.of_forall fun x =>
              ((hdt_cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const).continuousAt
        have hη0 : η 0 = 0 := by
          dsimp [η]
          have h0 : ∀ x, φ (x, 0) a = 0 := fun x => by
            have hn : (0 : ℝ) ∉ Set.Icc a₀ b₀ := fun h => by linarith [h.1]
            simpa using congrFun (hsupp x 0 hn) a
          simp [h0]
        have hη1 : η 1 = 0 := by
          dsimp [η]
          have h1 : ∀ x, φ (x, 1) a = 0 := fun x => by
            have hn : (1 : ℝ) ∉ Set.Icc a₀ b₀ := fun h => by linarith [h.2]
            simpa using congrFun (hsupp x 1 hn) a
          simp [h1]
        have hibp_c1 := primitive_fubini_ibp_C1 (hg_int a β) (c0 a β) hη_deriv hη'_cont
        rw [hη0, hη1, mul_zero, mul_zero, sub_zero, zero_sub] at hibp_c1
        have hL_ae : ∫ t in Set.Ioo (0 : ℝ) 1, uHat a β t * η' t =
            ∫ t in Set.Ioo (0 : ℝ) 1, coeff a β t * η' t := by
          refine integral_congr_ae ?_
          filter_upwards [huHat_eq_coeff a β] with t ht
          rw [ht]
        have hL_eval : ∫ t in Set.Ioo (0 : ℝ) 1, uHat a β t * η' t =
            - ∫ t in Set.Ioo (0 : ℝ) 1, g a β t * η t := by
          rw [hL_ae]
          dsimp [coeff]
          linarith
        rw [hL_eval]
        have hgη_eq : ∀ t : ℝ, -(g a β t * η t) =
            ∑ j : Fin n, bHat a j (flipIdx β) t *
              (∫ x in torusCell n, partialX (fun y => φ (y, t) a) j x * psi n (flipIdx β) x) := by
          intro t
          rw [hg_eq_bHat a β t, neg_mul, neg_neg, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hφt_sm : ContDiff ℝ ∞ (fun y => φ (y, t) a) :=
            (hφa_all a).comp (contDiff_id.prodMk contDiff_const)
          have hφt_per : IsPeriodic2Pi n (fun y => φ (y, t) a) := fun x k =>
            congrFun (hφ_per t x k) a
          have hibp_x := torusCell_ibp j hφt_sm hφt_per
            (psi_contDiff n (flipIdx β)) (psi_periodic n (flipIdx β))
          simp_rw [partialX_psi n (flipIdx β) j, flipIdx_involutive n β, freqCoeff_flipIdx] at hibp_x
          have hpull : ∫ x in torusCell n, φ (x, t) a * (-freqCoeff β j * psi n β x) =
              -freqCoeff β j * η t := by
            dsimp [η]
            rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
          rw [hpull] at hibp_x
          rw [hibp_x]; ring
        have hη_mem : MemLp η 2 μt := by
          have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun t => (hη_deriv t).continuousAt
          obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
            hη_cont.continuousOn
          exact MemLp.of_bound hη_cont.aestronglyMeasurable C
            ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Set.Ioo_subset_Icc_self ht))
        have hint_j : ∀ j : Fin n, IntegrableOn
            (fun t => bHat a j (flipIdx β) t *
              (∫ x in torusCell n, partialX (fun y => φ (y, t) a) j x * psi n (flipIdx β) x))
            (Set.Ioo (0 : ℝ) 1) volume := fun j =>
          (hbHat_mem a j (flipIdx β)).integrable_mul
            (memLp_proj_time (hdx_mem a j) (psi_contDiff n (flipIdx β)).continuous.aestronglyMeasurable
              hC1_nn (psi_bound n (flipIdx β)))
        rw [← integral_neg]
        simp_rw [hgη_eq]
        exact integral_finsetSum Finset.univ fun j _ => hint_j j
      have hL' : HasSum (fun β => ∑ j : Fin n, ∫ t in Set.Ioo (0 : ℝ) 1,
            bHat a j (flipIdx β) t *
            (∫ x in torusCell n, partialX (fun y => φ (y, t) a) j x * psi n (flipIdx β) x))
          (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            uLim a p * deriv (fun s => φ (p.1, s) a) p.2) := by
        convert hL using 1
        funext β
        exact (hterm_eq β).symm
      exact hL'.unique hR
    unfold vecInner frobInner spatialGradAt
    have hL_sum : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          ∑ a : Fin m, uLim a p * deriv (fun s => φ (p.1, s)) p.2 a =
        ∑ a : Fin m, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          uLim a p * deriv (fun s => φ (p.1, s) a) p.2 := by
      have heq : (fun p : (Fin n → ℝ) × ℝ => ∑ a : Fin m, uLim a p * deriv (fun s => φ (p.1, s)) p.2 a) =
          fun p => ∑ a : Fin m, uLim a p * deriv (fun s => φ (p.1, s) a) p.2 :=
        funext fun p => Finset.sum_congr rfl fun a _ => by rw [hdt_eq p a]
      rw [heq]
      exact integral_finsetSum Finset.univ fun a _ => (huLim a).integrable_mul (hdt_mem a)
    have hR_sum : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          ∑ a : Fin m, ∑ j : Fin n, bLim p a j * partialX (fun x => φ (x, p.2) a) j p.1 =
        ∑ a : Fin m, ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          bLim p a j * partialX (fun x => φ (x, p.2) a) j p.1 := by
      have hmul : ∀ a j, IntegrableOn (fun p => bLim p a j * partialX (fun x => φ (x, p.2) a) j p.1)
          (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume :=
        fun a j => (hbLim a j).integrable_mul (hdx_mem a j)
      rw [integral_finsetSum Finset.univ fun a _ =>
        integrable_finsetSum Finset.univ fun j _ => hmul a j]
      refine Finset.sum_congr rfl fun a _ =>
        integral_finsetSum Finset.univ fun j _ => hmul a j
    rw [hL_sum, hR_sum]
    exact Finset.sum_congr rfl fun a _ => hcomp_pde a
  exact ⟨coeff, vSliceLp, huHat_eq_coeff, hvSlice_inner, hvSlice0, hvSlice_cont, henergy_lim, hpde⟩

/-! ## 6. Forward Energy Solution for Zero-Flux Densities (`fluxOf F 0 = 0`) -/

/-- Forward existence of an energy solution on `torusCell n × [0, 1]` from arbitrary `L²`
initial data `v₀`, assuming `fluxOf F 0 = 0`. -/
theorem forward_energy_solution_zero_flux {m n : ℕ} {lam Lam : ℝ} {F : Mat m n → ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam) (hF0 : fluxOf F 0 = 0)
    (v₀ : (Fin n → ℝ) → (Fin m → ℝ))
    (hv₀_meas : AEStronglyMeasurable v₀ (volume.restrict (torusCell n)))
    (hv₀_int : IntegrableOn (fun x => vecNormSq (v₀ x)) (torusCell n) volume) :
    ∃ v : (Fin n → ℝ) → ℝ → (Fin m → ℝ),
      IsEnergySolutionOn m n F 0 1 v₀ v := by
  classical
  let μx := volume.restrict (torusCell n)
  let μt := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μcyl := volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)
  have hprod_eq : μcyl = μx.prod μt := by
    dsimp [μcyl, μx, μt]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_cell : MeasurableSet (torusCell n) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hmeas_cyl : MeasurableSet (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) :=
    hmeas_cell.prod measurableSet_Ioo
  have hv₀ : ∀ a : Fin m, MemLp (fun x => v₀ x a) 2 μx := fun a => by
    have hma : AEStronglyMeasurable (fun x => v₀ x a) μx :=
      (continuous_apply a).comp_aestronglyMeasurable hv₀_meas
    refine (memLp_two_iff_integrable_sq_norm hma).mpr ?_
    refine hv₀_int.mono' (hma.norm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs, sq]
    unfold vecNormSq vecInner
    exact Finset.single_le_sum (f := fun b => v₀ x b * v₀ x b)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
  obtain ⟨uLim, dLim, bLim, u1Lim, dSeq,
    huLim, hdLim, hbLim, hu1Lim, hdSeq, hbSeq,
    hd_weak, hb_weak, hgrad_basis, hmode_ibp, hlimsup_raw⟩ :=
    galerkin_weak_limit hF hF0 v₀ hv₀
  obtain ⟨coeff, vSliceLp, huHat_eq_coeff, hvSlice_inner, hvSlice0, hvSlice_cont,
    henergy_lim, hpde_lim⟩ :=
    modewise_primitive_and_energy hv₀ huLim hdLim hbLim hu1Lim hgrad_basis hmode_ibp
  -- Combine `hlimsup_raw` and `henergy_lim` to run Minty's trick!
  have hlimsup : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobInner (fluxOf F (dSeq k p)) (dSeq k p) ≤
        (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobInner (bLim p) (dLim p)) + ε := by
    intro ε hε
    filter_upwards [hlimsup_raw ε hε] with k hk
    linarith [henergy_lim]
  have hminty : ∀ᵐ p ∂μcyl, bLim p = fluxOf F (dLim p) :=
    minty_flux_ident hF dSeq dLim bLim hdSeq hbSeq hdLim hbLim hd_weak hb_weak hlimsup
  -- Full-measure set `G ⊆ Ioo 0 1` where `uLim a (·, t)` is in `L²(μx)` with coeffs `coeff a β t`
  have hslice_u : ∀ a : Fin m, ∀ᵐ t ∂μt, MemLp (fun x => uLim a (x, t)) 2 μx := fun a => by
    have hu_prod : MemLp (uLim a) 2 (μx.prod μt) := by rw [← hprod_eq]; exact huLim a
    have h1 : ∀ᵐ t ∂μt, Integrable (fun x => uLim a (x, t) * uLim a (x, t)) μx :=
      (hu_prod.integrable_mul hu_prod).prod_left_ae
    have h2 : ∀ᵐ t ∂μt, AEStronglyMeasurable (fun x => uLim a (x, t)) μx := by
      have hswap : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) => uLim a (p.2, p.1)) (μt.prod μx) :=
        hu_prod.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving
      exact hswap.prodMk_left
    filter_upwards [h1, h2] with t ht1 ht2
    exact (memLp_two_iff_integrable_sq_norm ht2).mpr (by simpa [Real.norm_eq_abs, sq] using ht1)
  have hslice_d : ∀ a j, ∀ᵐ t ∂μt, MemLp (fun x => dLim (x, t) a j) 2 μx := fun a j => by
    have hd_prod : MemLp (fun p => dLim p a j) 2 (μx.prod μt) := by rw [← hprod_eq]; exact hdLim a j
    have h1 : ∀ᵐ t ∂μt, Integrable (fun x => dLim (x, t) a j * dLim (x, t) a j) μx :=
      (hd_prod.integrable_mul hd_prod).prod_left_ae
    have h2 : ∀ᵐ t ∂μt, AEStronglyMeasurable (fun x => dLim (x, t) a j) μx := by
      have hswap : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) => dLim (p.2, p.1) a j) (μt.prod μx) :=
        hd_prod.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving
      exact hswap.prodMk_left
    filter_upwards [h1, h2] with t ht1 ht2
    exact (memLp_two_iff_integrable_sq_norm ht2).mpr (by simpa [Real.norm_eq_abs, sq] using ht1)
  let G : Set ℝ :=
    {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ a : Fin m, MemLp (fun x => uLim a (x, t)) 2 μx ∧
      ∀ β : BasisIdx n, ∫ x in torusCell n, uLim a (x, t) * psi n β x = coeff a β t}
  have hG_ae : ∀ᵐ t ∂μt, t ∈ G := by
    have h1 : ∀ᵐ t ∂μt, t ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    have h2 : ∀ᵐ t ∂μt, ∀ a : Fin m, MemLp (fun x => uLim a (x, t)) 2 μx :=
      ae_all_iff.mpr hslice_u
    have h3 : ∀ᵐ t ∂μt, ∀ a : Fin m, ∀ β : BasisIdx n,
        ∫ x in torusCell n, uLim a (x, t) * psi n β x = coeff a β t :=
      ae_all_iff.mpr fun a => ae_all_iff.mpr fun β => huHat_eq_coeff a β
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
    exact ⟨ht1, fun a => ⟨ht2 a, ht3 a⟩⟩
  -- Construct concrete `2π`-periodic `(v, Dv)` by patching `uLim` with `vSliceLp` off `G`
  let v : (Fin n → ℝ) → ℝ → (Fin m → ℝ) := fun x t a =>
    if t ∈ G then uLim a (wrapToCell n x, t)
    else (vSliceLp a t : (Fin n → ℝ) → ℝ) (wrapToCell n x)
  let Dv : (Fin n → ℝ) → ℝ → Mat m n := fun x t a j =>
    dLim (wrapToCell n x, t) a j
  -- Every time slice `t ∈ [0, 1]` agrees a.e. on `torusCell n` with `vSliceLp a t`!
  have hv_slice_ae : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a : Fin m,
      (fun x => v x t a) =ᵐ[μx] (vSliceLp a t : (Fin n → ℝ) → ℝ) := by
    intro t ht a
    by_cases htG : t ∈ G
    · have hmem_u : MemLp (fun x => uLim a (x, t)) 2 μx := (htG.2 a).1
      have hlp_eq : hmem_u.toLp (fun x => uLim a (x, t)) = vSliceLp a t := by
        apply (torusHilbertBasis n).repr.injective
        ext β
        rw [(torusHilbertBasis n).repr_apply_apply, (torusHilbertBasis n).repr_apply_apply,
          torusHilbertBasis_apply, real_inner_comm, inner_psiLp_eq,
          real_inner_comm, hvSlice_inner a t ht β, ← (htG.2 a).2 β]
        refine integral_congr_ae ?_
        filter_upwards [hmem_u.coeFn_toLp] with x hx
        rw [hx]
      filter_upwards [ae_restrict_mem hmeas_cell, hmem_u.coeFn_toLp] with x hx hlp
      dsimp [v]
      rw [if_pos htG, wrapToCell_eq_of_mem hx, ← hlp_eq, hlp]
    · filter_upwards [ae_restrict_mem hmeas_cell] with x hx
      dsimp [v]
      rw [if_neg htG, wrapToCell_eq_of_mem hx]
  -- On the cylinder `torusCell n ×ˢ Ioo 0 1`, `v =ᵐ uLim` and `Dv =ᵐ dLim`!
  have hv_cyl_ae : ∀ a : Fin m, (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2 a) =ᵐ[μcyl] uLim a := by
    intro a
    have hG_prod : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂(μx.prod μt), p.1 ∈ torusCell n ∧ p.2 ∈ G := by
      have h1 : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂(μx.prod μt), p.1 ∈ torusCell n :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem hmeas_cell)
      have h2 : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂(μx.prod μt), p.2 ∈ G :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hG_ae
      exact h1.and h2
    rw [hprod_eq]
    filter_upwards [hG_prod] with p ⟨hx, htG⟩
    dsimp [v]
    rw [if_pos htG, wrapToCell_eq_of_mem hx]
  have hDv_cyl_ae : ∀ a j, (fun p : (Fin n → ℝ) × ℝ => Dv p.1 p.2 a j) =ᵐ[μcyl] (fun p => dLim p a j) := by
    intro a j
    filter_upwards [ae_restrict_mem hmeas_cyl] with p hp
    dsimp [Dv]
    rw [wrapToCell_eq_of_mem hp.1]
  -- Helper: `AEStronglyMeasurable` for finite vector/matrix from coordinates
  have hvec_meas : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → (Fin m → ℝ)},
      (∀ a, AEStronglyMeasurable (fun x => f x a) μ) → AEStronglyMeasurable f μ := by
    intro α _ μ f hf
    have heq : f = fun x => ∑ a : Fin m, f x a • (Pi.single a (1 : ℝ) : Fin m → ℝ) := by
      funext x a; simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ => (hf a).smul_const _
  have hmat_meas : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → Mat m n},
      (∀ a j, AEStronglyMeasurable (fun x => f x a j) μ) → AEStronglyMeasurable f μ := by
    intro α _ μ f hf
    have heq : f = fun x => ∑ a : Fin m, ∑ j : Fin n,
        f x a j • (Pi.single a (Pi.single j (1 : ℝ)) : Mat m n) := by
      funext x a j
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single a]
      · rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [hl]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro b _ hb; simp [hb]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ =>
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => (hf a j).smul_const _
  refine ⟨v, Dv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Periodicity of `v`
    intro t _
    exact comp_wrapToCell_periodic (fun y a =>
      if t ∈ G then uLim a (y, t) else (vSliceLp a t : (Fin n → ℝ) → ℝ) y)
  · -- Periodicity of `Dv`
    intro t _
    exact comp_wrapToCell_periodic (fun y a j => dLim (y, t) a j)
  · -- `v(·, t) ∈ L²(torusCell n)` for all `t ∈ [0, 1]`
    intro t ht
    have hv_t_mem : ∀ a : Fin m, MemLp (fun x => v x t a) 2 μx := fun a =>
      (Lp.memLp (vSliceLp a t)).ae_eq (hv_slice_ae t ht a).symm
    refine ⟨hvec_meas fun a => (hv_t_mem a).aestronglyMeasurable, ?_⟩
    unfold vecNormSq vecInner
    exact integrable_finsetSum Finset.univ fun a _ => (hv_t_mem a).integrable_mul (hv_t_mem a)
  · -- `C([0, 1]; L²(torusCell n))` continuity of `v`
    intro t ht ε hε
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨1, zero_lt_one, fun s _ _ => ?_⟩
      simpa [vecNormSq, vecInner] using hε
    · set r : ℝ := Real.sqrt (ε / ((m : ℝ) + 1))
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hε (by positivity))
      have hδ_each : ∀ a : Fin m, ∃ δ : ℝ, 0 < δ ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ → ‖vSliceLp a s - vSliceLp a t‖ < r := fun a => by
        obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp (hvSlice_cont a) t ht r hr_pos
        exact ⟨δ, hδ, fun s hs hst => by simpa [dist_eq_norm, Real.dist_eq] using hclose s hs hst⟩
      choose δa hδa_pos hδa using hδ_each
      have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _⟩
      let δ : ℝ := (Finset.univ.image δa).min' (Finset.image_nonempty.mpr hne_fin)
      have hδ_pos : 0 < δ := by
        obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp
          (Finset.min'_mem (Finset.univ.image δa) (Finset.image_nonempty.mpr hne_fin))
        dsimp [δ]; rw [← ha_eq]; exact hδa_pos a
      refine ⟨δ, hδ_pos, fun s hs hst => ?_⟩
      have hnorm_a : ∀ a : Fin m,
          ∫ x in torusCell n, (v x s a - v x t a) * (v x s a - v x t a) =
            ‖vSliceLp a s - vSliceLp a t‖ ^ 2 := fun a => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hv_slice_ae s hs a, hv_slice_ae t ht a,
          Lp.coeFn_sub (vSliceLp a s) (vSliceLp a t)] with x hxs hxt hsub
        change (v x s a - v x t a) * (v x s a - v x t a) =
          ((vSliceLp a s - vSliceLp a t : Lp ℝ 2 μx) : (Fin n → ℝ) → ℝ) x *
          ((vSliceLp a s - vSliceLp a t : Lp ℝ 2 μx) : (Fin n → ℝ) → ℝ) x
        rw [hsub, Pi.sub_apply, hxs, hxt]
      have hint_a : ∀ a : Fin m, IntegrableOn (fun x => (v x s a - v x t a) * (v x s a - v x t a))
          (torusCell n) volume := fun a => by
        have hm_s : MemLp (fun x => v x s a) 2 μx := (Lp.memLp (vSliceLp a s)).ae_eq (hv_slice_ae s hs a).symm
        have hm_t : MemLp (fun x => v x t a) 2 μx := (Lp.memLp (vSliceLp a t)).ae_eq (hv_slice_ae t ht a).symm
        exact (hm_s.sub hm_t).integrable_mul (hm_s.sub hm_t)
      have hsum_eq : ∫ x in torusCell n, vecNormSq (v x s - v x t) =
          ∑ a : Fin m, ‖vSliceLp a s - vSliceLp a t‖ ^ 2 := by
        unfold vecNormSq vecInner
        simp only [Pi.sub_apply]
        rw [integral_finsetSum Finset.univ fun a _ => hint_a a]
        exact Finset.sum_congr rfl fun a _ => hnorm_a a
      rw [hsum_eq]
      have hterm_lt : ∀ a : Fin m, ‖vSliceLp a s - vSliceLp a t‖ ^ 2 < ε / ((m : ℝ) + 1) := fun a => by
        have hδ_le : δ ≤ δa a :=
          Finset.min'_le (Finset.univ.image δa) (δa a) (Finset.mem_image_of_mem δa (Finset.mem_univ a))
        have hlt := hδa a s hs (lt_of_lt_of_le hst hδ_le)
        have hsq : ‖vSliceLp a s - vSliceLp a t‖ ^ 2 < r ^ 2 :=
          pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
        rwa [Real.sq_sqrt (div_nonneg hε.le (by positivity))] at hsq
      calc ∑ a : Fin m, ‖vSliceLp a s - vSliceLp a t‖ ^ 2
          < ∑ _a : Fin m, (ε / ((m : ℝ) + 1)) :=
            Finset.sum_lt_sum_of_nonempty hne_fin fun a _ => hterm_lt a
        _ = (m : ℝ) * (ε / ((m : ℝ) + 1)) := by simp
        _ < ε := by
            have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            rw [mul_div_assoc', div_lt_iff₀ hden]
            nlinarith
  · -- `AEStronglyMeasurable v` on cylinder
    exact hvec_meas fun a => ((huLim a).ae_eq (hv_cyl_ae a).symm).aestronglyMeasurable
  · -- `IntegrableOn vecNormSq v` on cylinder
    unfold vecNormSq vecInner
    exact integrable_finsetSum Finset.univ fun a _ =>
      ((huLim a).ae_eq (hv_cyl_ae a).symm).integrable_mul ((huLim a).ae_eq (hv_cyl_ae a).symm)
  · -- `AEStronglyMeasurable Dv` on cylinder
    exact hmat_meas fun a j => ((hdLim a j).ae_eq (hDv_cyl_ae a j).symm).aestronglyMeasurable
  · -- `IntegrableOn frobNormSq Dv` on cylinder
    unfold frobNormSq frobInner
    exact integrable_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun j _ =>
        ((hdLim a j).ae_eq (hDv_cyl_ae a j).symm).integrable_mul
          ((hdLim a j).ae_eq (hDv_cyl_ae a j).symm)
  · -- Distributional spatial gradient for a.e. `t ∈ (0, 1)`
    have hu_all : ∀ᵐ t ∂μt, ∀ a : Fin m, MemLp (fun x => uLim a (x, t)) 2 μx :=
      ae_all_iff.mpr hslice_u
    have hd_all : ∀ᵐ t ∂μt, ∀ a j, MemLp (fun x => dLim (x, t) a j) 2 μx :=
      ae_all_iff.mpr fun a => ae_all_iff.mpr fun j => hslice_d a j
    filter_upwards [hG_ae, hgrad_basis, hu_all, hd_all] with t htG hgrad hu_t hd_t ψ hψ hψ_per a j
    have hv_eq : ∀ x ∈ torusCell n, v x t a = uLim a (x, t) := fun x hx => by
      dsimp [v]; rw [if_pos htG, wrapToCell_eq_of_mem hx]
    have hDv_eq : ∀ x ∈ torusCell n, Dv x t a j = dLim (x, t) a j := fun x hx => by
      dsimp [Dv]; rw [wrapToCell_eq_of_mem hx]
    have hI1 : ∫ x in torusCell n, Dv x t a j * ψ x = ∫ x in torusCell n, dLim (x, t) a j * ψ x :=
      setIntegral_congr_fun hmeas_cell fun x hx => by rw [hDv_eq x hx]
    have hI2 : ∫ x in torusCell n, v x t a * partialX ψ j x =
        ∫ x in torusCell n, uLim a (x, t) * partialX ψ j x :=
      setIntegral_congr_fun hmeas_cell fun x hx => by rw [hv_eq x hx]
    rw [hI1, hI2]
    exact distributional_grad_of_basis j (hu_t a) (hd_t a j) (fun β => hgrad a j β) ψ hψ hψ_per
  · -- Initial trace `v(·, 0) =ᵐ v₀`
    have hae_coord : ∀ a : Fin m, (fun x => v x 0 a) =ᵐ[μx] (fun x => v₀ x a) := fun a => by
      have h1 := hv_slice_ae 0 (Set.left_mem_Icc.mpr zero_le_one) a
      rw [hvSlice0 a] at h1
      exact h1.trans (hv₀ a).coeFn_toLp
    filter_upwards [ae_all_iff.mpr hae_coord] with x hx
    exact funext hx
  · -- Distributional PDE on `torusCell n ×ˢ Ioo 0 1`
    intro φ hφ hφ_per hsupp
    have hL_eq : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          vecInner (fun a => uLim a p) (deriv (fun s => φ (p.1, s)) p.2) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hv_cyl_ae] with p hp
      unfold vecInner
      refine Finset.sum_congr rfl fun a _ => by rw [hp a]
    have hR_eq : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          frobInner (fluxOf F (Dv p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) =
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          frobInner (bLim p) (spatialGradAt (fun x => φ (x, p.2)) p.1) := by
      refine integral_congr_ae ?_
      filter_upwards [hminty, ae_restrict_mem hmeas_cyl] with p hmp hp
      have hDv_p : Dv p.1 p.2 = dLim p := by
        funext a j; dsimp [Dv]; rw [wrapToCell_eq_of_mem hp.1]
      rw [hDv_p, hmp]
    rw [hL_eq, hR_eq]
    exact hpde_lim φ hφ hφ_per hsupp

/-! ## 7. General Forward Energy Solution (Unshifting Constant Flux `DF(0)`) -/

/-- **Forward existence of an energy solution on `torusCell n × [0, 1]`** for ANY smooth
uniformly convex density `F` and ANY `L²` initial data `v₀`. -/
theorem forward_energy_solution {m n : ℕ} {lam Lam : ℝ} {F : Mat m n → ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam)
    (v₀ : (Fin n → ℝ) → (Fin m → ℝ))
    (hv₀_meas : AEStronglyMeasurable v₀ (volume.restrict (torusCell n)))
    (hv₀_int : IntegrableOn (fun x => vecNormSq (v₀ x)) (torusCell n) volume) :
    ∃ v : (Fin n → ℝ) → ℝ → (Fin m → ℝ),
      IsEnergySolutionOn m n F 0 1 v₀ v := by
  let A₀ : Mat m n := fluxOf F 0
  let linA : Mat m n →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun P => frobInner A₀ P
        map_add' := fun P Q => by
          unfold frobInner
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c P => by
          unfold frobInner
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring }
  let Ftilde : Mat m n → ℝ := fun P => F P - linA P
  have hFtilde_flux : ∀ P : Mat m n, fluxOf Ftilde P = fluxOf F P - A₀ := by
    intro P
    have hfd : fderiv ℝ Ftilde P = fderiv ℝ F P - linA := by
      have h1 := (hF.2.2.1.differentiable (by decide) P).hasFDerivAt
      have h2 := linA.hasFDerivAt (x := P)
      exact (h1.sub h2).fderiv
    funext a j
    show fderiv ℝ Ftilde P (Pi.single a (Pi.single j (1 : ℝ))) = fluxOf F P a j - A₀ a j
    rw [hfd]
    change fderiv ℝ F P (Pi.single a (Pi.single j (1 : ℝ))) - linA (Pi.single a (Pi.single j (1 : ℝ))) = _
    congr 1
    change frobInner A₀ (Pi.single a (Pi.single j (1 : ℝ))) = A₀ a j
    unfold frobInner
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro b _ hba
      exact Finset.sum_eq_zero fun l _ => by simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hFtilde_0 : fluxOf Ftilde 0 = 0 := by
    rw [hFtilde_flux 0]; simp [A₀]
  have hFtilde_uc : IsUniformlyConvexDensity m n Ftilde lam Lam := by
    refine ⟨hF.1, hF.2.1, hF.2.2.1.sub linA.contDiff, fun P V => ?_⟩
    have h2lin : iteratedFDeriv ℝ 2 (fun Q : Mat m n => linA Q) P = 0 := by
      have hfd1 : fderiv ℝ (fun Q : Mat m n => linA Q) = fun _ => linA :=
        funext fun Q => linA.hasFDerivAt (x := Q) |>.fderiv
      ext w
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply, hfd1]
      simp
    have h2sub : iteratedFDeriv ℝ 2 Ftilde P = iteratedFDeriv ℝ 2 F P := by
      have hF2 : ContDiffAt ℝ 2 F P := hF.2.2.1.contDiffAt.of_le (by decide)
      have hL2 : ContDiffAt ℝ 2 (fun Q : Mat m n => linA Q) P := (linA.contDiff (n := 2)).contDiffAt
      have hsum := iteratedFDeriv_sub_apply (i := 2) (x := P) hF2 hL2
      ext w
      change iteratedFDeriv ℝ 2 (F - fun Q => linA Q) P w = _
      rw [show iteratedFDeriv ℝ 2 (F - fun Q => linA Q) P w =
        iteratedFDeriv ℝ 2 F P w - iteratedFDeriv ℝ 2 (fun Q => linA Q) P w from
          congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Mat m n) ℝ => M w) hsum,
        h2lin]
      simp
    rw [h2sub]
    exact hF.2.2.2 P V
  obtain ⟨v, Du, hper_u, hper_Du, hu_L2, hu_cont, hu_meas, hu_int, hDu_meas, hDu_int,
    hdist_grad, hinit, hpde⟩ := forward_energy_solution_zero_flux hFtilde_uc hFtilde_0 v₀ hv₀_meas hv₀_int
  refine ⟨v, Du, hper_u, hper_Du, hu_L2, hu_cont, hu_meas, hu_int, hDu_meas, hDu_int,
    hdist_grad, hinit, fun φ hφ hφ_per hsupp => ?_⟩
  rw [hpde φ hφ hφ_per hsupp]
  -- Difference between `fluxOf Ftilde` and `fluxOf F` is constant `-A₀`, whose integral against `D_x φ` is 0!
  have hcompact_cell : IsCompact (closure (torusCell n)) := by
    have hsub : torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
      fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))
  have hcompact_cyl : IsCompact (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) :=
    hcompact_cell.prod isCompact_Icc
  have hcyl_sub : torusCell n ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono subset_closure Set.Ioo_subset_Icc_self
  have hmeas_cyl : MeasurableSet (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioo
  have hφa_all : ∀ a : Fin m, ContDiff ℝ ∞ (fun p => φ p a) :=
    fun a => contDiff_pi.mp hφ a
  have hdx_cont : ∀ a j, Continuous (fun p : (Fin n → ℝ) × ℝ => partialX (fun x => φ (x, p.2) a) j p.1) := by
    intro a j
    have heq : (fun p : (Fin n → ℝ) × ℝ => partialX (fun x => φ (x, p.2) a) j p.1) =
        fun p => fderiv ℝ (fun q => φ q a) p (Pi.single j (1 : ℝ), 0) := funext fun ⟨x, t⟩ => by
      unfold partialX
      dsimp only
      have hfd := ((hφa_all a).differentiable (by decide) (x, t)).hasFDerivAt
      have hpath : HasFDerivAt (fun y : Fin n → ℝ => (y, t))
          (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      have hcomp := hfd.comp x hpath
      rw [show (fun y : Fin n → ℝ => φ (y, t) a) = (fun p => φ p a) ∘ (fun y => (y, t)) from rfl,
        hcomp.fderiv]
      rfl
    rw [heq]
    exact ((hφa_all a).continuous_fderiv (by decide)).clm_apply continuous_const
  have hconst_zero : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
      frobInner A₀ (spatialGradAt (fun x => φ (x, p.2)) p.1) = 0 := by
    have hint_prod : Integrable
        (fun p : (Fin n → ℝ) × ℝ => frobInner A₀ (spatialGradAt (fun x => φ (x, p.2)) p.1))
        ((volume.restrict (torusCell n)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hc : Continuous (fun p : (Fin n → ℝ) × ℝ =>
          frobInner A₀ (spatialGradAt (fun x => φ (x, p.2)) p.1)) := by
        unfold frobInner spatialGradAt
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hdx_cont a j)
      exact (hc.continuousOn.integrableOn_compact hcompact_cyl).mono_set hcyl_sub
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint_prod]
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun t => ?_
    change ∫ x in torusCell n, frobInner A₀ (spatialGradAt (fun y => φ (y, t)) x) = 0
    unfold frobInner spatialGradAt
    have hint_x : ∀ a j, IntegrableOn (fun x => A₀ a j * partialX (fun y => φ (y, t) a) j x)
        (torusCell n) volume := fun a j =>
      (((continuous_const.mul ((hdx_cont a j).comp (continuous_id.prodMk continuous_const))).continuousOn).integrableOn_compact
        hcompact_cell).mono_set subset_closure
    rw [integral_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun j _ => hint_x a j]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ => hint_x a j]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul]
    have hφt_sm : ContDiff ℝ ∞ (fun y => φ (y, t) a) :=
      (hφa_all a).comp (contDiff_id.prodMk contDiff_const)
    have hφt_per : IsPeriodic2Pi n (fun y => φ (y, t) a) := fun x k => congrFun (hφ_per t x k) a
    have hibp1 := torusCell_ibp j hφt_sm hφt_per (g := fun _ => (1 : ℝ)) contDiff_const (fun _ _ => rfl)
    have h10 : ∀ x, partialX (fun _ : Fin n → ℝ => (1 : ℝ)) j x = 0 := fun x => by
      unfold partialX; simp
    simp only [mul_one, h10, mul_zero, integral_zero, neg_zero] at hibp1
    rw [hibp1, mul_zero]
  have hint_F : IntegrableOn
      (fun p : (Fin n → ℝ) × ℝ => frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))
      (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
    have hcont_f : Continuous (fluxOf F) :=
      continuous_pi fun a => continuous_pi fun j =>
        (hF.2.2.1.continuous_fderiv (by decide)).clm_apply continuous_const
    have hF_meas : AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => fluxOf F (Du p.1 p.2))
        (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) :=
      hcont_f.comp_aestronglyMeasurable hDu_meas
    have hDu_entry : ∀ a j, MemLp (fun p : (Fin n → ℝ) × ℝ => Du p.1 p.2 a j) 2
        (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := fun a j => by
      have hm : AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => Du p.1 p.2 a j)
          (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) :=
        (continuous_apply j).comp_aestronglyMeasurable
          ((continuous_apply a).comp_aestronglyMeasurable hDu_meas)
      refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
      refine hDu_int.mono' (hm.norm.pow 2) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs, sq]
      unfold frobNormSq frobInner
      exact (Finset.single_le_sum (f := fun l => Du p.1 p.2 a l * Du p.1 p.2 a l)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun b => ∑ l : Fin n, Du p.1 p.2 b l * Du p.1 p.2 b l)
          (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a))
    have hF_entry : ∀ a j, MemLp (fun p : (Fin n → ℝ) × ℝ => fluxOf F (Du p.1 p.2) a j) 2
        (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := fun a j => by
      have : IsFiniteMeasure (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := ⟨by
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
        exact ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top⟩
      have hm : AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => fluxOf F (Du p.1 p.2) a j)
          (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) :=
        (continuous_apply j).comp_aestronglyMeasurable
          ((continuous_apply a).comp_aestronglyMeasurable hF_meas)
      refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
      have hdom : IntegrableOn (fun p : (Fin n → ℝ) × ℝ =>
          2 * (A₀ a j) ^ 2 + 2 * Lam ^ 2 * frobNormSq (Du p.1 p.2))
          (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume :=
        (integrable_const _).add (hDu_int.const_mul (2 * Lam ^ 2))
      refine hdom.mono' (hm.norm.pow 2) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
      have hlip := (flux_monotone_and_lipschitz hF (Du p.1 p.2) 0).2
      rw [sub_zero] at hlip
      have hsingle : (fluxOf F (Du p.1 p.2) a j - A₀ a j) ^ 2 ≤
          frobNormSq (fluxOf F (Du p.1 p.2) - A₀) := by
        unfold frobNormSq frobInner
        rw [sq]
        exact (Finset.single_le_sum (f := fun l =>
            (fluxOf F (Du p.1 p.2) a l - A₀ a l) * (fluxOf F (Du p.1 p.2) a l - A₀ a l))
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun b => ∑ l : Fin n,
            (fluxOf F (Du p.1 p.2) b l - A₀ b l) * (fluxOf F (Du p.1 p.2) b l - A₀ b l))
            (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a))
      have hdiff_le : (fluxOf F (Du p.1 p.2) a j - A₀ a j) ^ 2 ≤ Lam ^ 2 * frobNormSq (Du p.1 p.2) :=
        hsingle.trans hlip
      nlinarith [sq_nonneg (fluxOf F (Du p.1 p.2) a j - 2 * A₀ a j)]
    have hdx_mem : ∀ a j, MemLp (fun p : (Fin n → ℝ) × ℝ => partialX (fun x => φ (x, p.2) a) j p.1) 2
        (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := fun a j => by
      have : IsFiniteMeasure (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := ⟨by
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
        exact ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top⟩
      obtain ⟨C, hC⟩ := hcompact_cyl.exists_bound_of_continuousOn (hdx_cont a j).continuousOn
      exact MemLp.of_bound (hdx_cont a j).aestronglyMeasurable C
        ((ae_restrict_mem hmeas_cyl).mono fun p hp => hC p (hcyl_sub hp))
    unfold frobInner spatialGradAt
    exact integrable_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun j _ => (hF_entry a j).integrable_mul (hdx_mem a j)
  have hint_A0 : IntegrableOn
      (fun p : (Fin n → ℝ) × ℝ => frobInner A₀ (spatialGradAt (fun x => φ (x, p.2)) p.1))
      (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
    have hc : Continuous (fun p : (Fin n → ℝ) × ℝ =>
        frobInner A₀ (spatialGradAt (fun x => φ (x, p.2)) p.1)) := by
      unfold frobInner spatialGradAt
      exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hdx_cont a j)
    exact (hc.continuousOn.integrableOn_compact hcompact_cyl).mono_set hcyl_sub
  have hsplit : (fun p : (Fin n → ℝ) × ℝ =>
      frobInner (fluxOf Ftilde (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)) =
      fun p => frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) -
        frobInner A₀ (spatialGradAt (fun x => φ (x, p.2)) p.1) := by
    funext p
    rw [hFtilde_flux]
    unfold frobInner
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsplit, integral_sub hint_F hint_A0, hconst_zero, sub_zero]

end ForwardEnergyFlow

end GradientFlowBlowup5D
