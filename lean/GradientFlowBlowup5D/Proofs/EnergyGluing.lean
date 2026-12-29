-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import GradientFlowBlowup5D.Proofs.EnergyUniqueness
public import GradientFlowBlowup5D.Proofs.FourierBasis
import Mathlib

/-!
# Gluing Energy Solutions Across $t = 0$ (Section 5.2, Part 2)

Given an energy solution `u` on `[-1, 0]` with initial trace `u₀` and a forward energy
solution `v` on `[0, 1]` with initial trace `u(·, 0)`, proves that their piecewise
concatenation `uExt` is an energy solution on `[-1, 1]` with initial trace `u₀`.
-/

@[expose] public section

open scoped ContDiff BigOperators
open MeasureTheory Set Filter Topology
open GradientFlowBlowup5D.FourierBasis

namespace GradientFlowBlowup5D

namespace EnergyGluing

/-! ## Smooth Time Ramp & Boundary Average Lemma -/

private noncomputable def ramp (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

private lemma ramp_smooth (a b : ℝ) : ContDiff ℝ ∞ (ramp a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma ramp_zero_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : ramp a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)

private lemma ramp_one_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : ramp a b t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (sub_pos.mpr hab)]; linarith)

private lemma ramp_nonneg (a b t : ℝ) : 0 ≤ ramp a b t :=
  Real.smoothTransition.nonneg _

private lemma ramp_le_one (a b t : ℝ) : ramp a b t ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma ramp_deriv_bound {a b : ℝ} (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc a b, |deriv (ramp a b) t| ≤ C / (b - a) := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd_cont : Continuous (deriv Real.smoothTransition) :=
    hst.continuous_deriv (by decide)
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hd_cont.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht => ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hy : (t - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le, (div_le_one hba).mpr (by linarith [ht.2])⟩
  have hd : HasDerivAt (ramp a b) (deriv Real.smoothTransition ((t - a) / (b - a)) * (1 / (b - a))) t :=
    ((hst.differentiable (by decide) _).hasDerivAt).comp t
      (((hasDerivAt_id t).sub_const a).div_const (b - a))
  rw [hd.deriv, abs_mul, abs_of_pos (one_div_pos.mpr hba)]
  have h1 : |deriv Real.smoothTransition ((t - a) / (b - a))| ≤ max M 1 := by
    have h := hM ((t - a) / (b - a)) hy
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  calc |deriv Real.smoothTransition ((t - a) / (b - a))| * (1 / (b - a))
      ≤ max M 1 * (1 / (b - a)) := mul_le_mul_of_nonneg_right h1 (one_div_pos.mpr hba).le
    _ = max M 1 / (b - a) := mul_one_div _ _

private lemma ramp_deriv_zero_of_not_mem {a b t : ℝ} (hab : a < b) (ht : t ∉ Set.Icc a b) :
    deriv (ramp a b) t = 0 := by
  rcases lt_or_ge t a with h | h
  · have he : ramp a b =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact ramp_zero_of_le hab (le_of_lt hs)
    rw [he.deriv_eq]; simp
  · have hbt : b < t := lt_of_not_ge fun h' => ht ⟨h, h'⟩
    have he : ramp a b =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hbt] with s hs
      exact ramp_one_of_ge hab (le_of_lt hs)
    rw [he.deriv_eq]; simp

private lemma ramp_deriv_integral {a b : ℝ} (hab : a < b) :
    ∫ t in Set.Ioo a b, deriv (ramp a b) t = 1 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((ramp_smooth a b).differentiable (by decide) t).hasDerivAt)
      ((ramp_smooth a b).continuous_deriv (by decide) |>.intervalIntegrable _ _),
    ramp_one_of_ge hab le_rfl, ramp_zero_of_le hab le_rfl, sub_zero]

private lemma ramp_average_error :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {c ε : ℝ},
      ContinuousOn f (Set.Icc a b) → 0 ≤ ε →
      (∀ t ∈ Set.Icc a b, |f t - c| ≤ ε) →
      |(∫ t in Set.Ioo a b, deriv (ramp a b) t * f t) - c| ≤ C * ε := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd_st : Continuous (deriv Real.smoothTransition) :=
    hst.continuous_deriv (by decide)
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hd_st.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {a b} hab {f} {c ε} hf_cont hε hclose => ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hd_cont : Continuous (deriv (ramp a b)) := (ramp_smooth a b).continuous_deriv (by decide)
  have hint_d : IntegrableOn (deriv (ramp a b)) (Set.Ioo a b) volume :=
    (hd_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_df : IntegrableOn (fun t => deriv (ramp a b) t * f t) (Set.Ioo a b) volume :=
    ((hd_cont.continuousOn.mul hf_cont).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hc_eq : c = ∫ t in Set.Ioo a b, deriv (ramp a b) t * c := by
    rw [integral_mul_const, ramp_deriv_integral hab, one_mul]
  have hsub : (∫ t in Set.Ioo a b, deriv (ramp a b) t * f t) - c =
      ∫ t in Set.Ioo a b, deriv (ramp a b) t * (f t - c) := by
    conv_lhs => rw [hc_eq]
    rw [← integral_sub hint_df (hint_d.mul_const c)]
    refine integral_congr_ae (Eventually.of_forall fun t => by ring)
  have hint_diff : IntegrableOn (fun t => deriv (ramp a b) t * (f t - c)) (Set.Ioo a b) volume :=
    (hint_df.sub (hint_d.mul_const c)).congr (Eventually.of_forall fun t => by
      change deriv (ramp a b) t * f t - deriv (ramp a b) t * c = deriv (ramp a b) t * (f t - c); ring)
  rw [hsub]
  calc |∫ t in Set.Ioo a b, deriv (ramp a b) t * (f t - c)|
      ≤ ∫ t in Set.Ioo a b, |deriv (ramp a b) t * (f t - c)| := abs_integral_le_integral_abs
    _ ≤ ∫ _t in Set.Ioo a b, (max M 1 / (b - a)) * ε := by
        refine integral_mono_ae hint_diff.abs
          (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hti := Set.Ioo_subset_Icc_self ht
        have hy : (t - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hti.1) hba.le, (div_le_one hba).mpr (by linarith [hti.2])⟩
        have hd : HasDerivAt (ramp a b) (deriv Real.smoothTransition ((t - a) / (b - a)) * (1 / (b - a))) t :=
          ((hst.differentiable (by decide) _).hasDerivAt).comp t
            (((hasDerivAt_id t).sub_const a).div_const (b - a))
        have hd_bd : |deriv (ramp a b) t| ≤ max M 1 / (b - a) := by
          rw [hd.deriv, abs_mul, abs_of_pos (one_div_pos.mpr hba)]
          have h1 : |deriv Real.smoothTransition ((t - a) / (b - a))| ≤ max M 1 := by
            have h := hM ((t - a) / (b - a)) hy
            rw [Real.norm_eq_abs] at h
            exact h.trans (le_max_left _ _)
          calc |deriv Real.smoothTransition ((t - a) / (b - a))| * (1 / (b - a))
              ≤ max M 1 * (1 / (b - a)) := mul_le_mul_of_nonneg_right h1 (one_div_pos.mpr hba).le
            _ = max M 1 / (b - a) := mul_one_div _ _
        rw [abs_mul]
        exact mul_le_mul hd_bd (hclose t hti) (abs_nonneg _) (by positivity)
    _ = max M 1 * ε := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal hba.le]
        field_simp [hba.ne']

/-! ## Helper: Continuity of Spatial Inner Product with a Smooth Test Function -/

private lemma pairing_continuousOn {m n : ℕ} {t₀ t₁ : ℝ}
    {u : (Fin n → ℝ) → ℝ → (Fin m → ℝ)}
    (hu_slice : ∀ t ∈ Set.Icc t₀ t₁,
      AEStronglyMeasurable (fun x => u x t) (volume.restrict (torusCell n)) ∧
      IntegrableOn (fun x => vecNormSq (u x t)) (torusCell n) volume)
    (hu_cont : ∀ t ∈ Set.Icc t₀ t₁, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc t₀ t₁, |s - t| < δ →
        ∫ x in torusCell n, vecNormSq (u x s - u x t) < ε)
    {φ : (Fin n → ℝ) × ℝ → (Fin m → ℝ)} (hφ : ContDiff ℝ ∞ φ) :
    ContinuousOn (fun t => ∫ x in torusCell n, vecInner (u x t) (φ (x, t))) (Set.Icc t₀ t₁) := by
  have hcompact_x : IsCompact (closure (torusCell n)) := by
    have hsub : torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
      fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))
  have hcompact_cyl : IsCompact (closure (torusCell n) ×ˢ Set.Icc t₀ t₁) :=
    hcompact_x.prod isCompact_Icc
  have hφ_unif : UniformContinuousOn φ (closure (torusCell n) ×ˢ Set.Icc t₀ t₁) :=
    hcompact_cyl.uniformContinuousOn_of_continuous hφ.continuous.continuousOn
  obtain ⟨Mφ, hMφ⟩ := hcompact_cyl.exists_bound_of_continuousOn
    (by
      have hc : Continuous (fun p : (Fin n → ℝ) × ℝ => Real.sqrt (vecNormSq (φ p))) :=
        Real.continuous_sqrt.comp (by
          unfold vecNormSq vecInner
          exact continuous_finsetSum _ fun a _ =>
            ((continuous_apply a).comp hφ.continuous).mul ((continuous_apply a).comp hφ.continuous))
      exact hc.continuousOn)
  set M : ℝ := max Mφ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bd : ∀ p ∈ closure (torusCell n) ×ˢ Set.Icc t₀ t₁,
      Real.sqrt (vecNormSq (φ p)) ≤ M := fun p hp => by
    have h1 := hMφ p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  -- Helper: Cauchy-Schwarz `|∫ vecInner a b| ≤ √(∫ vecNormSq a) * √(∫ vecNormSq b)`
  have hcs_vec : ∀ (a b : (Fin n → ℝ) → (Fin m → ℝ)),
      AEStronglyMeasurable a (volume.restrict (torusCell n)) →
      IntegrableOn (fun x => vecNormSq (a x)) (torusCell n) volume →
      AEStronglyMeasurable b (volume.restrict (torusCell n)) →
      IntegrableOn (fun x => vecNormSq (b x)) (torusCell n) volume →
      IntegrableOn (fun x => vecInner (a x) (b x)) (torusCell n) volume ∧
      |∫ x in torusCell n, vecInner (a x) (b x)| ≤
        Real.sqrt (∫ x in torusCell n, vecNormSq (a x)) *
        Real.sqrt (∫ x in torusCell n, vecNormSq (b x)) := by
    intro a b ha_m ha_i hb_m hb_i
    have ha_c : ∀ i : Fin m, MemLp (fun x => a x i) 2 (volume.restrict (torusCell n)) := fun i => by
      refine (memLp_two_iff_integrable_sq_norm ((continuous_apply i).comp_aestronglyMeasurable ha_m)).mpr ?_
      refine ha_i.mono' (((continuous_apply i).comp_aestronglyMeasurable ha_m).norm.pow 2) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs, sq]
      unfold vecNormSq vecInner
      exact Finset.single_le_sum (f := fun k => a x k * a x k) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have hb_c : ∀ i : Fin m, MemLp (fun x => b x i) 2 (volume.restrict (torusCell n)) := fun i => by
      refine (memLp_two_iff_integrable_sq_norm ((continuous_apply i).comp_aestronglyMeasurable hb_m)).mpr ?_
      refine hb_i.mono' (((continuous_apply i).comp_aestronglyMeasurable hb_m).norm.pow 2) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs, sq]
      unfold vecNormSq vecInner
      exact Finset.single_le_sum (f := fun k => b x k * b x k) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have hint_ab : IntegrableOn (fun x => vecInner (a x) (b x)) (torusCell n) volume :=
      integrable_finsetSum Finset.univ fun i _ => (ha_c i).integrable_mul (hb_c i)
    refine ⟨hint_ab, ?_⟩
    have hpt_cs : ∀ x, |vecInner (a x) (b x)| ≤ Real.sqrt (vecNormSq (a x)) * Real.sqrt (vecNormSq (b x)) := by
      intro x
      have h1 : (vecInner (a x) (b x)) ^ 2 ≤ vecNormSq (a x) * vecNormSq (b x) := by
        have h : (∑ i : Fin m, a x i * b x i) ^ 2 ≤
            (∑ i : Fin m, a x i ^ 2) * (∑ i : Fin m, b x i ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a x) (b x)
        simpa only [vecInner, vecNormSq, sq] using h
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by unfold vecNormSq vecInner; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]
      exact Real.sqrt_le_sqrt h1
    -- Use `∀ λ > 0, |∫ a·b| ≤ (λ/2) ∫ |a|² + (1/(2λ)) ∫ |b|²`!
    set A : ℝ := ∫ x in torusCell n, vecNormSq (a x)
    set B : ℝ := ∫ x in torusCell n, vecNormSq (b x)
    have hA_nn : 0 ≤ A := integral_nonneg fun x => by
      unfold vecNormSq vecInner; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hB_nn : 0 ≤ B := integral_nonneg fun x => by
      unfold vecNormSq vecInner; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have ham_gm : ∀ r : ℝ, 0 < r → |∫ x in torusCell n, vecInner (a x) (b x)| ≤
        (r / 2) * A + (1 / (2 * r)) * B := by
      intro r hr
      calc |∫ x in torusCell n, vecInner (a x) (b x)|
          ≤ ∫ x in torusCell n, |vecInner (a x) (b x)| := abs_integral_le_integral_abs
        _ ≤ ∫ x in torusCell n, ((r / 2) * vecNormSq (a x) + (1 / (2 * r)) * vecNormSq (b x)) := by
            refine integral_mono hint_ab.abs ((ha_i.const_mul _).add (hb_i.const_mul _)) fun x => ?_
            have h2 := hpt_cs x
            have hsq := sq_nonneg (Real.sqrt r * Real.sqrt (vecNormSq (a x)) -
              (Real.sqrt r)⁻¹ * Real.sqrt (vecNormSq (b x)))
            have h1a : (Real.sqrt r * Real.sqrt (vecNormSq (a x))) ^ 2 = r * vecNormSq (a x) := by
              rw [mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt (by
                unfold vecNormSq vecInner; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]
            have h1b : ((Real.sqrt r)⁻¹ * Real.sqrt (vecNormSq (b x))) ^ 2 = r⁻¹ * vecNormSq (b x) := by
              rw [mul_pow, inv_pow, Real.sq_sqrt hr.le, Real.sq_sqrt (by
                unfold vecNormSq vecInner; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]
            have hcancel : Real.sqrt r * (Real.sqrt r)⁻¹ = 1 :=
              mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne'
            have hcross : (Real.sqrt r * Real.sqrt (vecNormSq (a x))) *
                ((Real.sqrt r)⁻¹ * Real.sqrt (vecNormSq (b x))) =
                Real.sqrt (vecNormSq (a x)) * Real.sqrt (vecNormSq (b x)) := by
              calc _ = (Real.sqrt r * (Real.sqrt r)⁻¹) *
                    (Real.sqrt (vecNormSq (a x)) * Real.sqrt (vecNormSq (b x))) := by ring
                _ = _ := by rw [hcancel, one_mul]
            have hdiv : (1 : ℝ) / (2 * r) = r⁻¹ / 2 := by field_simp [hr.ne']
            have hhalf : r / 2 * vecNormSq (a x) + 1 / (2 * r) * vecNormSq (b x) -
                Real.sqrt (vecNormSq (a x)) * Real.sqrt (vecNormSq (b x)) =
                (1 / 2 : ℝ) * (Real.sqrt r * Real.sqrt (vecNormSq (a x)) -
                  (Real.sqrt r)⁻¹ * Real.sqrt (vecNormSq (b x))) ^ 2 := by
              have hexp : (Real.sqrt r * Real.sqrt (vecNormSq (a x)) -
                  (Real.sqrt r)⁻¹ * Real.sqrt (vecNormSq (b x))) ^ 2 =
                  (Real.sqrt r * Real.sqrt (vecNormSq (a x))) ^ 2 -
                  2 * ((Real.sqrt r * Real.sqrt (vecNormSq (a x))) *
                    ((Real.sqrt r)⁻¹ * Real.sqrt (vecNormSq (b x)))) +
                  ((Real.sqrt r)⁻¹ * Real.sqrt (vecNormSq (b x))) ^ 2 := by ring
              rw [hexp, h1a, h1b, hcross, hdiv]; ring
            nlinarith [h2, hsq, hhalf]
        _ = (r / 2) * A + (1 / (2 * r)) * B := by
            rw [integral_add (ha_i.const_mul _) (hb_i.const_mul _), integral_const_mul,
              integral_const_mul]
    by_cases hA0 : A = 0
    · rw [hA0, Real.sqrt_zero, zero_mul]
      by_contra hgt
      push_neg at hgt
      set I := |∫ x in torusCell n, vecInner (a x) (b x)|
      set r := (B + 1) / I
      have hr : 0 < r := div_pos (by linarith) hgt
      have h := ham_gm r hr
      rw [hA0, mul_zero, zero_add] at h
      have hsimp : 1 / (2 * r) * B = I * B / (2 * (B + 1)) := by
        dsimp [r]; field_simp [hgt.ne', (show B + 1 ≠ 0 by linarith)]
      rw [hsimp] at h
      have hlt : I * B / (2 * (B + 1)) < I := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    · by_cases hB0 : B = 0
      · rw [hB0, Real.sqrt_zero, mul_zero]
        by_contra hgt
        push_neg at hgt
        set I := |∫ x in torusCell n, vecInner (a x) (b x)|
        set r := I / (A + 1)
        have hr : 0 < r := div_pos hgt (by linarith)
        have h := ham_gm r hr
        rw [hB0, mul_zero, add_zero] at h
        have hsimp : r / 2 * A = I * A / (2 * (A + 1)) := by
          dsimp [r]; field_simp [show A + 1 ≠ 0 by linarith]
        rw [hsimp] at h
        have hlt : I * A / (2 * (A + 1)) < I := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        set r := Real.sqrt B / Real.sqrt A
        have hr : 0 < r := div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
        have h := ham_gm r hr
        have hsimp : (r / 2) * A + (1 / (2 * r)) * B = Real.sqrt A * Real.sqrt B := by
          dsimp [r]
          have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
          have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          field_simp [hsA, hsB]
          have h1 : Real.sqrt B ^ 2 * A + Real.sqrt A ^ 2 * B = 2 * A * B := by
            rw [Real.sq_sqrt hB_nn, Real.sq_sqrt hA_nn]; ring
          have h2 : 2 * (Real.sqrt A * Real.sqrt B) * (Real.sqrt A * Real.sqrt B) = 2 * A * B := by
            calc 2 * (Real.sqrt A * Real.sqrt B) * (Real.sqrt A * Real.sqrt B)
                = 2 * (Real.sqrt A ^ 2) * (Real.sqrt B ^ 2) := by ring
              _ = 2 * A * B := by rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
          linarith
        rwa [hsimp] at h
  -- Now prove `ContinuousOn` at any `t ∈ Icc t₀ t₁`
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  set Au : ℝ := Real.sqrt (∫ x in torusCell n, vecNormSq (u x t)) + 1
  have hAu_pos : 0 < Au := by dsimp [Au]; positivity
  have hvol_pos : 0 < volCell n := volCell_pos n
  -- Term 1: `|∫ (u s - u t) · φ(·, s)| ≤ √(∫ |u s - u t|²) * √(volCell n * M²)`
  set ε₁ : ℝ := (ε / (2 * (Real.sqrt (volCell n) * M + 1))) ^ 2
  have hε₁_pos : 0 < ε₁ := sq_pos_of_pos (div_pos hε (by positivity))
  obtain ⟨δ₁, hδ₁, hclose_u⟩ := hu_cont t ht ε₁ hε₁_pos
  -- Term 2: `|∫ u t · (φ(·, s) - φ(·, t))| ≤ √(∫ |u t|²) * √(∫ |φ(·, s) - φ(·, t)|²)`
  set η : ℝ := ε / (2 * Au * Real.sqrt (volCell n) * (Real.sqrt (m : ℝ) + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hφ_unif
  obtain ⟨δ₂, hδ₂, hclose_φ⟩ := hφ_unif η hη_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hst => ?_⟩
  rw [Real.dist_eq] at hst ⊢
  have hst1 : |s - t| < δ₁ := lt_of_lt_of_le hst (min_le_left _ _)
  have hst2 : |s - t| < δ₂ := lt_of_lt_of_le hst (min_le_right _ _)
  have hφ_mem : ∀ r ∈ Set.Icc t₀ t₁,
      AEStronglyMeasurable (fun x => φ (x, r)) (volume.restrict (torusCell n)) ∧
      IntegrableOn (fun x => vecNormSq (φ (x, r))) (torusCell n) volume := fun r hr => by
    have hc : Continuous (fun x => φ (x, r)) := hφ.continuous.comp (continuous_id.prodMk continuous_const)
    have hc_sq : Continuous (fun x => vecNormSq (φ (x, r))) := by
      unfold vecNormSq vecInner
      exact continuous_finsetSum _ fun a _ =>
        ((continuous_apply a).comp hc).mul ((continuous_apply a).comp hc)
    exact ⟨hc.aestronglyMeasurable,
      (hc_sq.continuousOn.integrableOn_compact hcompact_x).mono_set subset_closure⟩
  have hdiff_u_int : IntegrableOn (fun x => vecNormSq (u x s - u x t)) (torusCell n) volume := by
    have hpt : ∀ x, vecNormSq (u x s - u x t) ≤ 2 * vecNormSq (u x s) + 2 * vecNormSq (u x t) := fun x => by
      unfold vecNormSq vecInner
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      change (u x s a - u x t a) * (u x s a - u x t a) ≤
        2 * (u x s a * u x s a) + 2 * (u x t a * u x t a)
      nlinarith [sq_nonneg (u x s a + u x t a)]
    refine (((hu_slice s hs).2.const_mul 2).add ((hu_slice t ht).2.const_mul 2)).mono' ?_ ?_
    · have hm := (hu_slice s hs).1.sub (hu_slice t ht).1
      unfold vecNormSq vecInner
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ =>
        ((continuous_apply a).comp_aestronglyMeasurable hm).mul
          ((continuous_apply a).comp_aestronglyMeasurable hm)
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        unfold vecNormSq vecInner; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]
      exact hpt x
  have hdiff_φ_int : IntegrableOn (fun x => vecNormSq (φ (x, s) - φ (x, t))) (torusCell n) volume := by
    have hc : Continuous (fun x => φ (x, s) - φ (x, t)) :=
      (hφ.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (hφ.continuous.comp (continuous_id.prodMk continuous_const))
    have hc_sq : Continuous (fun x => vecNormSq (φ (x, s) - φ (x, t))) := by
      unfold vecNormSq vecInner
      exact continuous_finsetSum _ fun a _ =>
        ((continuous_apply a).comp hc).mul ((continuous_apply a).comp hc)
    exact (hc_sq.continuousOn.integrableOn_compact hcompact_x).mono_set subset_closure
  have hcs1 := hcs_vec (fun x => u x s - u x t) (fun x => φ (x, s))
    ((hu_slice s hs).1.sub (hu_slice t ht).1) hdiff_u_int (hφ_mem s hs).1 (hφ_mem s hs).2
  have hcs2 := hcs_vec (fun x => u x t) (fun x => φ (x, s) - φ (x, t))
    (hu_slice t ht).1 (hu_slice t ht).2
    ((hφ_mem s hs).1.sub (hφ_mem t ht).1) hdiff_φ_int
  have hint_s := (hcs_vec (fun x => u x s) (fun x => φ (x, s))
    (hu_slice s hs).1 (hu_slice s hs).2 (hφ_mem s hs).1 (hφ_mem s hs).2).1
  have hint_t := (hcs_vec (fun x => u x t) (fun x => φ (x, t))
    (hu_slice t ht).1 (hu_slice t ht).2 (hφ_mem t ht).1 (hφ_mem t ht).2).1
  have hsplit : (∫ x in torusCell n, vecInner (u x s) (φ (x, s))) -
      (∫ x in torusCell n, vecInner (u x t) (φ (x, t))) =
      (∫ x in torusCell n, vecInner (u x s - u x t) (φ (x, s))) +
      (∫ x in torusCell n, vecInner (u x t) (φ (x, s) - φ (x, t))) := by
    rw [← integral_sub hint_s hint_t, ← integral_add hcs1.1 hcs2.1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change vecInner (u x s) (φ (x, s)) - vecInner (u x t) (φ (x, t)) =
      vecInner (u x s - u x t) (φ (x, s)) + vecInner (u x t) (φ (x, s) - φ (x, t))
    unfold vecInner
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.sub_apply]; ring
  rw [hsplit]
  -- Bound Term 1 < ε / 2
  have ht1 : |∫ x in torusCell n, vecInner (u x s - u x t) (φ (x, s))| < ε / 2 := by
    have hφ_l2 : ∫ x in torusCell n, vecNormSq (φ (x, s)) ≤ volCell n * M ^ 2 := by
      calc ∫ x in torusCell n, vecNormSq (φ (x, s))
          ≤ ∫ _x in torusCell n, M ^ 2 := by
            refine integral_mono_ae (hφ_mem s hs).2
              (integrableOn_const (hs := (torusCell_volume_lt_top n).ne)) ?_
            filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with x hx
            have h1 := hM_bd (x, s) ⟨subset_closure hx, hs⟩
            have hnn : 0 ≤ vecNormSq (φ (x, s)) := by
              unfold vecNormSq vecInner; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
            nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (vecNormSq (φ (x, s)))]
        _ = volCell n * M ^ 2 := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, torusCell_volume_real]
    have hsq1 : Real.sqrt (∫ x in torusCell n, vecNormSq (u x s - u x t)) <
        ε / (2 * (Real.sqrt (volCell n) * M + 1)) := by
      have hlt := hclose_u s hs hst1
      have hnn : 0 ≤ ∫ x in torusCell n, vecNormSq (u x s - u x t) :=
        integral_nonneg fun x => by unfold vecNormSq vecInner; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hr : 0 ≤ ε / (2 * (Real.sqrt (volCell n) * M + 1)) := by positivity
      calc Real.sqrt (∫ x in torusCell n, vecNormSq (u x s - u x t))
          < Real.sqrt ε₁ := Real.sqrt_lt_sqrt hnn hlt
        _ = ε / (2 * (Real.sqrt (volCell n) * M + 1)) := Real.sqrt_sq hr
    have hsq2 : Real.sqrt (∫ x in torusCell n, vecNormSq (φ (x, s))) ≤ Real.sqrt (volCell n) * M := by
      calc Real.sqrt (∫ x in torusCell n, vecNormSq (φ (x, s)))
          ≤ Real.sqrt (volCell n * M ^ 2) := Real.sqrt_le_sqrt hφ_l2
        _ = Real.sqrt (volCell n) * M := by
            rw [Real.sqrt_mul hvol_pos.le, Real.sqrt_sq hM_pos.le]
    calc |∫ x in torusCell n, vecInner (u x s - u x t) (φ (x, s))|
        ≤ Real.sqrt (∫ x in torusCell n, vecNormSq (u x s - u x t)) *
            Real.sqrt (∫ x in torusCell n, vecNormSq (φ (x, s))) := hcs1.2
      _ ≤ Real.sqrt (∫ x in torusCell n, vecNormSq (u x s - u x t)) *
            (Real.sqrt (volCell n) * M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ < (ε / (2 * (Real.sqrt (volCell n) * M + 1))) * (Real.sqrt (volCell n) * M + 1) :=
          mul_lt_mul_of_pos_right hsq1 (by positivity)
      _ = ε / 2 := by
          have hne : Real.sqrt (volCell n) * M + 1 ≠ 0 := by positivity
          field_simp [hne]
  -- Bound Term 2 < ε / 2
  have ht2 : |∫ x in torusCell n, vecInner (u x t) (φ (x, s) - φ (x, t))| < ε / 2 := by
    have hdiff_l2 : ∫ x in torusCell n, vecNormSq (φ (x, s) - φ (x, t)) ≤
        volCell n * ((m : ℝ) * η ^ 2) := by
      calc ∫ x in torusCell n, vecNormSq (φ (x, s) - φ (x, t))
          ≤ ∫ _x in torusCell n, (m : ℝ) * η ^ 2 := by
            refine integral_mono_ae hdiff_φ_int
              (integrableOn_const (hs := (torusCell_volume_lt_top n).ne)) ?_
            filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with x hx
            have hdist_p : dist (x, s) (x, t) < δ₂ := by
              rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
              exact hst2
            have hclose_x := hclose_φ (x, s) ⟨subset_closure hx, hs⟩ (x, t) ⟨subset_closure hx, ht⟩ hdist_p
            unfold vecNormSq vecInner
            calc ∑ a : Fin m, (φ (x, s) a - φ (x, t) a) * (φ (x, s) a - φ (x, t) a)
                ≤ ∑ _a : Fin m, η ^ 2 := by
                  refine Finset.sum_le_sum fun a _ => ?_
                  have ha : |φ (x, s) a - φ (x, t) a| ≤ η := by
                    have h1 : ‖φ (x, s) a - φ (x, t) a‖ ≤ ‖φ (x, s) - φ (x, t)‖ :=
                      norm_le_pi_norm (φ (x, s) - φ (x, t)) a
                    rw [Real.norm_eq_abs] at h1
                    rw [dist_eq_norm] at hclose_x
                    exact h1.trans hclose_x.le
                  rw [← sq, ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) ha 2
              _ = (m : ℝ) * η ^ 2 := by simp
        _ = volCell n * ((m : ℝ) * η ^ 2) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, torusCell_volume_real]
    have hsq2 : Real.sqrt (∫ x in torusCell n, vecNormSq (φ (x, s) - φ (x, t))) ≤
        Real.sqrt (volCell n) * Real.sqrt (m : ℝ) * η := by
      calc Real.sqrt (∫ x in torusCell n, vecNormSq (φ (x, s) - φ (x, t)))
          ≤ Real.sqrt (volCell n * ((m : ℝ) * η ^ 2)) := Real.sqrt_le_sqrt hdiff_l2
        _ = Real.sqrt (volCell n) * (Real.sqrt (m : ℝ) * η) := by
            rw [Real.sqrt_mul hvol_pos.le, Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hη_pos.le]
        _ = Real.sqrt (volCell n) * Real.sqrt (m : ℝ) * η := by ring
    calc |∫ x in torusCell n, vecInner (u x t) (φ (x, s) - φ (x, t))|
        ≤ Real.sqrt (∫ x in torusCell n, vecNormSq (u x t)) *
            Real.sqrt (∫ x in torusCell n, vecNormSq (φ (x, s) - φ (x, t))) := hcs2.2
      _ ≤ Real.sqrt (∫ x in torusCell n, vecNormSq (u x t)) *
            (Real.sqrt (volCell n) * Real.sqrt (m : ℝ) * η) :=
          mul_le_mul_of_nonneg_left hsq2 (Real.sqrt_nonneg _)
      _ < Au * (Real.sqrt (volCell n) * (Real.sqrt (m : ℝ) + 1) * η) := by
          have h1 : Real.sqrt (∫ x in torusCell n, vecNormSq (u x t)) < Au := by dsimp [Au]; linarith
          have h2 : Real.sqrt (volCell n) * Real.sqrt (m : ℝ) * η <
              Real.sqrt (volCell n) * (Real.sqrt (m : ℝ) + 1) * η := by
            have : Real.sqrt (volCell n) * η > 0 := mul_pos (Real.sqrt_pos.mpr hvol_pos) hη_pos
            nlinarith
          have h3 : 0 ≤ Real.sqrt (volCell n) * Real.sqrt (m : ℝ) * η := by positivity
          nlinarith [Real.sqrt_nonneg (∫ x in torusCell n, vecNormSq (u x t))]
      _ = ε / 2 := by
          dsimp [η]
          have hne1 : Au ≠ 0 := hAu_pos.ne'
          have hne2 : Real.sqrt (volCell n) ≠ 0 := (Real.sqrt_pos.mpr hvol_pos).ne'
          have hne3 : Real.sqrt (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne1, hne2, hne3]
  calc |(∫ x in torusCell n, vecInner (u x s - u x t) (φ (x, s))) +
        (∫ x in torusCell n, vecInner (u x t) (φ (x, s) - φ (x, t)))|
      ≤ |∫ x in torusCell n, vecInner (u x s - u x t) (φ (x, s))| +
        |∫ x in torusCell n, vecInner (u x t) (φ (x, s) - φ (x, t))| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
    _ = ε := add_halves ε

/-! ## Gluing Theorem Across `t = 0` -/

/-- **Gluing across `t = 0` (Section 5.2)**: concatenating an energy solution `u` on `[-1, 0]`
and a forward energy solution `v` on `[0, 1]` with `v(·, 0) =ᵐ u(·, 0)` yields an energy
solution on `[-1, 1]` with the same initial trace at `t = -1`. -/
theorem glue_energy_solutions {m n : ℕ} {lam Lam : ℝ} {F : Mat m n → ℝ}
    {u₀ : (Fin n → ℝ) → (Fin m → ℝ)}
    {u v : (Fin n → ℝ) → ℝ → (Fin m → ℝ)}
    (hF : IsUniformlyConvexDensity m n F lam Lam)
    (hu : IsEnergySolution m n F u₀ u)
    (hv : IsEnergySolutionOn m n F 0 1 (fun x => u x 0) v) :
    ∃ uExt : (Fin n → ℝ) → ℝ → (Fin m → ℝ),
      IsEnergySolutionOn m n F (-1) 1 u₀ uExt := by
  obtain ⟨Du, hu_per, hDu_per, hu_slice, hu_cont, hu_meas, hu_int, hDu_meas, hDu_int,
    hu_grad, hu_init, hu_pde⟩ := hu
  obtain ⟨Dv, hv_per, hDv_per, hv_slice, hv_cont, hv_meas, hv_int, hDv_meas, hDv_int,
    hv_grad, hv_init, hv_pde⟩ := hv
  let uExt : (Fin n → ℝ) → ℝ → (Fin m → ℝ) := fun x t => if t ≤ 0 then u x t else v x t
  let DuExt : (Fin n → ℝ) → ℝ → Mat m n := fun x t => if t ≤ 0 then Du x t else Dv x t
  refine ⟨uExt, DuExt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Periodicity of uExt
  · intro t ht
    dsimp only [uExt]
    split_ifs with h
    · exact hu_per t ⟨ht.1, h⟩
    · exact hv_per t ⟨le_of_not_ge h, ht.2⟩
  -- 2. Periodicity of DuExt
  · intro t ht
    dsimp only [DuExt]
    split_ifs with h
    · exact hDu_per t ⟨ht.1, h⟩
    · exact hDv_per t ⟨le_of_not_ge h, ht.2⟩
  -- 3. Slice L² regularity
  · intro t ht
    dsimp only [uExt]
    split_ifs with h
    · exact hu_slice t ⟨ht.1, h⟩
    · exact hv_slice t ⟨le_of_not_ge h, ht.2⟩
  -- 4. Continuity in L² on [-1, 1]
  · intro t ht ε hε
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · obtain ⟨δ, hδ, hclose⟩ := hu_cont t ⟨ht.1, hlt.le⟩ ε hε
      refine ⟨min δ (-t), lt_min hδ (neg_pos.mpr hlt), fun s hs hst => ?_⟩
      have hs0 : s ≤ 0 := by
        have h1 : |s - t| < -t := lt_of_lt_of_le hst (min_le_right _ _)
        linarith [(abs_lt.mp h1).2]
      have hst' : |s - t| < δ := lt_of_lt_of_le hst (min_le_left _ _)
      have heq : ∀ x, uExt x s - uExt x t = u x s - u x t := fun x => by
        simp [uExt, hs0, hlt.le]
      simp_rw [heq]
      exact hclose s ⟨hs.1, hs0⟩ hst'
    · obtain ⟨δ₁, hδ₁, hclose₁⟩ := hu_cont 0 ⟨by norm_num, le_rfl⟩ ε hε
      obtain ⟨δ₂, hδ₂, hclose₂⟩ := hv_cont 0 ⟨le_rfl, zero_le_one⟩ ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hst => ?_⟩
      by_cases hs0 : s ≤ 0
      · have heq : ∀ x, uExt x s - uExt x 0 = u x s - u x 0 := fun x => by simp [uExt, hs0]
        simp_rw [heq]
        exact hclose₁ s ⟨hs.1, hs0⟩ (lt_of_lt_of_le hst (min_le_left _ _))
      · have hgt0 : 0 < s := lt_of_not_ge hs0
        have hae : (fun x => vecNormSq (uExt x s - uExt x 0)) =ᵐ[volume.restrict (torusCell n)]
            (fun x => vecNormSq (v x s - v x 0)) := by
          filter_upwards [hv_init] with x hx
          dsimp only [uExt]
          rw [if_neg hs0, if_pos le_rfl, hx]
        rw [integral_congr_ae hae]
        exact hclose₂ s ⟨hgt0.le, hs.2⟩ (lt_of_lt_of_le hst (min_le_right _ _))
    · obtain ⟨δ, hδ, hclose⟩ := hv_cont t ⟨hgt.le, ht.2⟩ ε hε
      refine ⟨min δ t, lt_min hδ hgt, fun s hs hst => ?_⟩
      have hs0 : ¬ s ≤ 0 := by
        have h1 : |s - t| < t := lt_of_lt_of_le hst (min_le_right _ _)
        linarith [(abs_lt.mp h1).1]
      have hst' : |s - t| < δ := lt_of_lt_of_le hst (min_le_left _ _)
      have heq : ∀ x, uExt x s - uExt x t = v x s - v x t := fun x => by
        simp [uExt, hs0, not_le.mpr hgt]
      simp_rw [heq]
      exact hclose s ⟨le_of_not_ge hs0, hs.2⟩ hst'
  -- Helper for splitting `Ioo (-1) 1` into `Ioo (-1) 0 ∪ Ioo 0 1` a.e.
  all_goals
    have hioo_ae : (Set.Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1) := by
      have hdiff : symmDiff (Set.Ioo (-1 : ℝ) 1) (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1) ⊆ {0} := by
        intro t ht
        simp only [Set.mem_symmDiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff] at ht ⊢
        rcases ht with ⟨⟨h1, h2⟩, hnot⟩ | ⟨h1 | h2, hnot⟩
        · by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hnot (Or.inl ⟨h1, hlt⟩)
          · exact hnot (Or.inr ⟨hgt, h2⟩)
        · exact absurd ⟨h1.1, by linarith [h1.2]⟩ hnot
        · exact absurd ⟨by linarith [h2.1], h2.2⟩ hnot
      rw [ae_eq_set]
      have h0 : volume (symmDiff (Set.Ioo (-1 : ℝ) 1)
          (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1)) = 0 :=
        measure_mono_null hdiff Real.volume_singleton
      exact ⟨measure_mono_null Set.subset_union_left h0,
        measure_mono_null Set.subset_union_right h0⟩
    have hcyl_ae : (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1) =ᵐ[volume]
        ((torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) ∪ (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := by
      have hdiff : symmDiff (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1)
          ((torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) ∪ (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) ⊆
          (torusCell n ×ˢ ({0} : Set ℝ)) := by
        rintro ⟨x, t⟩ ht
        simp only [Set.mem_symmDiff, Set.mem_prod, Set.mem_union, Set.mem_Ioo,
          Set.mem_singleton_iff] at ht ⊢
        rcases ht with ⟨⟨hx, h1, h2⟩, hnot⟩ | ⟨⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩, hnot⟩
        · refine ⟨hx, ?_⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hnot (Or.inl ⟨hx, h1, hlt⟩)
          · exact hnot (Or.inr ⟨hx, hgt, h2⟩)
        · exact absurd ⟨hx, h1, by linarith⟩ hnot
        · exact absurd ⟨hx, by linarith, h2⟩ hnot
      have h0 : volume (torusCell n ×ˢ ({0} : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      have hsym : volume (symmDiff (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1)
          ((torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) ∪ (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) = 0 :=
        measure_mono_null hdiff h0
      rw [ae_eq_set]
      exact ⟨measure_mono_null Set.subset_union_left hsym,
        measure_mono_null Set.subset_union_right hsym⟩
  -- 5. Joint AEStronglyMeasurable of uExt
  · rw [Measure.restrict_congr_set hcyl_ae]
    have hL : AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => uExt p.1 p.2)
        (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) := by
      refine hu_meas.congr ?_
      filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
        measurableSet_Ioo)] with p hp
      simp [uExt, hp.2.2.le]
    have hR : AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => uExt p.1 p.2)
        (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := by
      refine hv_meas.congr ?_
      filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
        measurableSet_Ioo)] with p hp
      simp [uExt, not_le.mpr hp.2.1]
    exact aestronglyMeasurable_union_iff.mpr ⟨hL, hR⟩
  -- 6. Joint IntegrableOn of vecNormSq ∘ uExt
  · unfold IntegrableOn
    rw [Measure.restrict_congr_set hcyl_ae]
    have hL : IntegrableOn (fun p : (Fin n → ℝ) × ℝ => vecNormSq (uExt p.1 p.2))
        (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
      refine hu_int.congr ?_
      filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
        measurableSet_Ioo)] with p hp
      simp [uExt, hp.2.2.le]
    have hR : IntegrableOn (fun p : (Fin n → ℝ) × ℝ => vecNormSq (uExt p.1 p.2))
        (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
      refine hv_int.congr ?_
      filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
        measurableSet_Ioo)] with p hp
      simp [uExt, not_le.mpr hp.2.1]
    exact hL.union hR
  -- 7. Joint AEStronglyMeasurable of DuExt
  · rw [Measure.restrict_congr_set hcyl_ae]
    have hL : AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => DuExt p.1 p.2)
        (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) := by
      refine hDu_meas.congr ?_
      filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
        measurableSet_Ioo)] with p hp
      simp [DuExt, hp.2.2.le]
    have hR : AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => DuExt p.1 p.2)
        (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := by
      refine hDv_meas.congr ?_
      filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
        measurableSet_Ioo)] with p hp
      simp [DuExt, not_le.mpr hp.2.1]
    exact aestronglyMeasurable_union_iff.mpr ⟨hL, hR⟩
  -- 8. Joint IntegrableOn of frobNormSq ∘ DuExt
  · unfold IntegrableOn
    rw [Measure.restrict_congr_set hcyl_ae]
    have hL : IntegrableOn (fun p : (Fin n → ℝ) × ℝ => frobNormSq (DuExt p.1 p.2))
        (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
      refine hDu_int.congr ?_
      filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
        measurableSet_Ioo)] with p hp
      simp [DuExt, hp.2.2.le]
    have hR : IntegrableOn (fun p : (Fin n → ℝ) × ℝ => frobNormSq (DuExt p.1 p.2))
        (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
      refine hDv_int.congr ?_
      filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
        measurableSet_Ioo)] with p hp
      simp [DuExt, not_le.mpr hp.2.1]
    exact hL.union hR
  -- 9. Distributional spatial gradient a.e. on Ioo (-1) 1
  · rw [Measure.restrict_congr_set hioo_ae]
    refine ae_mono (Measure.restrict_union_le _ _) (ae_add_measure_iff.mpr ⟨?_, ?_⟩)
    · filter_upwards [hu_grad, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      intro ψ hψ hψ_per a j
      simp only [uExt, DuExt, hmem.2.le, ite_true]
      exact ht ψ hψ hψ_per a j
    · filter_upwards [hv_grad, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      intro ψ hψ hψ_per a j
      simp only [uExt, DuExt, not_le.mpr hmem.1, ite_false]
      exact ht ψ hψ hψ_per a j
  -- 10. Initial trace at t = -1
  · filter_upwards [hu_init] with x hx
    dsimp only [uExt]
    rw [if_pos (by norm_num : (-1 : ℝ) ≤ 0)]
    exact hx
  -- 11. Distributional PDE on `torusCell n ×ˢ Ioo (-1) 1` via `ramp` cutoff around `t = 0`
  · intro φ hφ hφ_per ⟨a₀, b₀, ha₀, hab₀, hb₀, hsupp⟩
    -- Define `I_L(t) = ∫ u(x, t)·φ(x, t)` on `[-1, 0]` and `I_R(t) = ∫ v(x, t)·φ(x, t)` on `[0, 1]`
    let IL : ℝ → ℝ := fun t => ∫ x in torusCell n, vecInner (u x t) (φ (x, t))
    let IR : ℝ → ℝ := fun t => ∫ x in torusCell n, vecInner (v x t) (φ (x, t))
    have hIL_cont : ContinuousOn IL (Set.Icc (-1 : ℝ) 0) :=
      pairing_continuousOn hu_slice hu_cont hφ
    have hIR_cont : ContinuousOn IR (Set.Icc (0 : ℝ) 1) :=
      pairing_continuousOn hv_slice hv_cont hφ
    have hI0_eq : IL 0 = IR 0 := by
      dsimp only [IL, IR]
      refine integral_congr_ae ?_
      filter_upwards [hv_init] with x hx
      rw [hx]
    -- Compact bounds on `φ`, `deriv_t φ`, `spatialGradAt φ` on `closure (torusCell n) ×ˢ Icc (-1) 1`
    have hcompact_cyl : IsCompact (closure (torusCell n) ×ˢ Set.Icc (-1 : ℝ) 1) := by
      have hsub : torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
        fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
      exact ((isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
        (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))).prod isCompact_Icc
    have hdφt_cont : Continuous (fun p : (Fin n → ℝ) × ℝ => deriv (fun s => φ (p.1, s)) p.2) := by
      have hfd := hφ.continuous_fderiv (by decide)
      have heq : (fun p : (Fin n → ℝ) × ℝ => deriv (fun s => φ (p.1, s)) p.2) =
          fun p => fderiv ℝ φ p (0, (1 : ℝ)) := by
        funext p
        have hpath : HasDerivAt (fun s : ℝ => (p.1, s)) (0, (1 : ℝ)) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        exact ((hφ.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.2 hpath).deriv
      rw [heq]
      exact hfd.clm_apply continuous_const
    have hdφx_cont : Continuous (fun p : (Fin n → ℝ) × ℝ => spatialGradAt (fun x => φ (x, p.2)) p.1) := by
      have hfd := hφ.continuous_fderiv (by decide)
      rw [continuous_pi_iff]
      intro a
      rw [continuous_pi_iff]
      intro j
      have heq : (fun p : (Fin n → ℝ) × ℝ => spatialGradAt (fun x => φ (x, p.2)) p.1 a j) =
          fun p => (fderiv ℝ φ p (Pi.single j (1 : ℝ), (0 : ℝ))) a := by
        funext p
        unfold spatialGradAt partialX
        have h1 : HasFDerivAt (fun x => φ (x, p.2))
            ((fderiv ℝ φ p).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) p.1 :=
          (hφ.differentiable (by decide) p).hasFDerivAt.comp p.1
            ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
        have h2 : HasFDerivAt (fun x => φ (x, p.2) a)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a).comp
              ((fderiv ℝ φ p).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ))) p.1 :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a).hasFDerivAt.comp p.1 h1
        rw [h2.fderiv]
        rfl
      rw [heq]
      exact (continuous_apply a).comp (hfd.clm_apply continuous_const)
    -- Integrability of `vecInner uExt (∂_t φ)` and `frobInner (fluxOf F DuExt) (D_x φ)` on `(-1, 0)` and `(0, 1)`
    have hL_integrable :
        IntegrableOn (fun p : (Fin n → ℝ) × ℝ => vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2))
          (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume ∧
        IntegrableOn (fun p : (Fin n → ℝ) × ℝ =>
            frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))
          (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
      have hsubL : torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆ closure (torusCell n) ×ˢ Set.Icc (-1 : ℝ) 1 :=
        Set.prod_mono subset_closure (fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩)
      have hfinL : IsFiniteMeasure (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) := ⟨by
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
        exact ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top⟩
      constructor
      · refine integrable_finsetSum Finset.univ fun a _ => ?_
        have hu_a : MemLp (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2 a) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) := by
          refine (memLp_two_iff_integrable_sq_norm ((continuous_apply a).comp_aestronglyMeasurable hu_meas)).mpr ?_
          refine hu_int.mono' (((continuous_apply a).comp_aestronglyMeasurable hu_meas).norm.pow 2) ?_
          filter_upwards with p
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs, sq]
          unfold vecNormSq vecInner
          exact Finset.single_le_sum (f := fun k => u p.1 p.2 k * u p.1 p.2 k)
            (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
        obtain ⟨C, hC⟩ := hcompact_cyl.exists_bound_of_continuousOn
          ((continuous_apply a).comp hdφt_cont).continuousOn
        have hφ_a : MemLp (fun p : (Fin n → ℝ) × ℝ => deriv (fun s => φ (p.1, s)) p.2 a) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) :=
          MemLp.of_bound ((continuous_apply a).comp hdφt_cont).aestronglyMeasurable C
            ((ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioo)).mono
              fun p hp => hC p (hsubL hp))
        exact hu_a.integrable_mul hφ_a
      · refine integrable_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun j _ => ?_
        have hflux_m : MemLp (fun p : (Fin n → ℝ) × ℝ => fluxOf F (Du p.1 p.2) a j) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) := by
          have hfc : Continuous (fun M : Mat m n => fluxOf F M a j) :=
            ((hF.2.2.1.continuous_fderiv (by decide)).clm_apply continuous_const)
          refine (memLp_two_iff_integrable_sq_norm (hfc.comp_aestronglyMeasurable hDu_meas)).mpr ?_
          have hbd_int : IntegrableOn (fun p : (Fin n → ℝ) × ℝ =>
              2 * Lam ^ 2 * frobNormSq (Du p.1 p.2) + 2 * frobNormSq (fluxOf F 0))
              (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume :=
            (hDu_int.const_mul _).add (integrableOn_const (hs := by
              rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
              exact (ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top).ne))
          refine hbd_int.mono' ((hfc.comp_aestronglyMeasurable hDu_meas).norm.pow 2) ?_
          filter_upwards with p
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs, sq]
          have hlip := (flux_monotone_and_lipschitz hF (Du p.1 p.2) 0).2
          rw [sub_zero] at hlip
          have h1 : (fluxOf F (Du p.1 p.2) a j) * (fluxOf F (Du p.1 p.2) a j) ≤
              frobNormSq (fluxOf F (Du p.1 p.2)) := by
            unfold frobNormSq frobInner
            exact (Finset.single_le_sum (f := fun k => fluxOf F (Du p.1 p.2) a k * fluxOf F (Du p.1 p.2) a k)
              (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans
              (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a))
          have h2 : frobNormSq (fluxOf F (Du p.1 p.2)) ≤
              2 * frobNormSq (fluxOf F (Du p.1 p.2) - fluxOf F 0) + 2 * frobNormSq (fluxOf F 0) := by
            unfold frobNormSq frobInner
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun b _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun k _ => ?_
            simp only [Pi.sub_apply]
            nlinarith [sq_nonneg (fluxOf F (Du p.1 p.2) b k - 2 * fluxOf F 0 b k)]
          linarith
        obtain ⟨C, hC⟩ := hcompact_cyl.exists_bound_of_continuousOn
          ((continuous_apply j).comp ((continuous_apply a).comp hdφx_cont)).continuousOn
        have hφ_aj : MemLp (fun p : (Fin n → ℝ) × ℝ => spatialGradAt (fun x => φ (x, p.2)) p.1 a j) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) :=
          MemLp.of_bound ((continuous_apply j).comp ((continuous_apply a).comp hdφx_cont)).aestronglyMeasurable C
            ((ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioo)).mono
              fun p hp => hC p (hsubL hp))
        exact hflux_m.integrable_mul hφ_aj
    have hR_integrable :
        IntegrableOn (fun p : (Fin n → ℝ) × ℝ => vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2))
          (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume ∧
        IntegrableOn (fun p : (Fin n → ℝ) × ℝ =>
            frobInner (fluxOf F (Dv p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))
          (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
      have hsubR : torusCell n ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ closure (torusCell n) ×ˢ Set.Icc (-1 : ℝ) 1 :=
        Set.prod_mono subset_closure (fun t ht => ⟨by linarith [ht.1], ht.2.le⟩)
      have hfinR : IsFiniteMeasure (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := ⟨by
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
        exact ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top⟩
      constructor
      · refine integrable_finsetSum Finset.univ fun a _ => ?_
        have hv_a : MemLp (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2 a) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := by
          refine (memLp_two_iff_integrable_sq_norm ((continuous_apply a).comp_aestronglyMeasurable hv_meas)).mpr ?_
          refine hv_int.mono' (((continuous_apply a).comp_aestronglyMeasurable hv_meas).norm.pow 2) ?_
          filter_upwards with p
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs, sq]
          unfold vecNormSq vecInner
          exact Finset.single_le_sum (f := fun k => v p.1 p.2 k * v p.1 p.2 k)
            (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
        obtain ⟨C, hC⟩ := hcompact_cyl.exists_bound_of_continuousOn
          ((continuous_apply a).comp hdφt_cont).continuousOn
        have hφ_a : MemLp (fun p : (Fin n → ℝ) × ℝ => deriv (fun s => φ (p.1, s)) p.2 a) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) :=
          MemLp.of_bound ((continuous_apply a).comp hdφt_cont).aestronglyMeasurable C
            ((ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioo)).mono
              fun p hp => hC p (hsubR hp))
        exact hv_a.integrable_mul hφ_a
      · refine integrable_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun j _ => ?_
        have hflux_m : MemLp (fun p : (Fin n → ℝ) × ℝ => fluxOf F (Dv p.1 p.2) a j) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := by
          have hfc : Continuous (fun M : Mat m n => fluxOf F M a j) :=
            ((hF.2.2.1.continuous_fderiv (by decide)).clm_apply continuous_const)
          refine (memLp_two_iff_integrable_sq_norm (hfc.comp_aestronglyMeasurable hDv_meas)).mpr ?_
          have hbd_int : IntegrableOn (fun p : (Fin n → ℝ) × ℝ =>
              2 * Lam ^ 2 * frobNormSq (Dv p.1 p.2) + 2 * frobNormSq (fluxOf F 0))
              (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume :=
            (hDv_int.const_mul _).add (integrableOn_const (hs := by
              rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
              exact (ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top).ne))
          refine hbd_int.mono' ((hfc.comp_aestronglyMeasurable hDv_meas).norm.pow 2) ?_
          filter_upwards with p
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs, sq]
          have hlip := (flux_monotone_and_lipschitz hF (Dv p.1 p.2) 0).2
          rw [sub_zero] at hlip
          have h1 : (fluxOf F (Dv p.1 p.2) a j) * (fluxOf F (Dv p.1 p.2) a j) ≤
              frobNormSq (fluxOf F (Dv p.1 p.2)) := by
            unfold frobNormSq frobInner
            exact (Finset.single_le_sum (f := fun k => fluxOf F (Dv p.1 p.2) a k * fluxOf F (Dv p.1 p.2) a k)
              (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans
              (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a))
          have h2 : frobNormSq (fluxOf F (Dv p.1 p.2)) ≤
              2 * frobNormSq (fluxOf F (Dv p.1 p.2) - fluxOf F 0) + 2 * frobNormSq (fluxOf F 0) := by
            unfold frobNormSq frobInner
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun b _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun k _ => ?_
            simp only [Pi.sub_apply]
            nlinarith [sq_nonneg (fluxOf F (Dv p.1 p.2) b k - 2 * fluxOf F 0 b k)]
          linarith
        obtain ⟨C, hC⟩ := hcompact_cyl.exists_bound_of_continuousOn
          ((continuous_apply j).comp ((continuous_apply a).comp hdφx_cont)).continuousOn
        have hφ_aj : MemLp (fun p : (Fin n → ℝ) × ℝ => spatialGradAt (fun x => φ (x, p.2)) p.1 a j) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) :=
          MemLp.of_bound ((continuous_apply j).comp ((continuous_apply a).comp hdφx_cont)).aestronglyMeasurable C
            ((ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioo)).mono
              fun p hp => hC p (hsubR hp))
        exact hflux_m.integrable_mul hφ_aj
    -- Now test `hu_pde` with `φL k` and `hv_pde` with `φR k` for `δ k = 1 / (k + 4)`
    let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 4)
    have hδ_pos : ∀ k, 0 < δ k := fun k => by dsimp [δ]; positivity
    have hδ_lt : ∀ k, 2 * δ k < 1 := fun k => by
      dsimp [δ]
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    let χL : ℕ → ℝ → ℝ := fun k t => 1 - ramp (-2 * δ k) (-δ k) t
    let χR : ℕ → ℝ → ℝ := fun k t => ramp (δ k) (2 * δ k) t
    have heq_k : ∀ k : ℕ,
        (∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
            χL k p.2 * vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)) -
          (∫ t in Set.Ioo (-2 * δ k) (-δ k), deriv (ramp (-2 * δ k) (-δ k)) t * IL t) +
        ((∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            χR k p.2 * vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)) +
          (∫ t in Set.Ioo (δ k) (2 * δ k), deriv (ramp (δ k) (2 * δ k)) t * IR t)) =
        (∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
            χL k p.2 * frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)) +
        (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            χR k p.2 * frobInner (fluxOf F (Dv p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)) := by
      intro k
      have hL_hab : -2 * δ k < -δ k := by linarith [hδ_pos k]
      have hR_hab : δ k < 2 * δ k := by linarith [hδ_pos k]
      let φL : (Fin n → ℝ) × ℝ → (Fin m → ℝ) := fun p => χL k p.2 • φ p
      let φR : (Fin n → ℝ) × ℝ → (Fin m → ℝ) := fun p => χR k p.2 • φ p
      have hφL_sm : ContDiff ℝ ∞ φL :=
        ((contDiff_const.sub (ramp_smooth _ _)).comp contDiff_snd).smul hφ
      have hφR_sm : ContDiff ℝ ∞ φR :=
        ((ramp_smooth _ _).comp contDiff_snd).smul hφ
      have hφL_per : ∀ t, IsPeriodic2Pi n (fun x => φL (x, t)) := fun t x m => by
        dsimp [φL]; congr 1; exact hφ_per t x m
      have hφR_per : ∀ t, IsPeriodic2Pi n (fun x => φR (x, t)) := fun t x m => by
        dsimp [φR]; congr 1; exact hφ_per t x m
      have hφL_supp : ∃ a b : ℝ, -1 < a ∧ a ≤ b ∧ b < 0 ∧ ∀ x t, t ∉ Set.Icc a b → φL (x, t) = 0 := by
        refine ⟨min a₀ (-δ k), -δ k, lt_min ha₀ (by linarith [hδ_lt k]), min_le_right _ _,
          by linarith [hδ_pos k], fun x t ht => ?_⟩
        by_cases hgt : -δ k < t
        · dsimp [φL, χL]; rw [ramp_one_of_ge hL_hab hgt.le, sub_self, zero_smul]
        · have hlt : t < a₀ := by
            have hle : t ≤ -δ k := not_lt.mp hgt
            by_contra hge
            exact ht ⟨le_trans (min_le_left _ _) (not_lt.mp hge), hle⟩
          have hnot : t ∉ Set.Icc a₀ b₀ := fun h => absurd h.1 (not_le.mpr hlt)
          simp [φL, hsupp x t hnot]
      have hφR_supp : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ ∀ x t, t ∉ Set.Icc a b → φR (x, t) = 0 := by
        refine ⟨δ k, max b₀ (δ k), hδ_pos k, le_max_right _ _, max_lt hb₀ (by linarith [hδ_lt k]),
          fun x t ht => ?_⟩
        by_cases hlt : t < δ k
        · simp [φR, χR, ramp_zero_of_le hR_hab hlt.le]
        · have hgt : b₀ < t := by
            have hge : δ k ≤ t := not_lt.mp hlt
            by_contra hle
            exact ht ⟨hge, le_trans (not_lt.mp hle) (le_max_left _ _)⟩
          have hnot : t ∉ Set.Icc a₀ b₀ := fun h => absurd h.2 (not_le.mpr hgt)
          simp [φR, hsupp x t hnot]
      have hpdeL := hu_pde φL hφL_sm hφL_per hφL_supp
      have hpdeR := hv_pde φR hφR_sm hφR_per hφR_supp
      -- Expand spatial gradients of `φL`, `φR`
      have hgradL : ∀ (x : Fin n → ℝ) (t : ℝ),
          frobInner (fluxOf F (Du x t)) (spatialGradAt (fun y => φL (y, t)) x) =
          χL k t * frobInner (fluxOf F (Du x t)) (spatialGradAt (fun y => φ (y, t)) x) := by
        intro x t
        unfold frobInner spatialGradAt partialX φL
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hf : HasFDerivAt (fun y => χL k t * φ (y, t) a)
            (χL k t • fderiv ℝ (fun y => φ (y, t) a) x) x :=
          ((contDiff_apply ℝ (fun _ : Fin m => ℝ) a).comp
            (hφ.comp (contDiff_id.prodMk contDiff_const)) |>.differentiable (by decide) x).hasFDerivAt.const_mul _
        change fluxOf F (Du x t) a j * fderiv ℝ (fun y => χL k t * φ (y, t) a) x (Pi.single j 1) = _
        rw [hf.fderiv]
        change fluxOf F (Du x t) a j * (χL k t * fderiv ℝ (fun y => φ (y, t) a) x (Pi.single j 1)) = _
        ring
      have hgradR : ∀ (x : Fin n → ℝ) (t : ℝ),
          frobInner (fluxOf F (Dv x t)) (spatialGradAt (fun y => φR (y, t)) x) =
          χR k t * frobInner (fluxOf F (Dv x t)) (spatialGradAt (fun y => φ (y, t)) x) := by
        intro x t
        unfold frobInner spatialGradAt partialX φR
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hf : HasFDerivAt (fun y => χR k t * φ (y, t) a)
            (χR k t • fderiv ℝ (fun y => φ (y, t) a) x) x :=
          ((contDiff_apply ℝ (fun _ : Fin m => ℝ) a).comp
            (hφ.comp (contDiff_id.prodMk contDiff_const)) |>.differentiable (by decide) x).hasFDerivAt.const_mul _
        change fluxOf F (Dv x t) a j * fderiv ℝ (fun y => χR k t * φ (y, t) a) x (Pi.single j 1) = _
        rw [hf.fderiv]
        change fluxOf F (Dv x t) a j * (χR k t * fderiv ℝ (fun y => φ (y, t) a) x (Pi.single j 1)) = _
        ring
      -- Expand time derivatives of `φL`, `φR`
      have hdtL : ∀ (x : Fin n → ℝ) (t : ℝ),
          vecInner (u x t) (deriv (fun s => φL (x, s)) t) =
          χL k t * vecInner (u x t) (deriv (fun s => φ (x, s)) t) -
          deriv (ramp (-2 * δ k) (-δ k)) t * vecInner (u x t) (φ (x, t)) := by
        intro x t
        have hdχ : HasDerivAt (χL k) (-deriv (ramp (-2 * δ k) (-δ k)) t) t := by
          simpa [χL] using ((ramp_smooth (-2 * δ k) (-δ k)).differentiable (by decide) t).hasDerivAt.const_sub 1
        have hdφ : HasDerivAt (fun s => φ (x, s)) (deriv (fun s => φ (x, s)) t) t :=
          ((hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) t).hasDerivAt
        have hsm := (hdχ.smul hdφ).deriv
        change vecInner (u x t) (deriv (χL k • fun s => φ (x, s)) t) = _
        rw [hsm]
        unfold vecInner
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      have hdtR : ∀ (x : Fin n → ℝ) (t : ℝ),
          vecInner (v x t) (deriv (fun s => φR (x, s)) t) =
          χR k t * vecInner (v x t) (deriv (fun s => φ (x, s)) t) +
          deriv (ramp (δ k) (2 * δ k)) t * vecInner (v x t) (φ (x, t)) := by
        intro x t
        have hdχ : HasDerivAt (χR k) (deriv (ramp (δ k) (2 * δ k)) t) t :=
          ((ramp_smooth (δ k) (2 * δ k)).differentiable (by decide) t).hasDerivAt
        have hdφ : HasDerivAt (fun s => φ (x, s)) (deriv (fun s => φ (x, s)) t) t :=
          ((hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) t).hasDerivAt
        have hsm := (hdχ.smul hdφ).deriv
        change vecInner (v x t) (deriv (χR k • fun s => φ (x, s)) t) = _
        rw [hsm]
        unfold vecInner
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      -- Integrability of the two summands in `hdtL` and `hdtR`
      have hint_L1 : IntegrableOn
          (fun p : (Fin n → ℝ) × ℝ => χL k p.2 * vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2))
          (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
        refine hL_integrable.1.norm.mono'
          ((((contDiff_const.sub (ramp_smooth _ _)).continuous.comp continuous_snd).aestronglyMeasurable).mul
            hL_integrable.1.aestronglyMeasurable) ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hχb : |χL k p.2| ≤ 1 := by
          rw [abs_le]; dsimp [χL]
          exact ⟨by linarith [ramp_le_one (-2 * δ k) (-δ k) p.2], by linarith [ramp_nonneg (-2 * δ k) (-δ k) p.2]⟩
        calc |χL k p.2| * |vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)|
            ≤ 1 * |vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)| :=
              mul_le_mul_of_nonneg_right hχb (abs_nonneg _)
          _ = _ := one_mul _
      have hint_L2 : IntegrableOn
          (fun p : (Fin n → ℝ) × ℝ => deriv (ramp (-2 * δ k) (-δ k)) p.2 * vecInner (u p.1 p.2) (φ p))
          (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume := by
        have hfinL : IsFiniteMeasure (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) := ⟨by
          rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
          exact ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top⟩
        have hsubL : torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆ closure (torusCell n) ×ˢ Set.Icc (-1 : ℝ) 1 :=
          Set.prod_mono subset_closure (fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩)
        have hcont_g : Continuous (fun p : (Fin n → ℝ) × ℝ => deriv (ramp (-2 * δ k) (-δ k)) p.2 • φ p) :=
          (((ramp_smooth _ _).continuous_deriv (by decide)).comp continuous_snd).smul hφ.continuous
        have heq_f : (fun p : (Fin n → ℝ) × ℝ => deriv (ramp (-2 * δ k) (-δ k)) p.2 * vecInner (u p.1 p.2) (φ p)) =
            fun p => ∑ a : Fin m, u p.1 p.2 a * (deriv (ramp (-2 * δ k) (-δ k)) p.2 * φ p a) := by
          funext p; unfold vecInner; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [heq_f]
        refine integrable_finsetSum Finset.univ fun a _ => ?_
        have hu_a : MemLp (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2 a) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) := by
          refine (memLp_two_iff_integrable_sq_norm ((continuous_apply a).comp_aestronglyMeasurable hu_meas)).mpr ?_
          refine hu_int.mono' (((continuous_apply a).comp_aestronglyMeasurable hu_meas).norm.pow 2) ?_
          filter_upwards with p
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs, sq]
          unfold vecNormSq vecInner
          exact Finset.single_le_sum (f := fun b => u p.1 p.2 b * u p.1 p.2 b)
            (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
        obtain ⟨C, hC⟩ := hcompact_cyl.exists_bound_of_continuousOn
          ((continuous_apply a).comp hcont_g).continuousOn
        have hg_a : MemLp (fun p : (Fin n → ℝ) × ℝ => deriv (ramp (-2 * δ k) (-δ k)) p.2 * φ p a) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0)) :=
          MemLp.of_bound ((continuous_apply a).comp hcont_g).aestronglyMeasurable C
            ((ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioo)).mono
              fun p hp => by simpa [Pi.smul_apply, smul_eq_mul] using hC p (hsubL hp))
        exact hu_a.integrable_mul hg_a
      have hint_R1 : IntegrableOn
          (fun p : (Fin n → ℝ) × ℝ => χR k p.2 * vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2))
          (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
        refine hR_integrable.1.norm.mono'
          ((((ramp_smooth _ _).continuous.comp continuous_snd).aestronglyMeasurable).mul
            hR_integrable.1.aestronglyMeasurable) ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hχb : |χR k p.2| ≤ 1 := by
          rw [abs_le]; dsimp [χR]
          exact ⟨by linarith [ramp_nonneg (δ k) (2 * δ k) p.2], ramp_le_one (δ k) (2 * δ k) p.2⟩
        calc |χR k p.2| * |vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)|
            ≤ 1 * |vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)| :=
              mul_le_mul_of_nonneg_right hχb (abs_nonneg _)
          _ = _ := one_mul _
      have hint_R2 : IntegrableOn
          (fun p : (Fin n → ℝ) × ℝ => deriv (ramp (δ k) (2 * δ k)) p.2 * vecInner (v p.1 p.2) (φ p))
          (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
        have hfinR : IsFiniteMeasure (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := ⟨by
          rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
          exact ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top⟩
        have hsubR : torusCell n ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ closure (torusCell n) ×ˢ Set.Icc (-1 : ℝ) 1 :=
          Set.prod_mono subset_closure (fun t ht => ⟨by linarith [ht.1], ht.2.le⟩)
        have hcont_g : Continuous (fun p : (Fin n → ℝ) × ℝ => deriv (ramp (δ k) (2 * δ k)) p.2 • φ p) :=
          (((ramp_smooth _ _).continuous_deriv (by decide)).comp continuous_snd).smul hφ.continuous
        have heq_f : (fun p : (Fin n → ℝ) × ℝ => deriv (ramp (δ k) (2 * δ k)) p.2 * vecInner (v p.1 p.2) (φ p)) =
            fun p => ∑ a : Fin m, v p.1 p.2 a * (deriv (ramp (δ k) (2 * δ k)) p.2 * φ p a) := by
          funext p; unfold vecInner; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [heq_f]
        refine integrable_finsetSum Finset.univ fun a _ => ?_
        have hv_a : MemLp (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2 a) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := by
          refine (memLp_two_iff_integrable_sq_norm ((continuous_apply a).comp_aestronglyMeasurable hv_meas)).mpr ?_
          refine hv_int.mono' (((continuous_apply a).comp_aestronglyMeasurable hv_meas).norm.pow 2) ?_
          filter_upwards with p
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs, sq]
          unfold vecNormSq vecInner
          exact Finset.single_le_sum (f := fun b => v p.1 p.2 b * v p.1 p.2 b)
            (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
        obtain ⟨C, hC⟩ := hcompact_cyl.exists_bound_of_continuousOn
          ((continuous_apply a).comp hcont_g).continuousOn
        have hg_a : MemLp (fun p : (Fin n → ℝ) × ℝ => deriv (ramp (δ k) (2 * δ k)) p.2 * φ p a) 2
            (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) :=
          MemLp.of_bound ((continuous_apply a).comp hcont_g).aestronglyMeasurable C
            ((ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioo)).mono
              fun p hp => by simpa [Pi.smul_apply, smul_eq_mul] using hC p (hsubR hp))
        exact hv_a.integrable_mul hg_a
      -- Evaluate the boundary integrals by Fubini + support of `deriv ramp`
      have hbdL : ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
            deriv (ramp (-2 * δ k) (-δ k)) p.2 * vecInner (u p.1 p.2) (φ p) =
          ∫ t in Set.Ioo (-2 * δ k) (-δ k), deriv (ramp (-2 * δ k) (-δ k)) t * IL t := by
        have hi : Integrable (fun p : (Fin n → ℝ) × ℝ =>
              deriv (ramp (-2 * δ k) (-δ k)) p.2 * vecInner (u p.1 p.2) (φ p))
            ((volume.restrict (torusCell n)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 0))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_L2
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
        have hpull : ∀ t : ℝ, (∫ x in torusCell n, deriv (ramp (-2 * δ k) (-δ k)) t * vecInner (u x t) (φ (x, t))) =
            deriv (ramp (-2 * δ k) (-δ k)) t * IL t := fun t => integral_const_mul _ _
        simp_rw [hpull]
        have hsub_i : Set.Ioo (-2 * δ k) (-δ k) ⊆ Set.Ioo (-1 : ℝ) 0 :=
          fun t ht => ⟨by linarith [hδ_lt k, ht.1], by linarith [hδ_pos k, ht.2]⟩
        have hae_supp : Set.indicator (Set.Ioo (-2 * δ k) (-δ k))
            (fun t => deriv (ramp (-2 * δ k) (-δ k)) t * IL t) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 0)]
            (fun t => deriv (ramp (-2 * δ k) (-δ k)) t * IL t) := by
          have hae_pts : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 0)),
              t ≠ -2 * δ k ∧ t ≠ -δ k := by
            have h1 : volume ({-2 * δ k, -δ k} : Set ℝ) = 0 := by
              rw [Set.insert_eq, measure_union_null Real.volume_singleton Real.volume_singleton]
            have h2 : (volume.restrict (Set.Ioo (-1 : ℝ) 0)) ({-2 * δ k, -δ k} : Set ℝ) = 0 :=
              le_antisymm ((Measure.restrict_apply_le _ _).trans h1.le) bot_le
            rw [ae_iff]
            refine measure_mono_null (fun t ht => ?_) h2
            simp only [Set.mem_ofPred_eq, not_and_or, not_not] at ht
            simpa using ht
          filter_upwards [hae_pts] with t ⟨hne1, hne2⟩
          by_cases hmem : t ∈ Set.Ioo (-2 * δ k) (-δ k)
          · exact Set.indicator_of_mem hmem _
          · simp only [Set.indicator_of_notMem hmem]
            have hnot_icc : t ∉ Set.Icc (-2 * δ k) (-δ k) := fun hicc =>
              hmem ⟨lt_of_le_of_ne hicc.1 (Ne.symm hne1), lt_of_le_of_ne hicc.2 hne2⟩
            rw [ramp_deriv_zero_of_not_mem hL_hab hnot_icc, zero_mul]
        rw [← integral_congr_ae hae_supp, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub_i]
      have hbdR : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            deriv (ramp (δ k) (2 * δ k)) p.2 * vecInner (v p.1 p.2) (φ p) =
          ∫ t in Set.Ioo (δ k) (2 * δ k), deriv (ramp (δ k) (2 * δ k)) t * IR t := by
        have hi : Integrable (fun p : (Fin n → ℝ) × ℝ =>
              deriv (ramp (δ k) (2 * δ k)) p.2 * vecInner (v p.1 p.2) (φ p))
            ((volume.restrict (torusCell n)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_R2
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
        have hpull : ∀ t : ℝ, (∫ x in torusCell n, deriv (ramp (δ k) (2 * δ k)) t * vecInner (v x t) (φ (x, t))) =
            deriv (ramp (δ k) (2 * δ k)) t * IR t := fun t => integral_const_mul _ _
        simp_rw [hpull]
        have hsub_i : Set.Ioo (δ k) (2 * δ k) ⊆ Set.Ioo (0 : ℝ) 1 :=
          fun t ht => ⟨lt_trans (hδ_pos k) ht.1, lt_trans ht.2 (hδ_lt k)⟩
        have hae_supp : Set.indicator (Set.Ioo (δ k) (2 * δ k))
            (fun t => deriv (ramp (δ k) (2 * δ k)) t * IR t) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
            (fun t => deriv (ramp (δ k) (2 * δ k)) t * IR t) := by
          have hae_pts : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
              t ≠ δ k ∧ t ≠ 2 * δ k := by
            have h1 : volume ({δ k, 2 * δ k} : Set ℝ) = 0 := by
              rw [Set.insert_eq, measure_union_null Real.volume_singleton Real.volume_singleton]
            have h2 : (volume.restrict (Set.Ioo (0 : ℝ) 1)) ({δ k, 2 * δ k} : Set ℝ) = 0 :=
              le_antisymm ((Measure.restrict_apply_le _ _).trans h1.le) bot_le
            rw [ae_iff]
            refine measure_mono_null (fun t ht => ?_) h2
            simp only [Set.mem_ofPred_eq, not_and_or, not_not] at ht
            simpa using ht
          filter_upwards [hae_pts] with t ⟨hne1, hne2⟩
          by_cases hmem : t ∈ Set.Ioo (δ k) (2 * δ k)
          · exact Set.indicator_of_mem hmem _
          · simp only [Set.indicator_of_notMem hmem]
            have hnot_icc : t ∉ Set.Icc (δ k) (2 * δ k) := fun hicc =>
              hmem ⟨lt_of_le_of_ne hicc.1 (Ne.symm hne1), lt_of_le_of_ne hicc.2 hne2⟩
            rw [ramp_deriv_zero_of_not_mem hR_hab hnot_icc, zero_mul]
        rw [← integral_congr_ae hae_supp, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub_i]
      simp_rw [hdtL, hgradL] at hpdeL
      simp_rw [hdtR, hgradR] at hpdeR
      rw [integral_sub hint_L1 hint_L2, hbdL] at hpdeL
      rw [integral_add hint_R1 hint_R2, hbdR] at hpdeR
      linarith
    -- Pass `k → ∞` in `heq_k`!
    have hδ_lim : Tendsto δ atTop (nhds (0 : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 4)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [δ, one_div] using h1
    have hχL_lim : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, Tendsto (fun k => χL k t) atTop (nhds 1) := by
      intro t ht
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (2 / (-t)) + 1) fun k hk => ?_
      have hlt : t ≤ -2 * δ k := by
        dsimp [δ]
        have hpos_t : 0 < -t := neg_pos.mpr ht.2
        have hge : 2 / (-t) ≤ (k : ℝ) + 4 := by
          have h1 : 2 / (-t) ≤ (Nat.ceil (2 / (-t)) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (2 / (-t)) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) hk)
          linarith
        have hdiv : 2 / ((k : ℝ) + 4) ≤ -t := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_le_iff₀ hpos_t).mp hge
          linarith
        linarith [show 2 * (1 / ((k : ℝ) + 4)) = 2 / ((k : ℝ) + 4) by ring]
      dsimp only [χL]
      rw [ramp_zero_of_le (by linarith [hδ_pos k] : -2 * δ k < -δ k) hlt, sub_zero]
    have hχR_lim : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun k => χR k t) atTop (nhds 1) := by
      intro t ht
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (2 / t) + 1) fun k hk => ?_
      have hge : 2 * δ k ≤ t := by
        dsimp [δ]
        have h1 : 2 / t ≤ (k : ℝ) + 4 := by
          have h2 : 2 / t ≤ (Nat.ceil (2 / t) : ℝ) := Nat.le_ceil _
          have h3 : (Nat.ceil (2 / t) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) hk)
          linarith
        have hdiv : 2 / ((k : ℝ) + 4) ≤ t := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_le_iff₀ ht.1).mp h1
          linarith
        linarith [show 2 * (1 / ((k : ℝ) + 4)) = 2 / ((k : ℝ) + 4) by ring]
      exact ramp_one_of_ge (by linarith [hδ_pos k]) hge
    -- Dominated convergence for the 4 bulk integrals
    have hlim_L1 : Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
        χL k p.2 * vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)) atTop
        (nhds (∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
          vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2))) := by
      refine tendsto_integral_of_dominated_convergence (fun p =>
          |vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)|) ?_ hL_integrable.1.abs ?_ ?_
      · intro k
        exact (((contDiff_const.sub (ramp_smooth _ _)).continuous.comp continuous_snd).aestronglyMeasurable).mul
          hL_integrable.1.aestronglyMeasurable
      · intro k
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul]
        have hχb : |χL k p.2| ≤ 1 := by
          rw [abs_le]; dsimp [χL]
          exact ⟨by linarith [ramp_le_one (-2 * δ k) (-δ k) p.2], by linarith [ramp_nonneg (-2 * δ k) (-δ k) p.2]⟩
        calc |χL k p.2| * |vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)|
            ≤ 1 * |vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)| :=
              mul_le_mul_of_nonneg_right hχb (abs_nonneg _)
          _ = _ := one_mul _
      · filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo)] with p hp
        simpa using (hχL_lim p.2 hp.2).mul_const (vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2))
    have hlim_R1 : Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
        χR k p.2 * vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)) atTop
        (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2))) := by
      refine tendsto_integral_of_dominated_convergence (fun p =>
          |vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)|) ?_ hR_integrable.1.abs ?_ ?_
      · intro k
        exact (((ramp_smooth _ _).continuous.comp continuous_snd).aestronglyMeasurable).mul
          hR_integrable.1.aestronglyMeasurable
      · intro k
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul]
        have hχb : |χR k p.2| ≤ 1 := by
          rw [abs_le]; dsimp [χR]
          exact ⟨by linarith [ramp_nonneg (δ k) (2 * δ k) p.2], ramp_le_one (δ k) (2 * δ k) p.2⟩
        calc |χR k p.2| * |vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)|
            ≤ 1 * |vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)| :=
              mul_le_mul_of_nonneg_right hχb (abs_nonneg _)
          _ = _ := one_mul _
      · filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo)] with p hp
        simpa using (hχR_lim p.2 hp.2).mul_const (vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2))
    have hlim_L2 : Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
        χL k p.2 * frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)) atTop
        (nhds (∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
          frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))) := by
      refine tendsto_integral_of_dominated_convergence (fun p =>
          |frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)|) ?_
        hL_integrable.2.abs ?_ ?_
      · intro k
        exact (((contDiff_const.sub (ramp_smooth _ _)).continuous.comp continuous_snd).aestronglyMeasurable).mul
          hL_integrable.2.aestronglyMeasurable
      · intro k
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul]
        have hχb : |χL k p.2| ≤ 1 := by
          rw [abs_le]; dsimp [χL]
          exact ⟨by linarith [ramp_le_one (-2 * δ k) (-δ k) p.2], by linarith [ramp_nonneg (-2 * δ k) (-δ k) p.2]⟩
        calc |χL k p.2| * |frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)|
            ≤ 1 * |frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)| :=
              mul_le_mul_of_nonneg_right hχb (abs_nonneg _)
          _ = _ := one_mul _
      · filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo)] with p hp
        simpa using (hχL_lim p.2 hp.2).mul_const
          (frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))
    have hlim_R2 : Tendsto (fun k => ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
        χR k p.2 * frobInner (fluxOf F (Dv p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)) atTop
        (nhds (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          frobInner (fluxOf F (Dv p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))) := by
      refine tendsto_integral_of_dominated_convergence (fun p =>
          |frobInner (fluxOf F (Dv p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)|) ?_
        hR_integrable.2.abs ?_ ?_
      · intro k
        exact (((ramp_smooth _ _).continuous.comp continuous_snd).aestronglyMeasurable).mul
          hR_integrable.2.aestronglyMeasurable
      · intro k
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul]
        have hχb : |χR k p.2| ≤ 1 := by
          rw [abs_le]; dsimp [χR]
          exact ⟨by linarith [ramp_nonneg (δ k) (2 * δ k) p.2], ramp_le_one (δ k) (2 * δ k) p.2⟩
        calc |χR k p.2| * |frobInner (fluxOf F (Dv p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)|
            ≤ 1 * |frobInner (fluxOf F (Dv p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)| :=
              mul_le_mul_of_nonneg_right hχb (abs_nonneg _)
          _ = _ := one_mul _
      · filter_upwards [ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo)] with p hp
        simpa using (hχR_lim p.2 hp.2).mul_const
          (frobInner (fluxOf F (Dv p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))
    -- Boundary averages converge to `IL 0` and `IR 0 = IL 0`
    obtain ⟨Cramp, hCramp_pos, hCramp⟩ := ramp_average_error
    have hlim_bdL : Tendsto (fun k =>
        ∫ t in Set.Ioo (-2 * δ k) (-δ k), deriv (ramp (-2 * δ k) (-δ k)) t * IL t) atTop
        (nhds (IL 0)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨r, hr, hclose⟩ := Metric.continuousOn_iff.mp hIL_cont 0 ⟨by norm_num, le_rfl⟩
        (ε / (2 * Cramp)) (div_pos hε (by positivity))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_lim (r / 2) (half_pos hr)
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq]
      have hδr : 2 * δ k < r := by
        have h1 := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)] at h1
        linarith
      have hsub_i : Set.Icc (-2 * δ k) (-δ k) ⊆ Set.Icc (-1 : ℝ) 0 :=
        fun t ht => ⟨by linarith [hδ_lt k, ht.1], by linarith [hδ_pos k, ht.2]⟩
      have hεc_pos : 0 < ε / (2 * Cramp) := div_pos hε (by linarith)
      have herr := hCramp (by linarith [hδ_pos k] : -2 * δ k < -δ k)
        (hIL_cont.mono hsub_i) hεc_pos.le (fun t ht => by
          have hdist : dist t 0 < r := by
            rw [Real.dist_eq, sub_zero, abs_of_nonpos (by linarith [hδ_pos k, ht.2])]
            linarith [ht.1]
          have hc := hclose t (hsub_i ht) hdist
          rw [Real.dist_eq] at hc
          exact hc.le)
      have hmul : Cramp * (ε / (2 * Cramp)) = ε / 2 := by field_simp [hCramp_pos.ne']
      linarith
    have hlim_bdR : Tendsto (fun k =>
        ∫ t in Set.Ioo (δ k) (2 * δ k), deriv (ramp (δ k) (2 * δ k)) t * IR t) atTop
        (nhds (IR 0)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨r, hr, hclose⟩ := Metric.continuousOn_iff.mp hIR_cont 0 ⟨le_rfl, zero_le_one⟩
        (ε / (2 * Cramp)) (div_pos hε (by positivity))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_lim (r / 2) (half_pos hr)
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq]
      have hδr : 2 * δ k < r := by
        have h1 := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)] at h1
        linarith
      have hsub_i : Set.Icc (δ k) (2 * δ k) ⊆ Set.Icc (0 : ℝ) 1 :=
        fun t ht => ⟨by linarith [hδ_pos k, ht.1], by linarith [hδ_lt k, ht.2]⟩
      have hεc_pos : 0 < ε / (2 * Cramp) := div_pos hε (by linarith)
      have herr := hCramp (by linarith [hδ_pos k] : δ k < 2 * δ k)
        (hIR_cont.mono hsub_i) hεc_pos.le (fun t ht => by
          have hdist : dist t 0 < r := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hδ_pos k, ht.1])]
            linarith [ht.2]
          have hc := hclose t (hsub_i ht) hdist
          rw [Real.dist_eq] at hc
          exact hc.le)
      have hmul : Cramp * (ε / (2 * Cramp)) = ε / 2 := by field_simp [hCramp_pos.ne']
      linarith
    have hlim_LHS := (hlim_L1.sub hlim_bdL).add (hlim_R1.add hlim_bdR)
    have hlim_RHS := hlim_L2.add hlim_R2
    have hlim_eq :
        ((∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
            vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)) - IL 0) +
        ((∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)) + IR 0) =
        (∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
            frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)) +
        (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            frobInner (fluxOf F (Dv p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)) :=
      tendsto_nhds_unique (hlim_LHS.congr heq_k) hlim_RHS
    -- Combine the two halves into `torusCell n ×ˢ Ioo (-1) 1`!
    have hdisj : Disjoint (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) := by
      rw [Set.disjoint_left]
      rintro ⟨x, t⟩ h1 h2
      linarith [h1.2.2, h2.2.1]
    have hLHS_comb :
        ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1,
          vecInner (uExt p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
        (∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
          vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)) +
        (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          vecInner (v p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2)) := by
      rw [setIntegral_congr_set hcyl_ae]
      have hL_eq : IntegrableOn (fun p : (Fin n → ℝ) × ℝ =>
          vecInner (uExt p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2))
          (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume :=
        hL_integrable.1.congr ((ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo)).mono fun p hp => by simp [uExt, hp.2.2.le])
      have hR_eq : IntegrableOn (fun p : (Fin n → ℝ) × ℝ =>
          vecInner (uExt p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2))
          (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume :=
        hR_integrable.1.congr ((ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo)).mono fun p hp => by simp [uExt, not_le.mpr hp.2.1])
      rw [setIntegral_union hdisj
        ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioo) hL_eq hR_eq]
      congr 1
      · exact setIntegral_congr_fun ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo) (fun p hp => by simp [uExt, hp.2.2.le])
      · exact setIntegral_congr_fun ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo) (fun p hp => by simp [uExt, not_le.mpr hp.2.1])
    have hRHS_comb :
        ∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 1,
          frobInner (fluxOf F (DuExt p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) =
        (∫ p in torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0,
          frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)) +
        (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          frobInner (fluxOf F (Dv p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1)) := by
      rw [setIntegral_congr_set hcyl_ae]
      have hL_eq : IntegrableOn (fun p : (Fin n → ℝ) × ℝ =>
          frobInner (fluxOf F (DuExt p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))
          (torusCell n ×ˢ Set.Ioo (-1 : ℝ) 0) volume :=
        hL_integrable.2.congr ((ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo)).mono fun p hp => by simp [DuExt, hp.2.2.le])
      have hR_eq : IntegrableOn (fun p : (Fin n → ℝ) × ℝ =>
          frobInner (fluxOf F (DuExt p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))
          (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume :=
        hR_integrable.2.congr ((ae_restrict_mem ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo)).mono fun p hp => by simp [DuExt, not_le.mpr hp.2.1])
      rw [setIntegral_union hdisj
        ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioo) hL_eq hR_eq]
      congr 1
      · exact setIntegral_congr_fun ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo) (fun p hp => by simp [DuExt, hp.2.2.le])
      · exact setIntegral_congr_fun ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
          measurableSet_Ioo) (fun p hp => by simp [DuExt, not_le.mpr hp.2.1])
    rw [hLHS_comb, hRHS_comb]
    linarith [hI0_eq, hlim_eq]

end EnergyGluing

end GradientFlowBlowup5D
