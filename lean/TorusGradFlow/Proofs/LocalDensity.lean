module

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import TorusGradFlow.Defs
public import TorusGradFlow.Proofs.LocalProfile
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Section 2.2: Extension of the Local Uniformly Convex Density `F₀`

Constructs `F₀ ∈ C^∞(ℝ^{10×3})` with uniform Hessian bounds `0 < λ₀ I ≤ D²F₀ ≤ Λ₀ I`
such that `DF₀(P(v)) = G(v) / 2` for all `|v| ≤ 1` and `DF₀(0) = 0`, using:
1. The quadratic-support envelope `J(X) = max_{|v| ≤ 1+δ} {f(v) + G(v):(X-P(v)) + ε|X-P(v)|²}`;
2. Smoothness of `J` near `P(B̄₁)` via the implicit function theorem;
3. Finite smooth-maximum gluing of exterior quadratic supports with the local chart near `P(B̄₁)`
   (yielding uniform convexity `0 < λ₀ I ≤ D²F₀ ≤ Λ₀ I` globally on `ℝ^{10×3}`).
-/

@[expose] public section

open scoped ContDiff BigOperators
open Set Filter Topology

namespace TorusGradFlow.Proofs

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

private abbrev V := Vec 3
private abbrev E := Mat 10 3
private abbrev D := V →L[ℝ] ℝ

private def paramBall (r : ℝ) : Set V := {v | vecNorm v ≤ r}

private lemma vSq_nonneg (v : V) : 0 ≤ vecNormSq v := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private lemma mSq_nonneg (X : E) : 0 ≤ frobNormSq X := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma norm_le_vNorm (v : V) : ‖v‖ ≤ vecNorm v := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt (abs_nonneg _) (vSq_nonneg v) |>.2
  rw [sq_abs, pow_two]
  exact Finset.single_le_sum
    (f := fun j : Fin 3 => v j * v j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

private lemma norm_sq_le_vSq (v : V) : ‖v‖ ^ 2 ≤ vecNormSq v := by
  have h := pow_le_pow_left₀ (norm_nonneg v) (norm_le_vNorm v) 2
  simpa [vecNorm, Real.sq_sqrt (vSq_nonneg v)] using h

private lemma norm_sq_le_mSq (X : E) : ‖X‖ ^ 2 ≤ frobNormSq X := by
  have h : ‖X‖ ≤ Real.sqrt (frobNormSq X) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro j
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) (mSq_nonneg X)).2
    rw [sq_abs, pow_two]
    have h₁ : X i j * X i j ≤ ∑ k : Fin 3, X i k * X i k :=
      Finset.single_le_sum (f := fun k : Fin 3 => X i k * X i k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    have h₂ : (∑ k : Fin 3, X i k * X i k) ≤ frobNormSq X :=
      Finset.single_le_sum
        (f := fun l : Fin 10 => ∑ k : Fin 3, X l k * X l k)
        (fun l _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    exact h₁.trans h₂
  have h' := pow_le_pow_left₀ (norm_nonneg X) h 2
  simpa [Real.sq_sqrt (mSq_nonneg X)] using h'

private lemma mSq_le_norm_sq (X : E) : frobNormSq X ≤ 30 * ‖X‖ ^ 2 := by
  calc
    frobNormSq X ≤ ∑ _i : Fin 10, ∑ _j : Fin 3, ‖X‖ ^ 2 := by
      unfold frobNormSq frobInner
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h : ‖X i j‖ ≤ ‖X‖ :=
        (norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i)
      simpa [Real.norm_eq_abs, sq_abs, pow_two] using
        pow_le_pow_left₀ (norm_nonneg (X i j)) h 2
    _ = 30 * ‖X‖ ^ 2 := by simp; ring

private lemma vSq_pos {v : V} (hv : v ≠ 0) : 0 < vecNormSq v :=
  lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hv) 2) (norm_sq_le_vSq v)

private lemma mSq_pos {X : E} (hX : X ≠ 0) : 0 < frobNormSq X :=
  lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hX) 2) (norm_sq_le_mSq X)

private lemma vNorm_zero : vecNorm (0 : V) = 0 := by
  simp [vecNorm, vecNormSq, vecDot]

private lemma vNorm_continuous : Continuous (fun v : V => vecNorm v) := by
  unfold vecNorm vecNormSq vecDot
  fun_prop

private lemma mSq_continuous : Continuous (fun X : E => frobNormSq X) := by
  unfold frobNormSq frobInner
  fun_prop

private lemma paramBall_compact (r : ℝ) : IsCompact (paramBall r) := by
  apply (isCompact_closedBall (0 : V) r).of_isClosed_subset
  · exact isClosed_le vNorm_continuous continuous_const
  · intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_vNorm v).trans hv

private lemma paramBall_nonempty {r : ℝ} (hr : 0 ≤ r) :
    (paramBall r).Nonempty := by
  exact ⟨0, show vecNorm (0 : V) ≤ r by rwa [vNorm_zero]⟩

private lemma paramBall_mono {r s : ℝ} (hrs : r ≤ s) :
    paramBall r ⊆ paramBall s :=
  fun _ hv => le_trans hv hrs

private lemma paramBall_interior {r : ℝ} {v : V} (hv : vecNorm v < r) :
    v ∈ interior (paramBall r) := by
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset
    ((isOpen_lt vNorm_continuous continuous_const).mem_nhds hv)
    (fun _ h => le_of_lt h)

private lemma vSq_smul (t : ℝ) (v : V) :
    vecNormSq (t • v) = t * t * vecNormSq v := by
  simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma inner_add_line (A X H : E) (t : ℝ) :
    frobInner A (X + t • H) = frobInner A X + t * frobInner A H := by
  simp only [frobInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma mSq_add_line (X H : E) (t : ℝ) :
    frobNormSq (X + t • H) =
      frobNormSq X + t * (2 * frobInner X H) + t * t * frobNormSq H := by
  simp only [frobNormSq, frobInner, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma inner_single (A : E) (i : Fin 10) (j : Fin 3) :
    frobInner A (Pi.single i (Pi.single j (1 : ℝ))) = A i j := by
  classical
  unfold frobInner
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

private def quad (a b : ℝ) (A P X : E) : ℝ :=
  b + frobInner A (X - P) + a * frobNormSq (X - P)

private def phi (a : ℝ) (z : E × V) : ℝ :=
  quad a (fParam z.2) (GField z.2) (PField z.2) z.1

private lemma quad_smooth (a b : ℝ) (A P : E) :
    ContDiff ℝ ∞ (quad a b A P) := by
  unfold quad frobNormSq frobInner
  fun_prop

private lemma phi_smooth (a : ℝ) : ContDiff ℝ ∞ (phi a) := by
  have hp := PField_contDiff
  have hg := GField_contDiff
  have hf := fParam_contDiff
  unfold phi quad frobNormSq frobInner
  fun_prop

private lemma phi_self (a : ℝ) (v : V) :
    phi a (PField v, v) = fParam v := by
  simp [phi, quad, frobNormSq, frobInner]

private lemma quad_line (a b : ℝ) (A P X H : E) (t : ℝ) :
    quad a b A P (X + t • H) =
      quad a b A P X +
        t * (frobInner A H + 2 * a * frobInner (X - P) H) +
        t * t * (a * frobNormSq H) := by
  unfold quad
  rw [show X + t • H - P = X - P + t • H by abel,
    inner_add_line, mSq_add_line]
  ring

private lemma phi_contact_line (a : ℝ) (v : V) (H : E) (t : ℝ) :
    phi a (PField v + t • H, v) =
      fParam v + t * frobInner (GField v) H + t * t * (a * frobNormSq H) := by
  change quad a (fParam v) (GField v) (PField v) (PField v + t • H) = _
  rw [quad_line]
  simp [quad, frobNormSq, frobInner]

private lemma PField_bound {r : ℝ} (hr : 0 ≤ r) :
    ∃ M : ℝ, 0 < M ∧ ∀ v ∈ paramBall r, ∀ w ∈ paramBall r,
      frobNormSq (PField w - PField v) ≤ M * vecNormSq (w - v) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ PField) :=
    PField_contDiff.fderiv_right (by simp)
  obtain ⟨u, hu, hmax⟩ :=
    (isCompact_closedBall (0 : V) r).exists_isMaxOn
      ⟨0, by simpa [Metric.mem_closedBall] using hr⟩
      hd.continuous.norm.continuousOn
  let L := ‖fderiv ℝ PField u‖
  have hL : 0 ≤ L := norm_nonneg _
  refine ⟨30 * L ^ 2 + 1, by positivity, ?_⟩
  intro v hv w hw
  have hv' : v ∈ Metric.closedBall (0 : V) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_vNorm v).trans hv
  have hw' : w ∈ Metric.closedBall (0 : V) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_vNorm w).trans hw
  have hlip : ‖PField w - PField v‖ ≤ L * ‖w - v‖ := by
    apply (convex_closedBall (0 : V) r).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := PField)
    · exact fun x _ => PField_contDiff.differentiable (by simp) x
    · exact fun x hx => hmax hx
    · assumption
    · assumption
  calc
    frobNormSq (PField w - PField v) ≤ 30 * ‖PField w - PField v‖ ^ 2 :=
      mSq_le_norm_sq _
    _ ≤ 30 * (L * ‖w - v‖) ^ 2 := by gcongr
    _ = (30 * L ^ 2) * ‖w - v‖ ^ 2 := by ring
    _ ≤ (30 * L ^ 2 + 1) * vecNormSq (w - v) := by
      have h := norm_sq_le_vSq (w - v)
      have hn := vSq_nonneg (w - v)
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 30 * L ^ 2 by positivity)]

private def Gap (a k r : ℝ) : Prop :=
  ∀ v ∈ paramBall r, ∀ w ∈ paramBall r,
    phi (2 * a) (PField w, v) + k * vecNormSq (w - v) ≤ fParam w

private lemma choose_gap :
    ∃ a k r : ℝ, 0 < a ∧ 0 < k ∧ 1 < r ∧ Gap a k r := by
  obtain ⟨c, δ, hc, hδ, hs⟩ := lemma_2_strict_quadratic_support_proof
  obtain ⟨M, hM, hP⟩ := PField_bound (r := 1 + δ) (by linarith)
  let a := c / (4 * M)
  have ha : 0 < a := by unfold a; positivity
  have hca : a * (4 * M) = c := div_mul_cancel₀ _ (by positivity)
  refine ⟨a, c / 2, 1 + δ, ha, by positivity, by linarith, ?_⟩
  intro v hv w hw
  have hp := mul_le_mul_of_nonneg_left (hP v hv w hw) ha.le
  have he := congrArg (fun x : ℝ => x * vecNormSq (w - v)) hca
  have h := hs v w hv hw
  unfold phi quad
  dsimp only at he ⊢
  linarith only [h, hp, he]

private lemma gap_small {a k r : ℝ} (ha : 0 < a) (hg : Gap a k r)
    {v w : V} (hv : v ∈ paramBall r) (hw : w ∈ paramBall r) :
    phi a (PField w, v) + k * vecNormSq (w - v) ≤ fParam w := by
  have h := hg v hv w hw
  have hn := mul_nonneg ha.le (mSq_nonneg (PField w - PField v))
  unfold phi quad at h ⊢
  dsimp only at h ⊢
  linarith only [h, hn]

private lemma compact_tube {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {x : α} {s : Set β} (hs : IsCompact s) {p : α → β → Prop}
    (h : ∀ y ∈ s, ∀ᶠ z : α × β in 𝓝 (x, y), p z.1 z.2) :
    ∀ᶠ x' in 𝓝 x, ∀ y ∈ s, p x' y := by
  let U := interior {z : α × β | p z.1 z.2}
  have hsub : ({x} : Set α) ×ˢ s ⊆ U := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain rfl : a = x := ha
    exact mem_interior_iff_mem_nhds.mpr (h b hb)
  obtain ⟨u, v, hu, hv, hxu, hsv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior hsub
  filter_upwards [hu.mem_nhds (hxu (mem_singleton x))] with a ha
  intro b hb
  exact interior_subset (huv (show (a, b) ∈ u ×ˢ v from ⟨ha, hsv hb⟩))

private lemma line_hasDerivAt {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} (hf : Differentiable ℝ f) (x h : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • h)) (fderiv ℝ f (x + t • h) h) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h t := by
    simpa using ((hasDerivAt_id' t).smul_const h).const_add x
  exact (hf _).hasFDerivAt.comp_hasDerivAt t hline

private lemma min_second {f g : ℝ → ℝ} {d : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g d 0)
    (hm : IsLocalMin f 0) : 0 ≤ d := by
  by_contra! hd
  have hg0 : g 0 = 0 := hm.hasDerivAt_eq_zero (hf 0)
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    filter_upwards [hs.eventually (gt_mem_nhds hd), self_mem_nhdsWithin]
      with t ht hpos
    change 0 < t at hpos
    change slope g 0 t < 0 at ht
    rw [slope_def_field, hg0, sub_zero, sub_zero] at ht
    exact lt_of_not_ge fun h => ht.not_ge (div_nonneg h hpos.le)
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  have hmin : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 ≤ f t :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hm
  obtain ⟨s, hs, hsub'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hmin
  obtain ⟨t, ht, htm⟩ := exists_between (lt_min hr hs)
  have htr : t < r := lt_of_lt_of_le htm (min_le_left _ _)
  have hts : t < s := lt_of_lt_of_le htm (min_le_right _ _)
  have hft : f 0 ≤ f t := hsub' ⟨ht, hts⟩
  have hcont : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x).continuousAt)
  have hdiff : Differentiable ℝ f := fun x => (hf x).differentiableAt
  obtain ⟨u, hu, he⟩ :=
    exists_deriv_eq_slope f ht hcont.continuousOn hdiff.differentiableOn
  have hgu : g u < 0 := hsub ⟨hu.1, hu.2.trans htr⟩
  rw [(hf u).deriv] at he
  rw [he] at hgu
  exact hgu.not_ge (div_nonneg (sub_nonneg.mpr hft) (sub_nonneg.mpr ht.le))

private lemma jet_bound {f g : ℝ → ℝ} {d a b : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g d 0)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 + t * b + t * t * a ≤ f t) :
    g 0 = b ∧ 2 * a ≤ d := by
  let p := fun t : ℝ => f t - (t * b + t * t * a)
  let q := fun t : ℝ => g t - (b + 2 * t * a)
  have hp : ∀ t, HasDerivAt p (q t) t := by
    intro t
    have h₁ := (hasDerivAt_id' t).mul_const b
    have h₂ := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const a
    unfold p q
    convert (hf t).sub (h₁.add h₂) using 1; ring
  have hq : HasDerivAt q (d - 2 * a) 0 := by
    have h₁ := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const a).const_add b
    unfold q
    convert hg.sub h₁ using 1; ring
  have hpmin : IsLocalMin p 0 := by
    show ∀ᶠ t in 𝓝 (0 : ℝ), p 0 ≤ p t
    filter_upwards [hm] with t ht
    unfold p
    linarith only [ht]
  have hzero := hpmin.hasDerivAt_eq_zero (hp 0)
  have hnonneg := min_second hp hq hpmin
  unfold q at hzero
  constructor <;> linarith

private def envelope (r : ℝ) (F : E × V → ℝ) (X : E) : ℝ :=
  sSup ((fun v => F (X, v)) '' paramBall r)

private def Maximizes (r : ℝ) (F : E × V → ℝ) (X : E) (v : V) : Prop :=
  v ∈ paramBall r ∧ ∀ w ∈ paramBall r, F (X, w) ≤ F (X, v)

private lemma max_exists {r : ℝ} (hr : 0 ≤ r) {F : E × V → ℝ}
    (hF : Continuous F) (X : E) : ∃ v, Maximizes r F X v := by
  have hcont : Continuous fun v : V => F (X, v) :=
    hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v, hv, hm⟩ :=
    (paramBall_compact r).exists_isMaxOn (paramBall_nonempty hr) hcont.continuousOn
  exact ⟨v, hv, fun w hw => hm hw⟩

private lemma envelope_eq {r : ℝ} {F : E × V → ℝ} {X : E} {v : V}
    (h : Maximizes r F X v) : envelope r F X = F (X, v) := by
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨v, h.1, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact h.2 w hw

private lemma le_envelope {r : ℝ} (hr : 0 ≤ r) {F : E × V → ℝ}
    (hF : Continuous F) (X : E) {v : V} (hv : v ∈ paramBall r) :
    F (X, v) ≤ envelope r F X := by
  obtain ⟨w, hw⟩ := max_exists hr hF X
  rw [envelope_eq hw]
  exact hw.2 v hv

private def station (F : E × V → ℝ) (z : E × V) : D :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ E V)

private def stationDeriv (F : E × V → ℝ) (z : E × V) : V →L[ℝ] D :=
  (fderiv ℝ (station F) z).comp (ContinuousLinearMap.inr ℝ E V)

private lemma station_smooth {F : E × V → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (station F) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  exact hd.clm_comp contDiff_const

private lemma stationDeriv_continuous {F : E × V → ℝ} (hF : ContDiff ℝ ∞ F) :
    Continuous (stationDeriv F) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (station F)) :=
    (station_smooth hF).fderiv_right (by simp)
  exact (hd.clm_comp contDiff_const).continuous

private lemma vertical_deriv {F : E × V → ℝ} (hF : ContDiff ℝ ∞ F)
    (X : E) (v h : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (X, v + s • h))
      (station F (X, v + t • h) h) t := by
  have hl := line_hasDerivAt (hF.differentiable (by simp)) (X, v) (0, h) t
  have he : ∀ s : ℝ, (X, v) + s • ((0 : E), h) = (X, v + s • h) := by
    intro s
    ext <;> simp
  simp only [he] at hl
  exact hl

private lemma vertical_second {F : E × V → ℝ} (hF : ContDiff ℝ ∞ F)
    (X : E) (v h : V) :
    HasDerivAt (fun s : ℝ => station F (X, v + s • h) h)
      (stationDeriv F (X, v) h h) 0 := by
  have hl := line_hasDerivAt ((station_smooth hF).differentiable (by simp))
    (X, v) (0, h) 0
  have he : ∀ s : ℝ, (X, v) + s • ((0 : E), h) = (X, v + s • h) := by
    intro s
    ext <;> simp
  simp only [he, zero_smul, add_zero] at hl
  exact (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt 0 hl

private lemma stationary_of_max {r : ℝ} {F : E × V → ℝ}
    (hF : ContDiff ℝ ∞ F) {X : E} {v : V} (hm : Maximizes r F X v)
    (hi : v ∈ interior (paramBall r)) : station F (X, v) = 0 := by
  ext h
  have hline : Continuous (fun t : ℝ => v + t • h) := by fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), v + t • h ∈ paramBall r := by
    have ht : Tendsto (fun t : ℝ => v + t • h) (𝓝 0) (𝓝 v) := by
      simpa only [zero_smul, add_zero] using hline.tendsto (0 : ℝ)
    exact ht (mem_interior_iff_mem_nhds.mp hi)
  have hmax : IsLocalMax (fun t : ℝ => F (X, v + t • h)) 0 := by
    show ∀ᶠ t in 𝓝 (0 : ℝ), F (X, v + t • h) ≤ F (X, v + (0 : ℝ) • h)
    filter_upwards [hnear] with t ht
    simpa using hm.2 _ ht
  simpa using hmax.hasDerivAt_eq_zero (vertical_deriv hF X v h 0)

private lemma station_injective {a k r : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hg : Gap a k r) {w : V} (hw : w ∈ interior (paramBall r)) :
    Function.Injective (stationDeriv (phi a) (PField w, w)) := by
  let A := stationDeriv (phi a) (PField w, w)
  have hker : ∀ h : V, A h = 0 → h = 0 := by
    intro h hh
    by_contra hne
    have hline : Continuous (fun t : ℝ => w + t • h) := by fun_prop
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), w + t • h ∈ paramBall r := by
      have ht : Tendsto (fun t : ℝ => w + t • h) (𝓝 0) (𝓝 w) := by
        simpa only [zero_smul, add_zero] using hline.tendsto (0 : ℝ)
      exact ht (mem_interior_iff_mem_nhds.mp hw)
    let f := fun t : ℝ => -phi a (PField w, w + t • h)
    let g := fun t : ℝ => -station (phi a) (PField w, w + t • h) h
    have hf : ∀ t, HasDerivAt f (g t) t :=
      fun t => (vertical_deriv (phi_smooth a) (PField w) w h t).neg
    have hd : HasDerivAt g 0 0 := by
      have h' := (vertical_second (phi_smooth a) (PField w) w h).neg
      change HasDerivAt g (-(A h h)) 0 at h'
      simpa [hh] using h'
    have hmin : ∀ᶠ t in 𝓝 (0 : ℝ),
        f 0 + t * 0 + t * t * (k * vecNormSq h) ≤ f t := by
      filter_upwards [hnear] with t ht
      have hb := gap_small ha hg ht (interior_subset hw)
      rw [show w - (w + t • h) = (-t) • h by
        rw [neg_smul]; abel, vSq_smul] at hb
      unfold f
      simp only [zero_smul, add_zero, phi_self]
      linarith only [hb]
    have hbad := (jet_bound hf hd hmin).2
    exact (show 0 < 2 * (k * vecNormSq h) by
      exact mul_pos (by norm_num) (mul_pos hk (vSq_pos hne))).not_ge hbad
  intro x y hxy
  exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))

private lemma injective_invertible (A : V →L[ℝ] D) (hA : Function.Injective A) :
    A.IsInvertible := by
  let B : D →ₗ[ℝ] V :=
    { toFun := fun l i => l (Pi.single i (1 : ℝ))
      map_add' := by intro l m; ext i; rfl
      map_smul' := by intro c l; ext i; rfl }
  have hB : Function.Injective B := by
    intro l m hlm
    ext v
    have hv : v = ∑ i : Fin 3, v i • (Pi.single i (1 : ℝ) : V) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have he : ∀ i : Fin 3, l (Pi.single i (1 : ℝ)) = m (Pi.single i (1 : ℝ)) :=
      fun i => congrFun hlm i
    rw [hv, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, he]
  have hinj : Function.Injective (B.comp A.toLinearMap) := hB.comp hA
  have hsurj : Function.Surjective (B.comp A.toLinearMap) :=
    LinearMap.injective_iff_surjective.mp hinj
  have hs : Function.Surjective A := by
    intro y
    obtain ⟨x, hx⟩ := hsurj (B y)
    exact ⟨x, hB hx⟩
  let e := LinearEquiv.ofBijective A.toLinearMap ⟨hA, hs⟩
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

private lemma eventually_injective {F : E × V → ℝ} (hF : ContDiff ℝ ∞ F)
    {z : E × V} (hz : Function.Injective (stationDeriv F z)) :
    ∀ᶠ y in 𝓝 z, Function.Injective (stationDeriv F y) := by
  have hcont : Continuous (fun p : (E × V) × V => ‖stationDeriv F p.1 p.2‖) :=
    (((stationDeriv_continuous hF).comp continuous_fst).clm_apply
      continuous_snd).norm
  have ht : ∀ᶠ y in 𝓝 z, ∀ h ∈ Metric.sphere (0 : V) 1,
      0 < ‖stationDeriv F y h‖ := by
    apply compact_tube (isCompact_sphere (0 : V) 1)
    intro h hh
    have hn : h ≠ 0 := by
      intro he
      simp [he] at hh
    have hpos : 0 < ‖stationDeriv F z h‖ := by
      apply norm_pos_iff.mpr
      intro he
      exact hn (hz (by rw [he, map_zero]))
    exact (isOpen_lt continuous_const hcont).mem_nhds hpos
  filter_upwards [ht] with y hy
  have hker : ∀ h : V, stationDeriv F y h = 0 → h = 0 := by
    intro h hh
    by_contra hn
    have hnorm := norm_ne_zero_iff.mpr hn
    have hs : ‖h‖⁻¹ • h ∈ Metric.sphere (0 : V) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm]
    have hp := hy _ hs
    simp [map_smul, hh] at hp
  intro x x' he
  exact sub_eq_zero.mp (hker (x - x') (by rw [map_sub, he, sub_self]))

private def RegularMax (r : ℝ) (F : E × V → ℝ) (X : E) : Prop :=
  ∃ v, Maximizes r F X v ∧ v ∈ interior (paramBall r) ∧
    Function.Injective (stationDeriv F (X, v)) ∧
    ∀ w, Maximizes r F X w → w = v

private lemma regular_chart {r : ℝ} (hr : 0 ≤ r) {F : E × V → ℝ}
    (hF : ContDiff ℝ ∞ F) {X : E} (hX : RegularMax r F X) :
    ContDiffAt ℝ ∞ (envelope r F) X ∧
      ∀ᶠ Y in 𝓝 X, RegularMax r F Y := by
  obtain ⟨v, hv, hi, hinj, hu⟩ := hX
  have hs : ContDiffAt ℝ ∞ (station F) (X, v) :=
    (station_smooth hF).contDiffAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hinv := injective_invertible _ hinj
  let ψ := hs.implicitFunction hn hinv
  have hψ : ContDiffAt ℝ ∞ ψ X := hs.contDiffAt_implicitFunction hn hinv
  have hstat := stationary_of_max hF hv hi
  have hiff : ∀ᶠ z : E × V in 𝓝 (X, v),
      station F z = station F (X, v) ↔ ψ z.1 = z.2 :=
    hs.eventually_apply_eq_iff_implicitFunction hn hinv
  have hnear : ∀ᶠ Y in 𝓝 X, ∀ w ∈ paramBall r, Maximizes r F Y w →
      w ∈ interior (paramBall r) ∧ Function.Injective (stationDeriv F (Y, w)) ∧
      ψ Y = w := by
    apply compact_tube (paramBall_compact r)
    intro w hw
    by_cases he : w = v
    · subst w
      have hinside : ∀ᶠ z : E × V in 𝓝 (X, v), z.2 ∈ interior (paramBall r) :=
        (continuous_snd.tendsto (X, v)) (isOpen_interior.mem_nhds hi)
      filter_upwards [hinside, eventually_injective hF hinj, hiff]
        with z hz hzinj hziff
      intro hm
      exact ⟨hz, hzinj, hziff.mp
        ((stationary_of_max hF hm hz).trans hstat.symm)⟩
    · have hlt : F (X, w) < F (X, v) := by
        apply lt_of_le_of_ne (hv.2 w hw)
        intro heq
        apply he
        exact hu w ⟨hw, fun u h => (hv.2 u h).trans heq.ge⟩
      have hc : Continuous (fun z : E × V => F (z.1, v)) :=
        hF.continuous.comp (continuous_fst.prodMk continuous_const)
      filter_upwards [(isOpen_lt hF.continuous hc).mem_nhds hlt] with z hz
      intro hm
      exact False.elim ((not_lt_of_ge (hm.2 v hv.1)) hz)
  have heq : envelope r F =ᶠ[𝓝 X] fun Y => F (Y, ψ Y) := by
    filter_upwards [hnear] with Y hY
    obtain ⟨w, hw⟩ := max_exists hr hF.continuous Y
    rw [envelope_eq hw, (hY w hw.1 hw).2.2]
  constructor
  · have hc : ContDiffAt ℝ ∞ (fun Y => F (Y, ψ Y)) X :=
      hF.contDiffAt.comp X (contDiffAt_id.prodMk hψ)
    exact hc.congr_of_eventuallyEq heq
  · filter_upwards [hnear] with Y hY
    obtain ⟨w, hw⟩ := max_exists hr hF.continuous Y
    obtain ⟨hwint, hwinj, hew⟩ := hY w hw.1 hw
    refine ⟨w, hw, hwint, hwinj, ?_⟩
    intro u hu'
    exact (hY u hu'.1 hu').2.2.symm.trans hew

private lemma regular_contact {a k r : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hr : 1 < r) (hg : Gap a k r) {w : V} (hw : w ∈ paramBall 1) :
    RegularMax r (phi a) (PField w) ∧
      envelope r (phi a) (PField w) = fParam w := by
  have hi : w ∈ interior (paramBall r) :=
    paramBall_interior (lt_of_le_of_lt hw hr)
  have hw' := interior_subset hi
  have hm : Maximizes r (phi a) (PField w) w := by
    refine ⟨hw', ?_⟩
    intro v hv
    rw [phi_self]
    have h := gap_small ha hg hv hw'
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hk.le (vSq_nonneg _))) h
  refine ⟨⟨w, hm, hi, station_injective ha hk hg hi, ?_⟩,
    (envelope_eq hm).trans (phi_self a w)⟩
  intro v hv
  by_contra hne
  have hp := mul_pos hk (vSq_pos (sub_ne_zero.mpr (Ne.symm hne)))
  have h := gap_small ha hg hv.1 hw'
  have h' := hv.2 w hw'
  rw [phi_self] at h'
  linarith only [hp, h, h']

private def Supports (a : ℝ) (f : E → ℝ) : Prop :=
  ∀ X H : E, ∃ b : ℝ, ∀ t : ℝ,
    f X + t * b + t * t * (a * frobNormSq H) ≤ f (X + t • H)

private lemma quad_supports {a c : ℝ} (hac : a ≤ c) (b : ℝ) (A P : E) :
    Supports a (quad c b A P) := by
  intro X H
  refine ⟨frobInner A H + 2 * c * frobInner (X - P) H, ?_⟩
  intro t
  rw [quad_line]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hac (mSq_nonneg H)) (mul_self_nonneg t)
  exact add_le_add_right h _

private lemma envelope_supports {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    Supports a (envelope r (phi a)) := by
  intro X H
  obtain ⟨v, hv⟩ := max_exists hr (phi_smooth a).continuous X
  obtain ⟨b, hb⟩ :=
    quad_supports (le_refl a) (fParam v) (GField v) (PField v) X H
  refine ⟨b, fun t => ?_⟩
  rw [envelope_eq hv]
  exact (hb t).trans (le_envelope hr (phi_smooth a).continuous _ hv.1)

private def SmoothHinge (d : ℝ) (p : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ p ∧
  (∀ x, ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ ∀ y, p x + u * (y - x) ≤ p y) ∧
  (∀ x, x ≤ -d → p x = 0) ∧
  (∃ k : ℝ, ∀ x, 0 ≤ x → p x = x + k) ∧
  ∀ x, 0 ≤ p x ∧ x ≤ p x ∧ p x ≤ max 0 (x + d)

private lemma hinge_slope (d : ℝ) (hd : 0 < d) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Monotone g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x, x ≤ -d → g x = 0) ∧
      (∀ x, 0 ≤ x → g x = 1) := by
  let u := fun x : ℝ => expNegInvGlue (x + d)
  let v := fun x : ℝ => expNegInvGlue (-x)
  have hs : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hu : ContDiff ℝ ∞ u :=
    hs.comp (contDiff_id.add contDiff_const)
  have hv : ContDiff ℝ ∞ v :=
    hs.comp contDiff_id.neg
  have hu₀ : ∀ x, 0 ≤ u x := fun x => expNegInvGlue.nonneg _
  have hv₀ : ∀ x, 0 ≤ v x := fun x => expNegInvGlue.nonneg _
  have hpos : ∀ x, 0 < u x + v x := by
    intro x
    rcases lt_or_ge x 0 with hx | hx
    · exact add_pos_of_nonneg_of_pos (hu₀ x)
        (expNegInvGlue.pos_of_pos (neg_pos.mpr hx))
    · exact add_pos_of_pos_of_nonneg
        (expNegInvGlue.pos_of_pos (show 0 < x + d by linarith)) (hv₀ x)
  refine ⟨fun x => u x / (u x + v x),
    hu.div (hu.add hv) (fun x => (hpos x).ne'), ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h₁ : u x ≤ u y :=
      expNegInvGlue.monotone (show x + d ≤ y + d by linarith)
    have h₂ : v y ≤ v x := expNegInvGlue.monotone (neg_le_neg hxy)
    have h₃ := mul_le_mul h₁ h₂ (hv₀ y) (hu₀ y)
    apply (div_le_div_iff₀ (hpos x) (hpos y)).2
    linarith only [h₃]
  · intro x
    exact ⟨div_nonneg (hu₀ x) (hpos x).le,
      (div_le_one (hpos x)).2 (le_add_of_nonneg_right (hv₀ x))⟩
  · intro x hx
    have he : u x = 0 :=
      expNegInvGlue.zero_of_nonpos (show x + d ≤ 0 by linarith)
    change u x / (u x + v x) = 0
    rw [he, zero_div]
  · intro x hx
    have he : v x = 0 := expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hx)
    have hp : 0 < u x :=
      expNegInvGlue.pos_of_pos (show 0 < x + d by linarith)
    change u x / (u x + v x) = 1
    rw [he, add_zero, div_self hp.ne']

open MeasureTheory in
private lemma hinge_primitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hmono : Monotone g) (z : ℝ) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ p z = 0 ∧
      ∀ x y : ℝ, p x + g x * (y - x) ≤ p y := by
  let p := fun x : ℝ => ∫ t in z..x, g t
  have hp : ∀ x, HasDerivAt p (g x) x := by
    intro x
    refine intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable z x) ?_ hg.continuous.continuousAt
    exact hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
  have hp' : deriv p = g := funext fun x => (hp x).deriv
  have hpd : Differentiable ℝ p := fun x => (hp x).differentiableAt
  have hps : ContDiff ℝ ((∞ : ℕ∞ω) + 1) p := by
    refine contDiff_succ_iff_deriv.2 ⟨hpd, by simp, ?_⟩
    rw [hp']
    exact hg
  have hsec : ∀ x y : ℝ, x < y →
      g x * (y - x) ≤ p y - p x ∧ p y - p x ≤ g y * (y - x) := by
    intro x y hxy
    obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope p hxy
      hpd.continuous.continuousOn hpd.differentiableOn
    rw [hp'] at he
    have he' := (eq_div_iff (sub_pos.mpr hxy).ne').mp he
    rw [← he']
    exact ⟨mul_le_mul_of_nonneg_right (hmono hu.1.le) (sub_nonneg.mpr hxy.le),
      mul_le_mul_of_nonneg_right (hmono hu.2.le) (sub_nonneg.mpr hxy.le)⟩
  refine ⟨p, hps.of_le (by simp), by simp [p], ?_⟩
  intro x y
  rcases lt_trichotomy x y with h | h | h
  · linarith only [(hsec x y h).1]
  · subst y
    simp
  · linarith only [(hsec y x h).2]

private lemma smooth_hinge_exists (d : ℝ) (hd : 0 < d) :
    ∃ p : ℝ → ℝ, SmoothHinge d p := by
  obtain ⟨g, hg, hm, hb, hl, hr⟩ := hinge_slope d hd
  obtain ⟨p, hp, hz, ht⟩ := hinge_primitive hg hm (-d)
  have hn : ∀ x, 0 ≤ p x := by
    intro x
    have h := ht (-d) x
    rw [hz, hl _ le_rfl, zero_mul, add_zero] at h
    exact h
  have hu : ∀ x, p x ≤ g x * (x + d) := by
    intro x
    have h := ht x (-d)
    rw [hz] at h
    linarith only [h]
  have hlin : ∀ x, x + p 0 ≤ p x := by
    intro x
    have h := ht 0 x
    rw [hr _ le_rfl] at h
    linarith only [h]
  have hleft : ∀ x, x ≤ -d → p x = 0 := by
    intro x hx
    have h := hu x
    rw [hl x hx, zero_mul] at h
    exact le_antisymm h (hn x)
  refine ⟨p, hp, fun x => ⟨g x, (hb x).1, (hb x).2, ht x⟩,
    hleft, ⟨p 0, ?_⟩, ?_⟩
  · intro x hx
    have h := ht x 0
    rw [hr x hx] at h
    linarith only [h, hlin x]
  · intro x
    refine ⟨hn x, by linarith only [hlin x, hn 0], ?_⟩
    rcases le_total x (-d) with hx | hx
    · rw [hleft x hx]
      exact le_max_left _ _
    · have h := mul_le_mul_of_nonneg_right (hb x).2
        (show 0 ≤ x + d by linarith)
      rw [one_mul] at h
      exact ((hu x).trans h).trans (le_max_right _ _)

private def joinFun (p : ℝ → ℝ) (f g : E → ℝ) (X : E) : ℝ :=
  f X + p (g X - f X)

private lemma join_smooth {d : ℝ} {p : ℝ → ℝ} (hp : SmoothHinge d p)
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (joinFun p f g) :=
  hf.add (hp.1.comp (hg.sub hf))

private lemma join_supports {a d : ℝ} {p : ℝ → ℝ} (hp : SmoothHinge d p)
    {f g : E → ℝ} (hf : Supports a f) (hg : Supports a g) :
    Supports a (joinFun p f g) := by
  intro X H
  obtain ⟨b, hb⟩ := hf X H
  obtain ⟨c, hc⟩ := hg X H
  obtain ⟨u, hu, hu', htan⟩ := hp.2.1 (g X - f X)
  refine ⟨(1 - u) * b + u * c, ?_⟩
  intro t
  have h₁ := mul_le_mul_of_nonneg_left (hb t) (sub_nonneg.mpr hu')
  have h₂ := mul_le_mul_of_nonneg_left (hc t) hu
  have h₃ := htan (g (X + t • H) - f (X + t • H))
  unfold joinFun
  linarith only [h₁, h₂, h₃]

private lemma join_bounds {d : ℝ} {p : ℝ → ℝ} (hp : SmoothHinge d p)
    (f g : E → ℝ) (X : E) :
    f X ≤ joinFun p f g X ∧ g X ≤ joinFun p f g X ∧
    joinFun p f g X ≤ max (f X) (g X + d) := by
  obtain ⟨h₁, h₂, h₃⟩ := hp.2.2.2.2 (g X - f X)
  unfold joinFun
  refine ⟨by linarith only [h₁], by linarith only [h₂], ?_⟩
  rcases le_total 0 (g X - f X + d) with h | h
  · rw [max_eq_right h] at h₃
    exact le_trans (by linarith only [h₃] :
      f X + p (g X - f X) ≤ g X + d) (le_max_right _ _)
  · rw [max_eq_left h] at h₃
    exact le_trans (by linarith only [h₃] :
      f X + p (g X - f X) ≤ f X) (le_max_left _ _)

private lemma join_left {d : ℝ} {p : ℝ → ℝ} (hp : SmoothHinge d p)
    (f g : E → ℝ) {X : E} (h : g X + d ≤ f X) :
    joinFun p f g X = f X := by
  unfold joinFun
  rw [hp.2.2.1 _ (by linarith only [h]), add_zero]

private lemma clearance {f : E → ℝ} (hf : Continuous f)
    (h : ∀ w ∈ paramBall 1, f (PField w) < fParam w) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ w ∈ paramBall 1, f (PField w) + d < fParam w := by
  let q := fun w : V => fParam w - f (PField w)
  have hq : Continuous q :=
    fParam_contDiff.continuous.sub (hf.comp PField_contDiff.continuous)
  obtain ⟨w, hw, hm⟩ := (paramBall_compact 1).exists_isMinOn
    (paramBall_nonempty (by norm_num)) hq.continuousOn
  have hp : 0 < q w := sub_pos.mpr (h w hw)
  refine ⟨min 1 (q w / 2), lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_⟩
  intro v hv
  have h₁ : q w ≤ q v := hm hv
  have h₂ := min_le_right (1 : ℝ) (q w / 2)
  unfold q at *
  linarith

private def background (a C : ℝ) (X : E) : ℝ :=
  (4 * a + 2) * frobNormSq X - C

private lemma background_smooth (a C : ℝ) :
    ContDiff ℝ ∞ (background a C) := by
  unfold background frobNormSq frobInner
  fun_prop

private lemma background_line (a C : ℝ) (X H : E) (t : ℝ) :
    background a C (X + t • H) =
      background a C X + t * ((4 * a + 2) * (2 * frobInner X H)) +
        t * t * ((4 * a + 2) * frobNormSq H) := by
  unfold background
  rw [mSq_add_line]
  ring

private lemma background_supports {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Supports a (background a C) := by
  intro X H
  refine ⟨(4 * a + 2) * (2 * frobInner X H), ?_⟩
  intro t
  rw [background_line]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show a ≤ 4 * a + 2 by linarith) (mSq_nonneg H))
    (mul_self_nonneg t)
  linarith only [h]

private lemma choose_background (a : ℝ) :
    ∃ C : ℝ, ∀ w ∈ paramBall 1, background a C (PField w) < fParam w := by
  let q := fun w : V => (4 * a + 2) * frobNormSq (PField w) - fParam w
  have hq : Continuous q :=
    (continuous_const.mul (mSq_continuous.comp PField_contDiff.continuous)).sub
      fParam_contDiff.continuous
  obtain ⟨w, hw, hm⟩ := (paramBall_compact 1).exists_isMaxOn
    (paramBall_nonempty (by norm_num)) hq.continuousOn
  refine ⟨q w + 1, ?_⟩
  intro v hv
  have h : q v ≤ q w := hm hv
  unfold background q at *
  linarith

private lemma inner_upper (A B : E) :
    2 * frobInner A B ≤ frobNormSq A + frobNormSq B := by
  have h := mSq_nonneg (A + (-1 : ℝ) • B)
  rw [mSq_add_line] at h
  linarith

private lemma mSq_sub_upper (X P : E) :
    frobNormSq (X - P) ≤ 2 * frobNormSq X + 2 * frobNormSq P := by
  have h := mSq_nonneg (X + (1 : ℝ) • P)
  rw [mSq_add_line] at h
  rw [show X - P = X + (-1 : ℝ) • P by simp [sub_eq_add_neg],
    mSq_add_line]
  linarith

private lemma quad_upper {a c : ℝ} (ha : 0 < a) (hc : c ≤ 2 * a)
    (b : ℝ) (A P X : E) :
    quad c b A P X ≤ (4 * a + 1) * frobNormSq X +
      (b + frobNormSq A + (4 * a + 1) * frobNormSq P) := by
  have h₁ := inner_upper A (X - P)
  have h₂ := mSq_sub_upper X P
  have h₃ := mul_le_mul_of_nonneg_right hc (mSq_nonneg (X - P))
  have h₄ := mul_le_mul_of_nonneg_left h₂ ha.le
  have h₅ := mSq_nonneg A
  unfold quad
  linarith only [h₁, h₂, h₃, h₄, h₅]

private lemma far_bound (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ X : E, R < ‖X‖ → B < frobNormSq X := by
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro X hX
  have h₁ := le_abs_self B
  have h₂ := abs_nonneg B
  have h₃ := norm_sq_le_mSq X
  nlinarith [sq_nonneg (‖X‖ - 1)]

private lemma far_quad {a c : ℝ} (ha : 0 < a) (hc : c ≤ 2 * a)
    (C b : ℝ) (A P : E) :
    ∃ R : ℝ, ∀ X : E, R < ‖X‖ →
      quad c b A P X + 1 ≤ background a C X := by
  obtain ⟨R, _, hR⟩ :=
    far_bound (b + frobNormSq A + (4 * a + 1) * frobNormSq P + C + 1)
  refine ⟨R, ?_⟩
  intro X hX
  have h₁ := hR X hX
  have h₂ := quad_upper ha hc b A P X
  unfold background
  linarith only [h₁, h₂]

private lemma far_phi {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (C : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ X : E, R < ‖X‖ →
      ∀ v ∈ paramBall r, phi a (X, v) < background a C X := by
  let q := fun v : V => fParam v + frobNormSq (GField v) +
    (4 * a + 1) * frobNormSq (PField v)
  have hq : Continuous q :=
    (fParam_contDiff.continuous.add
      (mSq_continuous.comp GField_contDiff.continuous)).add
      (continuous_const.mul (mSq_continuous.comp PField_contDiff.continuous))
  obtain ⟨u, hu, hm⟩ := (paramBall_compact r).exists_isMaxOn
    (paramBall_nonempty hr) hq.continuousOn
  obtain ⟨R, hR, hb⟩ := far_bound (q u + C)
  refine ⟨R, hR, ?_⟩
  intro X hX v hv
  have h₁ := hb X hX
  have h₂ : q v ≤ q u := hm hv
  have h₃ := quad_upper ha (show a ≤ 2 * a by linarith)
    (fParam v) (GField v) (PField v) X
  change phi a (X, v) ≤ (4 * a + 1) * frobNormSq X + q v at h₃
  unfold background
  linarith only [h₁, h₂, h₃]

private def Candidate (a C : ℝ) (q : E → ℝ) : Prop :=
  ContDiff ℝ ∞ q ∧ Supports a q ∧
  (∀ w ∈ paramBall 1, q (PField w) < fParam w) ∧
  ∃ R : ℝ, ∀ X : E, R < ‖X‖ → q X + 1 ≤ background a C X

private lemma separating_candidate {a k r C : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hr : 1 < r) (hg : Gap a k r) {X : E} {v : V} (hv : v ∈ paramBall r)
    (hout : ∀ w ∈ paramBall 1, X ≠ PField w) :
    ∃ q : E → ℝ, Candidate a C q ∧ phi a (X, v) < q X := by
  let q₀ := quad (2 * a) (fParam v) (GField v) (PField v)
  let Q := fun w : V => fParam w - q₀ (PField w)
  have hQ : Continuous Q :=
    fParam_contDiff.continuous.sub
      ((quad_smooth _ _ _ _).continuous.comp PField_contDiff.continuous)
  obtain ⟨w, hw, hm⟩ := (paramBall_compact 1).exists_isMinOn
    (paramBall_nonempty (by norm_num)) hQ.continuousOn
  have hgap : k * vecNormSq (w - v) ≤ Q w := by
    have h := hg v hv w (paramBall_mono hr.le hw)
    change q₀ (PField w) + k * vecNormSq (w - v) ≤ fParam w at h
    exact le_sub_iff_add_le'.mpr h
  have hstrict : phi a (X, v) - q₀ X < Q w := by
    have he : phi a (X, v) - q₀ X = -(a * frobNormSq (X - PField v)) := by
      unfold phi q₀ quad
      dsimp only
      ring
    rw [he]
    by_cases h : w = v
    · have hv' : v ∈ paramBall 1 := h ▸ hw
      have hp := mul_pos ha (mSq_pos (sub_ne_zero.mpr (hout v hv')))
      have hn := mul_nonneg hk.le (vSq_nonneg (w - v))
      linarith
    · have hp := mul_pos hk (vSq_pos (sub_ne_zero.mpr h))
      have hn := mul_nonneg ha.le (mSq_nonneg (X - PField v))
      linarith
  obtain ⟨b, hb, hb'⟩ := exists_between hstrict
  let q := quad (2 * a) (fParam v + b) (GField v) (PField v)
  have he : ∀ Y, q Y = q₀ Y + b := by
    intro Y
    unfold q q₀ quad
    ring
  refine ⟨q, ⟨quad_smooth _ _ _ _, quad_supports (by linarith) _ _ _, ?_, ?_⟩, ?_⟩
  · intro u hu
    have h : Q w ≤ Q u := hm hu
    rw [he]
    change Q w ≤ fParam u - q₀ (PField u) at h
    linarith only [h, hb']
  · exact far_quad ha le_rfl C (fParam v + b) (GField v) (PField v)
  · rw [he]
    linarith only [hb]

private def Accumulator (a C : ℝ) (f : E → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Supports a f ∧
  (∀ w ∈ paramBall 1, f (PField w) < fParam w) ∧
  (∀ X, background a C X ≤ f X) ∧
  ∃ R : ℝ, ∀ X : E, R < ‖X‖ → f X = background a C X

private lemma accumulate_one {a C : ℝ} {f q : E → ℝ}
    (hf : Accumulator a C f) (hq : Candidate a C q) :
    ∃ g : E → ℝ, Accumulator a C g ∧ (∀ X, f X ≤ g X) ∧ ∀ X, q X ≤ g X := by
  obtain ⟨d, hd, hd', hclose⟩ := clearance hq.1.continuous hq.2.2.1
  obtain ⟨p, hp⟩ := smooth_hinge_exists d hd
  refine ⟨joinFun p f q, ⟨join_smooth hp hf.1 hq.1,
    join_supports hp hf.2.1 hq.2.1, ?_, ?_, ?_⟩,
    fun X => (join_bounds hp f q X).1, fun X => (join_bounds hp f q X).2.1⟩
  · intro w hw
    exact lt_of_le_of_lt (join_bounds hp f q (PField w)).2.2
      (max_lt (hf.2.2.1 w hw) (hclose w hw))
  · intro X
    exact (hf.2.2.2.1 X).trans (join_bounds hp f q X).1
  · obtain ⟨R, hR⟩ := hf.2.2.2.2
    obtain ⟨S, hS⟩ := hq.2.2.2
    refine ⟨max R S, ?_⟩
    intro X hX
    have h₁ := hR X (lt_of_le_of_lt (le_max_left _ _) hX)
    have h₂ := hS X (lt_of_le_of_lt (le_max_right _ _) hX)
    rw [join_left hp f q (by linarith), h₁]

private lemma accumulate_finite {a C : ℝ} (ha : 0 < a)
    (hC : ∀ w ∈ paramBall 1, background a C (PField w) < fParam w)
    (s : Finset {q : E → ℝ // Candidate a C q}) :
    ∃ f : E → ℝ, Accumulator a C f ∧ ∀ q ∈ s, ∀ X, q.val X ≤ f X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨background a C, ⟨background_smooth _ _, background_supports ha C,
      hC, fun _ => le_rfl, ⟨0, fun _ _ => rfl⟩⟩, ?_⟩
    simp
  | @insert q s hqs ih =>
    obtain ⟨f, hf, hs⟩ := ih
    obtain ⟨g, hg, hfg, hqg⟩ := accumulate_one hf q.property
    refine ⟨g, hg, ?_⟩
    intro u hu X
    rcases Finset.mem_insert.mp hu with h | h
    · subst u
      exact hqg X
    · exact (hs u h X).trans (hfg X)

private lemma exterior_extension {a k r : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hr : 1 < r) (hg : Gap a k r) {U : Set E} (hU : IsOpen U)
    (hK : ∀ w ∈ paramBall 1, PField w ∈ U) :
    ∃ C : ℝ, ∃ f : E → ℝ, Accumulator a C f ∧
      ∀ X ∉ U, ∀ v ∈ paramBall r, phi a (X, v) < f X := by
  classical
  obtain ⟨C, hC⟩ := choose_background a
  obtain ⟨R, hR, hfar⟩ := far_phi ha (show 0 ≤ r by linarith) C
  let T := (Metric.closedBall (0 : E) R ∩ Uᶜ) ×ˢ paramBall r
  have hT : IsCompact T :=
    ((isCompact_closedBall (0 : E) R).inter_right hU.isClosed_compl).prod
      (paramBall_compact r)
  let ι := {q : E → ℝ // Candidate a C q}
  let W := fun q : ι => {z : E × V | phi a z < q.val z.1}
  have hW : ∀ q : ι, IsOpen (W q) := by
    intro q
    exact isOpen_lt (phi_smooth a).continuous
      (q.property.1.continuous.comp continuous_fst)
  have hcover : T ⊆ ⋃ q : ι, W q := by
    rintro ⟨X, v⟩ ⟨⟨_, hX⟩, hv⟩
    have hout : ∀ w ∈ paramBall 1, X ≠ PField w := by
      intro w hw he
      exact hX (he.symm ▸ hK w hw)
    obtain ⟨q, hq, hlt⟩ :=
      separating_candidate (C := C) ha hk hr hg hv hout
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hlt⟩
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover W hW hcover
  obtain ⟨f, hf, hdom⟩ := accumulate_finite ha hC s
  refine ⟨C, f, hf, ?_⟩
  intro X hX v hv
  by_cases h : R < ‖X‖
  · exact (hfar X h v hv).trans_le (hf.2.2.2.1 X)
  · have hmem : (X, v) ∈ T := by
      refine ⟨⟨?_, hX⟩, hv⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_gt h
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hs hmem)
    obtain ⟨hq', hlt⟩ := mem_iUnion.mp hq
    exact lt_of_lt_of_le hlt (hdom q hq' X)

private lemma envelope_lt_near {a r : ℝ} (hr : 0 ≤ r)
    {f : E → ℝ} (hf : Continuous f) {X : E}
    (hx : ∀ v ∈ paramBall r, phi a (X, v) < f X) :
    ∀ᶠ Y in 𝓝 X, envelope r (phi a) Y < f Y := by
  have h : ∀ᶠ Y in 𝓝 X, ∀ v ∈ paramBall r, phi a (Y, v) < f Y := by
    apply compact_tube (paramBall_compact r)
    intro v hv
    exact (isOpen_lt (phi_smooth a).continuous
      (hf.comp continuous_fst)).mem_nhds (hx v hv)
  filter_upwards [h] with Y hY
  obtain ⟨v, hv⟩ := max_exists hr (phi_smooth a).continuous Y
  rw [envelope_eq hv]
  exact hY v hv.1

private lemma smooth_extension {a k r : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hr : 1 < r) (hg : Gap a k r) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ Supports a F ∧
      (∀ w ∈ paramBall 1, F (PField w) = fParam w) ∧
      (∀ X, envelope r (phi a) X ≤ F X) ∧
      ∃ C B R : ℝ, ∀ X : E, R < ‖X‖ → F X = background a C X + B := by
  let J := envelope r (phi a)
  let U := interior {X | RegularMax r (phi a) X}
  have hr₀ : 0 ≤ r := by linarith
  have hK : ∀ w ∈ paramBall 1, PField w ∈ U := by
    intro w hw
    have h := (regular_contact ha hk hr hg hw).1
    exact mem_interior_iff_mem_nhds.mpr
      (regular_chart hr₀ (phi_smooth a) h).2
  obtain ⟨C, f, hf, hext⟩ := exterior_extension ha hk hr hg
    (U := U) isOpen_interior hK
  obtain ⟨d, hd, _, hclose⟩ := clearance hf.1.continuous hf.2.2.1
  obtain ⟨p, hp⟩ := smooth_hinge_exists d hd
  obtain ⟨B, hB⟩ := hp.2.2.2.1
  let F := joinFun p J f
  have heq : ∀ X, J X ≤ f X → F X = f X + B := by
    intro X hX
    unfold F joinFun
    rw [hB _ (sub_nonneg.mpr hX)]
    ring
  have hs : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro X
    by_cases hX : X ∈ U
    · have hreg : RegularMax r (phi a) X := interior_subset hX
      have hJ : ContDiffAt ℝ ∞ J X :=
        (regular_chart hr₀ (phi_smooth a) hreg).1
      exact hJ.add (hp.1.contDiffAt.comp X (hf.1.contDiffAt.sub hJ))
    · have hnear : F =ᶠ[𝓝 X] fun Y => f Y + B := by
        filter_upwards [envelope_lt_near hr₀ hf.1.continuous (hext X hX)] with Y hY
        exact heq Y hY.le
      exact (hf.1.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq hnear
  refine ⟨F, hs, join_supports hp (envelope_supports hr₀ a) hf.2.1,
    ?_, fun X => (join_bounds hp J f X).1, ?_⟩
  · intro w hw
    have hJ : J (PField w) = fParam w := (regular_contact ha hk hr hg hw).2
    have hlt := hclose w hw
    exact (join_left hp J f (show f (PField w) + d ≤ J (PField w) by
      rw [hJ]; exact hlt.le)).trans hJ
  · obtain ⟨R, hR⟩ := hf.2.2.2.2
    obtain ⟨S, _, hS⟩ := far_phi ha hr₀ C
    refine ⟨C, B, max R S, ?_⟩
    intro X hX
    have h₁ := hR X (lt_of_le_of_lt (le_max_left _ _) hX)
    have h₂ := hS X (lt_of_le_of_lt (le_max_right _ _) hX)
    have hJF : J X ≤ f X := by
      obtain ⟨v, hv⟩ := max_exists hr₀ (phi_smooth a).continuous X
      unfold J
      rw [envelope_eq hv, h₁]
      exact (h₂ v hv.1).le
    rw [heq X hJF, h₁]

private lemma directional_data {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (X H : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ F (X + t • H) H)
      (hessF F X H) 0 := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hg : ContDiff ℝ ∞ (fun Y => fderiv ℝ F Y H) :=
    hd.clm_apply contDiff_const
  have h := line_hasDerivAt (hg.differentiable (by simp)) X H 0
  simpa only [zero_smul, add_zero, hessF] using h

private lemma jet_matrix {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (X H : E) {a b : ℝ}
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ),
      F X + t * b + t * t * a ≤ F (X + t • H)) :
    fderiv ℝ F X H = b ∧ 2 * a ≤ hessF F X H := by
  have h := jet_bound
    (line_hasDerivAt (hF.differentiable (by simp)) X H)
    (directional_data hF X H) (a := a) (b := b)
    (by simpa only [zero_smul, add_zero] using hm)
  simpa only [zero_smul, add_zero] using h

private lemma hess_lower {a : ℝ} {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : Supports a F) (X H : E) :
    2 * a * frobNormSq H ≤ hessF F X H := by
  obtain ⟨b, hb⟩ := hs X H
  have h := (jet_matrix hF X H (a := a * frobNormSq H) (b := b)
    (Eventually.of_forall hb)).2
  linarith only [h]

private lemma hess_second_fderiv {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (X H : E) :
    hessF F X H = fderiv ℝ (fderiv ℝ F) X H H := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have h := line_hasDerivAt (hd.differentiable (by simp)) X H 0
  simp only [zero_smul, add_zero] at h
  exact (directional_data hF X H).unique
    ((ContinuousLinearMap.apply ℝ ℝ H).hasFDerivAt.comp_hasDerivAt 0 h)

private lemma compact_norm_bound {A : Type*} [NormedAddCommGroup A]
    {g : E → A} (hg : Continuous g) (R : ℝ) (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ X : E, ‖X‖ ≤ R → ‖g X‖ ≤ L := by
  obtain ⟨Y, _, hm⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨0, by simpa [Metric.mem_closedBall] using hR⟩ hg.norm.continuousOn
  refine ⟨‖g Y‖, norm_nonneg (g Y), ?_⟩
  intro X hX
  exact hm (show X ∈ Metric.closedBall (0 : E) R by
    rwa [Metric.mem_closedBall, dist_zero_right])

private lemma hess_upper_compact {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ L : ℝ, ∀ X : E, ‖X‖ ≤ R → ∀ H : E,
      hessF F X H ≤ L * frobNormSq H := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hdd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ F)) :=
    hd.fderiv_right (by simp)
  obtain ⟨L, hL, hm⟩ := compact_norm_bound
    (g := fderiv ℝ (fderiv ℝ F)) hdd.continuous R hR
  refine ⟨L, ?_⟩
  intro X hX H
  let A := fderiv ℝ (fderiv ℝ F) X
  have hA : ‖A‖ ≤ L := hm X hX
  rw [hess_second_fderiv hF]
  calc
    A H H ≤ ‖A H H‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖A H‖ * ‖H‖ := (A H).le_opNorm H
    _ ≤ (‖A‖ * ‖H‖) * ‖H‖ :=
      mul_le_mul_of_nonneg_right (A.le_opNorm H) (norm_nonneg H)
    _ = ‖A‖ * ‖H‖ ^ 2 := by ring
    _ ≤ L * frobNormSq H :=
      mul_le_mul hA (norm_sq_le_mSq H) (sq_nonneg _) hL

private lemma hess_upper_far {a C B R : ℝ} {F : E → ℝ}
    (hF : ContDiff ℝ ∞ F)
    (hfar : ∀ X : E, R < ‖X‖ →
      F X = (1 / 2 : ℝ) * (background a C X + B))
    {X : E} (hX : R < ‖X‖) (H : E) :
    hessF F X H ≤ (4 * a + 2) * frobNormSq H := by
  let b := (1 / 2 : ℝ) * ((4 * a + 2) * (2 * frobInner X H))
  let c := (1 / 2 : ℝ) * ((4 * a + 2) * frobNormSq H)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), R < ‖X + t • H‖ := by
    have hc : Continuous (fun t : ℝ => ‖X + t • H‖) := by fun_prop
    exact (isOpen_lt continuous_const hc).mem_nhds (by simpa using hX)
  have hd := directional_data hF X H
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ),
      -F (X + (0 : ℝ) • H) + t * (-b) + t * t * (-c) ≤ -F (X + t • H) := by
    filter_upwards [hnear] with t ht
    rw [zero_smul, add_zero, hfar X hX, hfar _ ht, background_line]
    unfold b c
    exact le_of_eq (by ring)
  have hj := (jet_bound
    (fun t => (line_hasDerivAt (hF.differentiable (by simp)) X H t).neg)
    hd.neg hm).2
  unfold c at hj
  linarith only [hj]

private lemma half_supports {a : ℝ} {F : E → ℝ} (hs : Supports a F) :
    Supports (a / 2) (fun X => (1 / 2 : ℝ) * F X) := by
  intro X H
  obtain ⟨b, hb⟩ := hs X H
  refine ⟨b / 2, ?_⟩
  intro t
  dsimp only
  linarith only [hb t]

private lemma half_contact_grad {a r : ℝ} (hr : 0 ≤ r) {F : E → ℝ}
    (hF : ContDiff ℝ ∞ F)
    (hval : ∀ w ∈ paramBall 1, F (PField w) = fParam w)
    (hdom : ∀ X, envelope r (phi a) X ≤ F X)
    (hr' : 1 ≤ r) (v : V) (hv : vecNorm v ≤ 1) :
    gradF (fun X => (1 / 2 : ℝ) * F X) (PField v) = (1 / 2 : ℝ) • GField v := by
  let f := fun X => (1 / 2 : ℝ) * F X
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hF
  have hv' : v ∈ paramBall r := paramBall_mono hr' hv
  have hline : ∀ H : E, fderiv ℝ f (PField v) H =
      (1 / 2 : ℝ) * frobInner (GField v) H := by
    intro H
    apply (jet_matrix hf (PField v) H
      (a := (1 / 2 : ℝ) * (a * frobNormSq H))
      (b := (1 / 2 : ℝ) * frobInner (GField v) H) ?_).1
    apply Eventually.of_forall
    intro t
    have h := (le_envelope hr (phi_smooth a).continuous
      (PField v + t • H) hv').trans (hdom _)
    rw [phi_contact_line] at h
    unfold f
    rw [hval v hv]
    linarith only [h]
  ext i j
  change fderiv ℝ f (PField v) (Pi.single i (Pi.single j (1 : ℝ))) =
    (1 / 2 : ℝ) * GField v i j
  rw [hline, inner_single]

private lemma build_density {a k r : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hr : 1 < r) (hg : Gap a k r) :
    ∃ (L : ℝ) (f : E → ℝ), IsUniformlyConvexDensity f a L ∧
      ∀ v : V, vecNorm v ≤ 1 → gradF f (PField v) = (1 / 2 : ℝ) • GField v := by
  obtain ⟨F, hF, hs, hval, hdom, C, B, R, hfar⟩ :=
    smooth_extension ha hk hr hg
  let f := fun X => (1 / 2 : ℝ) * F X
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hF
  have hfs : Supports (a / 2) f := half_supports hs
  have hfar' : ∀ X : E, R < ‖X‖ →
      f X = (1 / 2 : ℝ) * (background a C X + B) := by
    intro X hX
    unfold f
    rw [hfar X hX]
  obtain ⟨L, hL⟩ := hess_upper_compact hf (max R 0) (le_max_right _ _)
  let Λ := max a (max L (4 * a + 2))
  refine ⟨Λ, f, ⟨ha, le_max_left _ _, hf, ?_⟩, ?_⟩
  · intro X H
    constructor
    · have h := hess_lower hf hfs X H
      linarith only [h]
    · by_cases hX : ‖X‖ ≤ max R 0
      · exact (hL X hX H).trans
          (mul_le_mul_of_nonneg_right
            ((le_max_left L (4 * a + 2)).trans (le_max_right a _))
            (mSq_nonneg H))
      · have hR : R < ‖X‖ :=
          lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hX)
        exact (hess_upper_far hf hfar' hR H).trans
          (mul_le_mul_of_nonneg_right
            ((le_max_right L (4 * a + 2)).trans (le_max_right a _))
            (mSq_nonneg H))
  · exact half_contact_grad (by linarith) hF hval hdom hr.le

end

theorem exists_local_density :
    ∃ (lam₀ Lam₀ : ℝ) (F₀ : Mat 10 3 → ℝ),
      IsUniformlyConvexDensity F₀ lam₀ Lam₀ ∧
      (∀ v : Vec 3, vecNorm v ≤ 1 → gradF F₀ (PField v) = (1 / 2 : ℝ) • GField v) ∧
      gradF F₀ 0 = 0 := by
  obtain ⟨a, k, r, ha, hk, hr, hg⟩ := choose_gap
  obtain ⟨L, F, hF, hgrad⟩ := build_density ha hk hr hg
  refine ⟨a, L, F, hF, hgrad, ?_⟩
  have h := hgrad 0 (by rw [vNorm_zero]; norm_num)
  simpa [PField_zero, GField_zero] using h

end TorusGradFlow.Proofs
