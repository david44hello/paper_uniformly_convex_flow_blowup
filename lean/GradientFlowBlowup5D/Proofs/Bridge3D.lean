-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import GradientFlowBlowup5D.Proofs.EnergyUniqueness
public import TorusGradFlow.Defs
public import TorusGradFlow.Proofs.GlobalExtension
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bridge from 3D Classical Solution (`TorusGradFlow`) to Unified `GradientFlowBlowup5D` Framework

This module lifts the 3D classical uniformly convex gradient flow solution (`m = 22`) from
`TorusGradFlow.Proofs.exists_dim3_classical_example` into the unified `IsUniformlyConvexDensity`
and `IsEnergySolution` predicates of `GradientFlowBlowup5D` for `n = 3` and every `n > 3`,
closing Theorem 1.1 (`\label{main3}`) and providing the `n ≥ 3` witness for Corollary 1.3
(`\label{sharp}`).
-/

@[expose] public section

open scoped ContDiff BigOperators
open MeasureTheory Set Filter Topology

namespace GradientFlowBlowup5D

namespace Proofs

/-! ### Equivalence of `IsUniformlyConvexDensity` and basic identities -/

private lemma frobInner_eq_torus {m n : ℕ} (A B : Mat m n) :
    GradientFlowBlowup5D.frobInner A B = TorusGradFlow.frobInner A B := rfl

private lemma frobNormSq_eq_torus {m n : ℕ} (A : Mat m n) :
    GradientFlowBlowup5D.frobNormSq A = TorusGradFlow.frobNormSq A := rfl

private lemma vecNormSq_eq_torus {m : ℕ} (v : Fin m → ℝ) :
    GradientFlowBlowup5D.vecNormSq v = TorusGradFlow.vecNormSq v := rfl

private lemma vecNorm_eq_torus {m : ℕ} (v : Fin m → ℝ) :
    GradientFlowBlowup5D.vecNorm v = TorusGradFlow.vecNorm v := rfl

private lemma fluxOf_eq_gradF {m n : ℕ} (F : Mat m n → ℝ) (P : Mat m n) :
    fluxOf F P = TorusGradFlow.gradF F P := rfl

private lemma spatialGradAt_eq_torus {m n : ℕ} (u : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    spatialGradAt u x = TorusGradFlow.spatialGrad u x := rfl

private lemma spatialDivAt_eq_torus {m n : ℕ} (A : (Fin n → ℝ) → Mat m n) (x : Fin n → ℝ) :
    spatialDivAt A x = TorusGradFlow.rowDiv A x := rfl

private lemma isPeriodic2Pi_eq_torus {n : ℕ} {E : Type*} (f : (Fin n → ℝ) → E) :
    IsPeriodic2Pi n f = TorusGradFlow.IsPeriodic f := rfl

private lemma isOnSingSet3_eq_torus {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    IsOnSingSet3 hn x = TorusGradFlow.IsZeroMod2Pi3 hn x := rfl

private lemma hessF_eq_iteratedFDeriv {m n : ℕ} {F : Mat m n → ℝ} (hF : ContDiff ℝ ∞ F)
    (P V : Mat m n) :
    TorusGradFlow.hessF F P V = iteratedFDeriv ℝ 2 F P ![V, V] := by
  have h1 : iteratedFDeriv ℝ 2 F P ![V, V] = fderiv ℝ (fderiv ℝ F) P V V := by
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
    rfl
  rw [h1]
  unfold TorusGradFlow.hessF
  have hd : DifferentiableAt ℝ (fderiv ℝ F) P :=
    (hF.fderiv_right (m := ∞) le_rfl).contDiffAt.differentiableAt (by simp)
  have hclm : HasFDerivAt (fun Y : Mat m n => fderiv ℝ F Y V)
      ((fderiv ℝ F P).comp (0 : Mat m n →L[ℝ] Mat m n) + (fderiv ℝ (fderiv ℝ F) P).flip V) P :=
    hd.hasFDerivAt.clm_apply (hasFDerivAt_const V P)
  rw [hclm.fderiv]
  simp

private lemma uniformConvex_of_torus {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (h : TorusGradFlow.IsUniformlyConvexDensity F lam Lam) :
    IsUniformlyConvexDensity m n F lam Lam := by
  obtain ⟨hlam, hle, hsm, hhess⟩ := h
  refine ⟨hlam, hle, hsm, fun P V => ?_⟩
  rw [← hessF_eq_iteratedFDeriv hsm P V]
  exact hhess P V

/-! ### Classical smooth periodic Lipschitz solution → `GradientFlowBlowup5D.IsEnergySolution` -/

private lemma partialX_smooth_3d {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin n) :
    ContDiff ℝ ∞ (fun x => partialX f j x) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private lemma partialX_mul_3d {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    partialX (fun y => f y * g y) k x = partialX f k x * g x + f x * partialX g k x := by
  have h := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single k (1 : ℝ)))
    (fderiv_fun_mul hf hg)
  have h2 : partialX (fun y => f y * g y) k x =
      f x * partialX g k x + g x * partialX f k x := h
  rw [h2]; ring

private lemma cell_div_any {n : ℕ} (g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (hg : ∀ k, ContDiff ℝ ∞ (g k)) (hp : ∀ k, IsPeriodic2Pi (n + 1) (g k)) :
    ∫ x in torusCell (n + 1), ∑ k, partialX (g k) k x = 0 := by
  have hle : (fun _ : Fin (n + 1) => -Real.pi) ≤ (fun _ => Real.pi) := fun _ => by
    show -Real.pi ≤ Real.pi; linarith [Real.pi_pos]
  have hc : Continuous (fun x => ∑ k, fderiv ℝ (g k) x (Pi.single k (1 : ℝ))) :=
    (ContDiff.sum fun k _ => partialX_smooth_3d (hg k) k).continuous
  have h := integral_divergence_of_hasFDerivAt_off_countable'
    (fun _ : Fin (n + 1) => -Real.pi) (fun _ => Real.pi) hle g (fun k x => fderiv ℝ (g k) x) ∅
    Set.countable_empty (fun k => (hg k).continuous.continuousOn)
    (fun x _ k => ((hg k).contDiffAt.differentiableAt (by simp)).hasFDerivAt)
    (hc.continuousOn.integrableOn_compact isCompact_Icc)
  have hs : torusCell (n + 1) =ᵐ[volume]
      Set.Icc (fun _ : Fin (n + 1) => -Real.pi) (fun _ => Real.pi) := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc (f := fun _ : Fin (n + 1) => -Real.pi)
      (g := fun _ => Real.pi)
  have key : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
      g i (Fin.insertNth (α := fun _ => ℝ) i Real.pi y) =
        g i (Fin.insertNth (α := fun _ => ℝ) i (-Real.pi) y) := by
    intro i y
    have h1 := hp i (Fin.insertNth (α := fun _ => ℝ) i (-Real.pi) y)
      (Pi.single i 1 : Fin (n + 1) → ℤ)
    have h2 : (fun l => (Fin.insertNth (α := fun _ => ℝ) i (-Real.pi) y : Fin (n + 1) → ℝ) l +
        2 * Real.pi * (((Pi.single i 1 : Fin (n + 1) → ℤ) l : ℤ) : ℝ)) =
        Fin.insertNth (α := fun _ => ℝ) i Real.pi y := by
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

private lemma cell_partial_any {n : ℕ} {Φ : (Fin (n + 1) → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hp : IsPeriodic2Pi (n + 1) Φ) (j : Fin (n + 1)) :
    ∫ x in torusCell (n + 1), partialX Φ j x = 0 := by
  have h := cell_div_any (fun k : Fin (n + 1) => if k = j then Φ else fun _ => 0)
    (fun k => by
      by_cases hk : k = j
      · rw [ite_eq_left hk]; exact hΦ
      · rw [ite_eq_right hk]; exact contDiff_const)
    (fun k => by
      by_cases hk : k = j
      · rw [ite_eq_left hk]; exact hp
      · rw [ite_eq_right hk]; exact fun _ _ => rfl)
  have e : (fun x => partialX Φ j x) =
      fun x => ∑ k : Fin (n + 1), partialX (if k = j then Φ else fun _ => 0) k x := by
    funext x
    symm
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro k _ hk
      rw [ite_eq_right hk]
      exact congrArg (fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => L (Pi.single k (1 : ℝ)))
        (hasFDerivAt_const (0 : ℝ) x).fderiv
    · intro h0; exact absurd (Finset.mem_univ j) h0
  exact (congrArg (fun F : (Fin (n + 1) → ℝ) → ℝ => ∫ x in torusCell (n + 1), F x) e).trans h

private lemma cell_ibp_any {n : ℕ} {f g : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfp : IsPeriodic2Pi (n + 1) f) (hgp : IsPeriodic2Pi (n + 1) g) (j : Fin (n + 1)) :
    ∫ x in torusCell (n + 1), partialX f j x * g x =
      -(∫ x in torusCell (n + 1), f x * partialX g j x) := by
  have hprod : ContDiff ℝ ∞ (fun x => f x * g x) := hf.mul hg
  have hprod_p : IsPeriodic2Pi (n + 1) (fun x => f x * g x) := fun x k => by
    dsimp only
    rw [hfp x k, hgp x k]
  have h0 := cell_partial_any hprod hprod_p j
  have heq : (fun x => partialX (fun y => f y * g y) j x) =
      fun x => partialX f j x * g x + f x * partialX g j x :=
    funext fun x => partialX_mul_3d (hf.contDiffAt.differentiableAt (by simp))
      (hg.contDiffAt.differentiableAt (by simp)) j
  rw [heq] at h0
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : torusCell (n + 1) ⊆ Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (-Real.pi) Real.pi :=
    fun _ hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
  have hi1 : IntegrableOn (fun x => partialX f j x * g x) (torusCell (n + 1)) volume :=
    (((partialX_smooth_3d hf j).continuous.mul hg.continuous).continuousOn.integrableOn_compact
      hcomp).mono_set hsub
  have hi2 : IntegrableOn (fun x => f x * partialX g j x) (torusCell (n + 1)) volume :=
    ((hf.continuous.mul (partialX_smooth_3d hg j).continuous).continuousOn.integrableOn_compact
      hcomp).mono_set hsub
  rw [integral_add hi1 hi2] at h0
  linarith

private lemma partialX_bound_of_lip {m n : ℕ} {L : ℝ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    (_hL : 0 ≤ L) (hf : ContDiff ℝ ∞ f)
    (hlip : ∀ x y : Fin n → ℝ, vecNorm (f x - f y) ≤ L * vecNorm (x - y))
    (x : Fin n → ℝ) (a : Fin m) (j : Fin n) :
    |partialX (fun y => f y a) j x| ≤ L := by
  have hd : HasDerivAt (fun s : ℝ => f (x + s • Pi.single j (1 : ℝ)) a)
      (partialX (fun y => f y a) j x) 0 := by
    have hfa : ContDiff ℝ ∞ (fun y => f y a) := contDiff_pi.1 hf a
    let line : ℝ →L[ℝ] (Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun s => s • Pi.single j (1 : ℝ)
          map_add' := fun r s => add_smul r s _
          map_smul' := fun c r => by simp [smul_smul] }
    have haff : HasFDerivAt (fun s : ℝ => x + s • Pi.single j (1 : ℝ)) line 0 :=
      line.hasFDerivAt.const_add x
    have hc := HasFDerivAt.comp (g := fun y => f y a) (0 : ℝ)
      (by simpa using (hfa.contDiffAt.differentiableAt (by simp)).hasFDerivAt) haff
    have h1 : line 1 = Pi.single j (1 : ℝ) := by simp [line]
    have hd' : HasDerivAt (fun s : ℝ => f (x + s • Pi.single j (1 : ℝ)) a)
        ((fderiv ℝ (fun y => f y a) x).comp line 1) 0 := hc.hasDerivAt
    simpa [partialX, ContinuousLinearMap.comp_apply, h1] using hd'
  have hlim : Tendsto (fun s : ℝ => |s⁻¹ * (f (x + s • Pi.single j (1 : ℝ)) a - f x a)|)
      (nhdsWithin 0 {0}ᶜ) (nhds |partialX (fun y => f y a) j x|) := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hd
    exact (continuous_abs.continuousAt.tendsto.comp hslope).congr fun s => by
      simp [smul_eq_mul]
  have hle : ∀ᶠ s in nhdsWithin (0 : ℝ) {0}ᶜ,
      |s⁻¹ * (f (x + s • Pi.single j (1 : ℝ)) a - f x a)| ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsne : s ≠ 0 := hs
    have hcomp : |f (x + s • Pi.single j (1 : ℝ)) a - f x a| ≤
        vecNorm (f (x + s • Pi.single j (1 : ℝ)) - f x) := by
      unfold vecNorm vecNormSq vecInner
      have hsq : (f (x + s • Pi.single j (1 : ℝ)) a - f x a) ^ 2 ≤
          ∑ b : Fin m, (f (x + s • Pi.single j (1 : ℝ)) b - f x b) *
            (f (x + s • Pi.single j (1 : ℝ)) b - f x b) := by
        rw [sq]
        exact Finset.single_le_sum
          (f := fun b : Fin m => (f (x + s • Pi.single j (1 : ℝ)) b - f x b) *
            (f (x + s • Pi.single j (1 : ℝ)) b - f x b))
          (fun b _ => mul_self_nonneg _) (Finset.mem_univ a)
      calc |f (x + s • Pi.single j (1 : ℝ)) a - f x a|
          = Real.sqrt ((f (x + s • Pi.single j (1 : ℝ)) a - f x a) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq
    have hdx : vecNorm ((x + s • Pi.single j (1 : ℝ)) - x) = |s| := by
      rw [add_sub_cancel_left]
      unfold vecNorm vecNormSq vecInner
      have hsum : ∑ i : Fin n, (s • Pi.single j (1 : ℝ) : Fin n → ℝ) i *
          (s • Pi.single j (1 : ℝ) : Fin n → ℝ) i = s ^ 2 := by
        rw [Finset.sum_eq_single j]
        · simp [sq]
        · intro i _ hi; simp [hi]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum, Real.sqrt_sq_eq_abs]
    have hl := hlip (x + s • Pi.single j (1 : ℝ)) x
    rw [hdx] at hl
    rw [abs_mul, abs_inv]
    calc |s|⁻¹ * |f (x + s • Pi.single j (1 : ℝ)) a - f x a|
        ≤ |s|⁻¹ * (L * |s|) := mul_le_mul_of_nonneg_left (hcomp.trans hl) (inv_nonneg.2 (abs_nonneg s))
      _ = L := by field_simp [abs_ne_zero.2 hsne]
  exact le_of_tendsto hlim hle

/-- Convert a classical smooth periodic uniformly Lipschitz solution of `u_t = div DF(Du)` on
`𝕋^{n+1} × [-1, 0]` directly into `GradientFlowBlowup5D.IsEnergySolution`. -/
theorem classical_to_unified_energy {m n : ℕ} {lam Lam L : ℝ}
    {F : Mat m (n + 1) → ℝ} {u : (Fin (n + 1) → ℝ) → ℝ → (Fin m → ℝ)}
    (hF : IsUniformlyConvexDensity m (n + 1) F lam Lam)
    (hL : 0 ≤ L)
    (hper : ∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic2Pi (n + 1) (fun x => u x t))
    (hsmooth : ContDiffOn ℝ ∞ (fun p : (Fin (n + 1) → ℝ) × ℝ => u p.1 p.2)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0))
    (hcont : ContinuousOn (fun p : (Fin (n + 1) → ℝ) × ℝ => u p.1 p.2)
      (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0))
    (hlip : ∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ x y : Fin (n + 1) → ℝ,
      vecNorm (u x t - u y t) ≤ L * vecNorm (x - y))
    (hpde : ∀ x : Fin (n + 1) → ℝ, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
      deriv (fun s => u x s) t =
        spatialDivAt (fun y => fluxOf F (spatialGradAt (fun z => u z t) y)) x) :
    IsEnergySolution m (n + 1) F (fun x => u x (-1)) u := by
  let Du : (Fin (n + 1) → ℝ) → ℝ → Mat m (n + 1) :=
    fun x t => if t ∈ Set.Ioo (-1 : ℝ) 0 then spatialGradAt (fun y => u y t) x else 0
  have hcomp_cell : IsCompact (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub_cell : torusCell (n + 1) ⊆
      Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (-Real.pi) Real.pi :=
    fun _ hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
  have hvol_cell : volume (torusCell (n + 1)) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub_cell) hcomp_cell.measure_lt_top
  have hvol_st : volume (torusCell (n + 1) ×ˢ Set.Ioo (-1 : ℝ) 0) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hvol_cell (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hslice_sm : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, ContDiff ℝ ∞ (fun x => u x t) := by
    intro t ht
    rw [contDiff_iff_contDiffAt]
    intro x
    have hopen : IsOpen (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 : Set ((Fin (n + 1) → ℝ) × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    have hpt := hsmooth.contDiffAt
      (hopen.mem_nhds (show (x, t) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 from ⟨Set.mem_univ x, ht⟩))
    exact hpt.comp x (contDiff_id.prodMk contDiff_const).contDiffAt
  have hDu_cont : ContinuousOn (fun p : (Fin (n + 1) → ℝ) × ℝ => Du p.1 p.2)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
    have hopen : IsOpen (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 : Set ((Fin (n + 1) → ℝ) × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    have hsg_cont : ContinuousOn (fun p : (Fin (n + 1) → ℝ) × ℝ => spatialGradAt (fun y => u y p.2) p.1)
        (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
      refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun j => ?_
      have hua : ContDiffOn ℝ ∞ (fun p : (Fin (n + 1) → ℝ) × ℝ => u p.1 p.2 a)
          (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := (contDiffOn_pi.1 hsmooth) a
      have hfd : ContinuousOn (fun p : (Fin (n + 1) → ℝ) × ℝ =>
          fderiv ℝ (fun q : (Fin (n + 1) → ℝ) × ℝ => u q.1 q.2 a) p (Pi.single j 1, 0))
          (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
        intro p hp
        have hcd := (hua.contDiffAt (hopen.mem_nhds hp)).fderiv_right (m := ∞) le_rfl
        exact (hcd.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
      refine hfd.congr fun p hp => ?_
      have hpt := (hua.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
      have hc := HasFDerivAt.comp (g := fun q : (Fin (n + 1) → ℝ) × ℝ => u q.1 q.2 a) p.1
        hpt.hasFDerivAt ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
      have heq := congrArg (fun T : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => T (Pi.single j 1)) hc.fderiv
      change (fderiv ℝ ((fun q : (Fin (n + 1) → ℝ) × ℝ => u q.1 q.2 a) ∘ fun y => (y, p.2)) p.1)
          (Pi.single j 1) = _
      simpa [ContinuousLinearMap.comp_apply] using heq
    refine hsg_cont.congr fun p hp => ?_
    dsimp only [Du]
    rw [ite_eq_left hp.2]
  have hDu_per : ∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic2Pi (n + 1) (fun x => Du x t) := by
    intro t _ x k
    by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 0
    · simp only [Du, ite_eq_left ht]
      funext a j
      have hua : ContDiff ℝ ∞ (fun y => u y t a) := contDiff_pi.1 (hslice_sm t ht) a
      have htr : HasFDerivAt (fun z : Fin (n + 1) → ℝ => fun i => z i + 2 * Real.pi * (k i : ℝ))
          (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) x := (hasFDerivAt_id x).add_const _
      have hc := HasFDerivAt.comp (g := fun y => u y t a) x
        (hua.contDiffAt.differentiableAt (by simp)).hasFDerivAt htr
      have heq : ((fun y => u y t a) ∘ fun z : Fin (n + 1) → ℝ => fun i => z i + 2 * Real.pi * (k i : ℝ)) =
          fun z => u z t a := funext fun z => congrFun (hper t ⟨ht.1.le, ht.2.le⟩ z k) a
      rw [heq] at hc
      exact (congrArg (fun T : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => T (Pi.single j 1)) hc.fderiv).symm
    · dsimp only [Du]
      rw [ite_eq_right ht, ite_eq_right ht]
  have hvn_sq : Continuous (vecNormSq (m := m)) := by unfold vecNormSq vecInner; fun_prop
  have hfn_sq : Continuous (frobNormSq (m := m) (n := n + 1)) := by
    unfold frobNormSq frobInner; fun_prop
  refine ⟨Du, hper, hDu_per, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Filter.EventuallyEq.rfl, ?_⟩
  -- u(·, t) ∈ L²
  · intro t ht
    have hct : Continuous (fun x => u x t) :=
      continuousOn_univ.1 <| hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨Set.mem_univ _, ht⟩)
    exact ⟨hct.aestronglyMeasurable,
      ((hvn_sq.comp hct).continuousOn.integrableOn_compact hcomp_cell).mono_set hsub_cell⟩
  -- C([-1, 0]; L²)
  · intro t ht ε hε
    let K : Set ((Fin (n + 1) → ℝ) × ℝ) :=
      (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (-Real.pi) Real.pi) ×ˢ Set.Icc (-1 : ℝ) 0
    have hK_comp : IsCompact K := hcomp_cell.prod isCompact_Icc
    have hu_unif : UniformContinuousOn (fun p : (Fin (n + 1) → ℝ) × ℝ => u p.1 p.2) K :=
      hK_comp.uniformContinuousOn_of_continuous (hcont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl))
    have hdiff_unif : UniformContinuousOn (fun p : (Fin (n + 1) → ℝ) × ℝ => vecNormSq (u p.1 p.2 - u p.1 t)) K := by
      have hct : Continuous (fun x => u x t) :=
        continuousOn_univ.1 <| hcont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x _ => ⟨Set.mem_univ _, ht⟩)
      have hcd : ContinuousOn (fun p : (Fin (n + 1) → ℝ) × ℝ => vecNormSq (u p.1 p.2 - u p.1 t)) K :=
        hvn_sq.continuousOn.comp
          ((hcont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)).sub
            (hct.continuousOn.comp continuous_fst.continuousOn (fun _ _ => Set.mem_univ _)))
          (fun _ _ => Set.mem_univ _)
      exact hK_comp.uniformContinuousOn_of_continuous hcd
    set η : ℝ := ε / ((volume (torusCell (n + 1))).toReal + 1)
    have hη_pos : 0 < η := by
      have := ENNReal.toReal_nonneg (a := volume (torusCell (n + 1)))
      positivity
    rw [Metric.uniformContinuousOn_iff] at hdiff_unif
    obtain ⟨δ, hδ_pos, hδ⟩ := hdiff_unif η hη_pos
    refine ⟨δ, hδ_pos, fun s hs hst => ?_⟩
    have hpw : ∀ x ∈ torusCell (n + 1), vecNormSq (u x s - u x t) ≤ η := by
      intro x hx
      have hcl := hδ (x, s) ⟨hsub_cell hx, hs⟩ (x, t) ⟨hsub_cell hx, ht⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        exact hst)
      simp only [sub_self, vecNormSq, vecInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        Real.dist_eq, sub_zero] at hcl
      exact (le_abs_self _).trans hcl.le
    have hcs : Continuous (fun x => vecNormSq (u x s - u x t)) := by
      have hcs1 : Continuous (fun x => u x s) :=
        continuousOn_univ.1 <| hcont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x _ => ⟨Set.mem_univ _, hs⟩)
      have hct1 : Continuous (fun x => u x t) :=
        continuousOn_univ.1 <| hcont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x _ => ⟨Set.mem_univ _, ht⟩)
      exact hvn_sq.comp (hcs1.sub hct1)
    have hint1 : IntegrableOn (fun x => vecNormSq (u x s - u x t)) (torusCell (n + 1)) volume :=
      (hcs.continuousOn.integrableOn_compact hcomp_cell).mono_set hsub_cell
    have hint2 : IntegrableOn (fun _ : Fin (n + 1) → ℝ => η) (torusCell (n + 1)) volume :=
      integrableOn_const (hs := hvol_cell.ne)
    have hle := integral_mono_ae hint1 hint2 (by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with x hx
      exact hpw x hx)
    rw [setIntegral_const, smul_eq_mul] at hle
    have hlt : (volume (torusCell (n + 1))).toReal * η < ε := by
      have hden : 0 < (volume (torusCell (n + 1))).toReal + 1 := by
        have := ENNReal.toReal_nonneg (a := volume (torusCell (n + 1)))
        linarith
      calc (volume (torusCell (n + 1))).toReal * η
          = ε * ((volume (torusCell (n + 1))).toReal / ((volume (torusCell (n + 1))).toReal + 1)) := by
            simp only [η]; ring
        _ < ε * 1 := by
            gcongr
            rw [div_lt_one hden]
            linarith
        _ = ε := mul_one ε
    have hmr : volume.real (torusCell (n + 1)) = (volume (torusCell (n + 1))).toReal := rfl
    rw [hmr] at hle
    linarith
  -- u spacetime measurable & integrable
  · exact (hcont.mono (Set.prod_mono (Set.subset_univ _) Set.Ioo_subset_Icc_self)).aestronglyMeasurable
      (MeasurableSet.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) measurableSet_Ioo)
  · exact ((hvn_sq.continuousOn.comp (hcont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl))
      (fun _ _ => Set.mem_univ _)).integrableOn_compact (hcomp_cell.prod isCompact_Icc)).mono_set
      (Set.prod_mono hsub_cell Set.Ioo_subset_Icc_self)
  -- Du spacetime measurable & integrable
  · exact (hDu_cont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)).aestronglyMeasurable
      (MeasurableSet.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) measurableSet_Ioo)
  · have hm : AEStronglyMeasurable (fun p : (Fin (n + 1) → ℝ) × ℝ => frobNormSq (Du p.1 p.2))
        (volume.restrict (torusCell (n + 1) ×ˢ Set.Ioo (-1 : ℝ) 0)) :=
      hfn_sq.comp_aestronglyMeasurable <|
        (hDu_cont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)).aestronglyMeasurable
          (MeasurableSet.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) measurableSet_Ioo)
    refine Integrable.mono'
      (integrableOn_const (C := (m : ℝ) * ((n + 1 : ℕ) : ℝ) * L ^ 2) (hs := hvol_st.ne)) hm ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) measurableSet_Ioo)] with ⟨x, t⟩ ⟨_, ht⟩
    have hnn : 0 ≤ frobNormSq (Du x t) := by
      unfold frobNormSq frobInner
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    rw [Real.norm_of_nonneg hnn]
    simp only [Du, ite_eq_left ht]
    calc frobNormSq (spatialGradAt (fun y => u y t) x)
        = ∑ a : Fin m, ∑ j : Fin (n + 1),
            partialX (fun y => u y t a) j x * partialX (fun y => u y t a) j x := rfl
      _ ≤ ∑ _a : Fin m, ∑ _j : Fin (n + 1), L ^ 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => ?_
          have hb := partialX_bound_of_lip hL (hslice_sm t ht) (hlip t ⟨ht.1.le, ht.2.le⟩) x a j
          have hsq : partialX (fun y => u y t a) j x * partialX (fun y => u y t a) j x =
              |partialX (fun y => u y t a) j x| ^ 2 := by rw [← sq, sq_abs]
          rw [hsq]
          exact sq_le_sq' (by linarith [abs_nonneg (partialX (fun y => u y t a) j x)]) hb
      _ = (m : ℝ) * ((n + 1 : ℕ) : ℝ) * L ^ 2 := by simp [mul_assoc]
  -- Distributional spatial gradient for EVERY t ∈ (-1, 0)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht ψ hψ_sm hψ_per a j
    simp only [Du, ite_eq_left ht]
    exact cell_ibp_any (contDiff_pi.1 (hslice_sm t ht) a) hψ_sm
      (fun x k => congrFun (hper t ⟨ht.1.le, ht.2.le⟩ x k) a) hψ_per j
  -- Distributional PDE on T^{n+1} × (-1, 0)
  · intro φ hφ_sm hφ_per ⟨a, b, ha, hab, hb, hsupp⟩
    -- Integrand vanishes outside [a, b] ⊂ (-1, 0), and on [a, b] both u and φ are C^∞
    have hK_ab : IsCompact ((Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (-Real.pi) Real.pi) ×ˢ
        Set.Icc a b) := hcomp_cell.prod isCompact_Icc
    have hsub_ab : torusCell (n + 1) ×ˢ Set.Ioo (-1 : ℝ) 0 ⊇ torusCell (n + 1) ×ˢ Set.Icc a b :=
      Set.prod_mono Subset.rfl fun t ht => ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
    have hms_st : NullMeasurableSet (torusCell (n + 1) ×ˢ Set.Ioo (-1 : ℝ) 0) volume :=
      (MeasurableSet.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
        measurableSet_Ioo).nullMeasurableSet
    -- Reduce both sides to torusCell (n+1) ×ˢ Set.Icc a b
    have hL_red : ∫ p in torusCell (n + 1) ×ˢ Set.Ioo (-1 : ℝ) 0,
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
      ∫ p in torusCell (n + 1) ×ˢ Set.Icc a b,
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hms_st hsub_ab ?_
      have hopen_c : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
      refine Filter.Eventually.of_forall fun ⟨x, t⟩ ⟨⟨_, _⟩, hnot⟩ => ?_
      have ht_not : t ∉ Set.Icc a b := fun ht => hnot ⟨‹_›, ht⟩
      have hzero : (fun s => φ (x, s)) =ᶠ[nhds t] (fun _ => (0 : Fin m → ℝ)) :=
        Filter.eventually_of_mem (hopen_c.mem_nhds ht_not) fun s hs => hsupp x s hs
      rw [hzero.deriv_eq, deriv_const]
      simp [vecInner]
    have hR_red : ∫ p in torusCell (n + 1) ×ˢ Set.Ioo (-1 : ℝ) 0,
        frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) =
      ∫ p in torusCell (n + 1) ×ˢ Set.Icc a b,
        frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hms_st hsub_ab ?_
      refine Filter.Eventually.of_forall fun ⟨x, t⟩ ⟨⟨hx, _⟩, hnot⟩ => ?_
      have ht_not : t ∉ Set.Icc a b := fun ht => hnot ⟨hx, ht⟩
      have hfun : (fun y => φ (y, t)) = fun _ => (0 : Fin m → ℝ) := funext fun y => hsupp y t ht_not
      have hsg : spatialGradAt (fun y => φ (y, t)) x = 0 := by
        funext c j
        change fderiv ℝ (fun y => φ (y, t) c) x (Pi.single j 1) = 0
        have hfc : (fun y => φ (y, t) c) = fun _ => (0 : ℝ) :=
          funext fun y => congrFun (congrFun hfun y) c
        rw [hfc]; simp
      rw [hsg]; simp [frobInner]
    -- Also shrink time interval to [a', b'] with -1 < a' < a ≤ b < b' < 0 so φ = 0 at a' and b'
    set a' : ℝ := (-1 + a) / 2
    set b' : ℝ := b / 2
    have ha'_gt : -1 < a' := by change -1 < (-1 + a) / 2; linarith
    have ha'_lt : a' < a := by change (-1 + a) / 2 < a; linarith
    have hb'_gt : b < b' := by change b < b / 2; linarith
    have hb'_lt : b' < 0 := by change b / 2 < 0; linarith
    have hsub_ab' : torusCell (n + 1) ×ˢ Set.Icc a b ⊆ torusCell (n + 1) ×ˢ Set.Icc a' b' :=
      Set.prod_mono Subset.rfl fun t ht => ⟨le_trans ha'_lt.le ht.1, le_trans ht.2 hb'_gt.le⟩
    have hsub_ab'_oo : torusCell (n + 1) ×ˢ Set.Icc a' b' ⊆ torusCell (n + 1) ×ˢ Set.Ioo (-1 : ℝ) 0 :=
      Set.prod_mono Subset.rfl fun t ht => ⟨lt_of_lt_of_le ha'_gt ht.1, lt_of_le_of_lt ht.2 hb'_lt⟩
    have hms_ab' : NullMeasurableSet (torusCell (n + 1) ×ˢ Set.Icc a' b') volume :=
      (MeasurableSet.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
        measurableSet_Icc).nullMeasurableSet
    have hL_ab' : ∫ p in torusCell (n + 1) ×ˢ Set.Icc a' b',
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
      ∫ p in torusCell (n + 1) ×ˢ Set.Icc a b,
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hms_ab' hsub_ab' ?_
      have hopen_c : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
      refine Filter.Eventually.of_forall fun ⟨x, t⟩ ⟨⟨hx, _⟩, hnot⟩ => ?_
      have ht_not : t ∉ Set.Icc a b := fun ht => hnot ⟨hx, ht⟩
      have hzero : (fun s => φ (x, s)) =ᶠ[nhds t] (fun _ => (0 : Fin m → ℝ)) :=
        Filter.eventually_of_mem (hopen_c.mem_nhds ht_not) fun s hs => hsupp x s hs
      rw [hzero.deriv_eq, deriv_const]; simp [vecInner]
    have hR_ab' : ∫ p in torusCell (n + 1) ×ˢ Set.Icc a' b',
        frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) =
      ∫ p in torusCell (n + 1) ×ˢ Set.Icc a b,
        frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hms_ab' hsub_ab' ?_
      refine Filter.Eventually.of_forall fun ⟨x, t⟩ ⟨⟨hx, _⟩, hnot⟩ => ?_
      have ht_not : t ∉ Set.Icc a b := fun ht => hnot ⟨hx, ht⟩
      have hfun : (fun y => φ (y, t)) = fun _ => (0 : Fin m → ℝ) := funext fun y => hsupp y t ht_not
      have hsg : spatialGradAt (fun y => φ (y, t)) x = 0 := by
        funext c j
        change fderiv ℝ (fun y => φ (y, t) c) x (Pi.single j 1) = 0
        have hfc : (fun y => φ (y, t) c) = fun _ => (0 : ℝ) :=
          funext fun y => congrFun (congrFun hfun y) c
        rw [hfc]; simp
      rw [hsg]; simp [frobInner]
    rw [hL_red, hR_red, ← hL_ab', ← hR_ab']
    -- Now on torusCell (n+1) ×ˢ Icc a' b', everything is C^∞!
    let K' : Set ((Fin (n + 1) → ℝ) × ℝ) :=
      (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (-Real.pi) Real.pi) ×ˢ Set.Icc a' b'
    have hK'_comp : IsCompact K' := hcomp_cell.prod isCompact_Icc
    have hK'_sub_oo : K' ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 :=
      fun p hp => ⟨Set.mem_univ _, lt_of_lt_of_le ha'_gt hp.2.1, lt_of_le_of_lt hp.2.2 hb'_lt⟩
    have hsub_K' : torusCell (n + 1) ×ˢ Set.Icc a' b' ⊆ K' := Set.prod_mono hsub_cell Subset.rfl
    have hopen : IsOpen (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 : Set ((Fin (n + 1) → ℝ) × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    -- Continuity of the 3 integrands on K'
    have hφ_t_cont : Continuous (fun p : (Fin (n + 1) → ℝ) × ℝ => deriv (fun s => φ (p.1, s)) p.2) := by
      have heq : (fun p : (Fin (n + 1) → ℝ) × ℝ => deriv (fun s => φ (p.1, s)) p.2) =
          fun p => fderiv ℝ φ p (0, 1) := by
        funext ⟨x, t⟩
        have hc := HasFDerivAt.comp (g := φ) t
          (hφ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
          ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))
        have hder : deriv (fun s => φ (x, s)) t = ((fderiv ℝ φ (x, t)).comp
            ((0 : ℝ →L[ℝ] (Fin (n + 1) → ℝ)).prod (ContinuousLinearMap.id ℝ ℝ))) 1 :=
          hc.hasDerivAt.deriv
        simpa [ContinuousLinearMap.comp_apply] using hder
      rw [heq]
      exact ((hφ_sm.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous
    have hu_t_cont : ContinuousOn (fun p : (Fin (n + 1) → ℝ) × ℝ => deriv (fun s => u p.1 s) p.2) K' := by
      have hfd : ContinuousOn (fun p : (Fin (n + 1) → ℝ) × ℝ =>
          fderiv ℝ (fun q : (Fin (n + 1) → ℝ) × ℝ => u q.1 q.2) p (0, 1)) K' := by
        intro p hp
        have hcd := (hsmooth.contDiffAt (hopen.mem_nhds (hK'_sub_oo hp))).fderiv_right (m := ∞) le_rfl
        exact (hcd.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
      refine hfd.congr fun p hp => ?_
      have hpt := (hsmooth.contDiffAt (hopen.mem_nhds (hK'_sub_oo hp))).differentiableAt (by simp)
      have hc := HasFDerivAt.comp (g := fun q : (Fin (n + 1) → ℝ) × ℝ => u q.1 q.2) p.2
        hpt.hasFDerivAt ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
      have hder : deriv (fun s => u p.1 s) p.2 =
          ((fderiv ℝ (fun q : (Fin (n + 1) → ℝ) × ℝ => u q.1 q.2) p).comp
            ((0 : ℝ →L[ℝ] (Fin (n + 1) → ℝ)).prod (ContinuousLinearMap.id ℝ ℝ))) 1 :=
        hc.hasDerivAt.deriv
      simpa [ContinuousLinearMap.comp_apply] using hder
    have hφ_x_cont : Continuous (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        spatialGradAt (fun x => φ (x, p.2)) p.1) := by
      refine continuous_pi fun c => continuous_pi fun j => ?_
      have hφc : ContDiff ℝ ∞ (fun q : (Fin (n + 1) → ℝ) × ℝ => φ q c) := contDiff_pi.1 hφ_sm c
      have heq : (fun p : (Fin (n + 1) → ℝ) × ℝ => partialX (fun x => φ (x, p.2) c) j p.1) =
          fun p => fderiv ℝ (fun q : (Fin (n + 1) → ℝ) × ℝ => φ q c) p (Pi.single j 1, 0) := by
        funext ⟨x, t⟩
        have hc := HasFDerivAt.comp (g := fun q : (Fin (n + 1) → ℝ) × ℝ => φ q c) x
          (hφc.contDiffAt.differentiableAt (by simp)).hasFDerivAt
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
        exact congrArg (fun T : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => T (Pi.single j 1)) hc.fderiv
      change Continuous (fun p : (Fin (n + 1) → ℝ) × ℝ => partialX (fun x => φ (x, p.2) c) j p.1)
      rw [heq]
      exact ((hφc.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous
    have hflux_cont : Continuous (fluxOf F) :=
      continuous_pi fun c => continuous_pi fun j =>
        ((hF.2.2.1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous
    have hvi : Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) => vecInner p.1 p.2) := by
      unfold vecInner; fun_prop
    have hfi : Continuous (fun p : Mat m (n + 1) × Mat m (n + 1) => frobInner p.1 p.2) := by
      unfold frobInner; fun_prop
    have hiL : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2))
        ((volume.restrict (torusCell (n + 1))).prod (volume.restrict (Set.Icc a' b'))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hvi.continuousOn.comp
        ((hsmooth.continuousOn.mono hK'_sub_oo).prodMk hφ_t_cont.continuousOn)
        (fun _ _ => Set.mem_univ _)).integrableOn_compact hK'_comp).mono_set hsub_K'
    have hiM : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        -(vecInner (deriv (fun s => u p.1 s) p.2) (φ (p.1, p.2))))
        ((volume.restrict (torusCell (n + 1))).prod (volume.restrict (Set.Icc a' b'))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (((hvi.continuousOn.comp (hu_t_cont.prodMk hφ_sm.continuous.continuousOn)
        (fun _ _ => Set.mem_univ _)).neg).integrableOn_compact hK'_comp).mono_set hsub_K'
    have hiR : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1))
        ((volume.restrict (torusCell (n + 1))).prod (volume.restrict (Set.Icc a' b'))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hfi.continuousOn.comp
        ((hflux_cont.continuousOn.comp (hDu_cont.mono hK'_sub_oo) (fun _ _ => Set.mem_univ _)).prodMk
          hφ_x_cont.continuousOn)
        (fun _ _ => Set.mem_univ _)).integrableOn_compact hK'_comp).mono_set hsub_K'
    -- Step 1: Time IBP (Fubini with inner time integral on [a', b'])
    have hstep1 : ∫ p in torusCell (n + 1) ×ˢ Set.Icc a' b',
        vecInner (u p.1 p.2) (deriv (fun s => φ (p.1, s)) p.2) =
      ∫ p in torusCell (n + 1) ×ˢ Set.Icc a' b',
        -(vecInner (deriv (fun s => u p.1 s) p.2) (φ (p.1, p.2))) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.integral_prod _ hiL, MeasureTheory.integral_prod _ hiM]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have hIcc_Ioc : (Set.Icc a' b' : Set ℝ) =ᵐ[volume] Set.Ioc a' b' := Ioc_ae_eq_Icc.symm
      rw [setIntegral_congr_set hIcc_Ioc, setIntegral_congr_set hIcc_Ioc,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le (by linarith)]
      have hderiv_prod : ∀ t ∈ Set.uIcc a' b',
          HasDerivAt (fun s => vecInner (u x s) (φ (x, s)))
            (vecInner (deriv (fun s => u x s) t) (φ (x, t)) +
              vecInner (u x t) (deriv (fun s => φ (x, s)) t)) t := by
        intro t ht
        have ht_oo : t ∈ Set.Ioo (-1 : ℝ) 0 := by
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact ⟨lt_of_lt_of_le ha'_gt ht.1, lt_of_le_of_lt ht.2 hb'_lt⟩
        have hu_d : HasDerivAt (fun s => u x s) (deriv (fun s => u x s) t) t := by
          have hpt := (hsmooth.contDiffAt
            (hopen.mem_nhds (show (x, t) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 from ⟨Set.mem_univ x, ht_oo⟩))).differentiableAt (by simp)
          exact (hpt.comp t ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
        have hφ_d : HasDerivAt (fun s => φ (x, s)) (deriv (fun s => φ (x, s)) t) t :=
          ((hφ_sm.contDiffAt.differentiableAt (by simp)).comp t
            ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
        have hcomp : ∀ c : Fin m, HasDerivAt (fun s => u x s c * φ (x, s) c)
            (deriv (fun s => u x s) t c * φ (x, t) c + u x t c * deriv (fun s => φ (x, s)) t c) t := by
          intro c
          let ev : (Fin m → ℝ) →L[ℝ] ℝ :=
            LinearMap.toContinuousLinearMap
              { toFun := fun v => v c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          have h1 : HasDerivAt (fun s => u x s c) (deriv (fun s => u x s) t c) t :=
            ev.hasFDerivAt.comp_hasDerivAt t hu_d
          have h2 : HasDerivAt (fun s => φ (x, s) c) (deriv (fun s => φ (x, s)) t c) t :=
            ev.hasFDerivAt.comp_hasDerivAt t hφ_d
          exact h1.mul h2
        have hsum := HasDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) => hcomp c
        simpa [vecInner, Finset.sum_add_distrib] using hsum
      have hcont_t1 : ContinuousOn (fun t => vecInner (deriv (fun s => u x s) t) (φ (x, t)))
          (Set.Icc a' b') := by
        have hux : ContinuousOn (fun t => deriv (fun s => u x s) t) (Set.Icc a' b') := by
          intro t ht
          have ht_oo : t ∈ Set.Ioo (-1 : ℝ) 0 := ⟨lt_of_lt_of_le ha'_gt ht.1, lt_of_le_of_lt ht.2 hb'_lt⟩
          have hcd := (hsmooth.contDiffAt
            (hopen.mem_nhds (show (x, t) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 from ⟨Set.mem_univ x, ht_oo⟩))).fderiv_right (m := ∞) le_rfl
          have hct : ContinuousAt (fun r => fderiv ℝ (fun q : (Fin (n + 1) → ℝ) × ℝ => u q.1 q.2) (x, r) (0, 1)) t :=
            (hcd.clm_apply contDiffAt_const).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
          have hev : (fun r => deriv (fun s => u x s) r) =ᶠ[nhds t]
              fun r => fderiv ℝ (fun q : (Fin (n + 1) → ℝ) × ℝ => u q.1 q.2) (x, r) (0, 1) := by
            filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with r hr
            have hpt := (hsmooth.contDiffAt
              (hopen.mem_nhds (show (x, r) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 from ⟨Set.mem_univ x, hr⟩))).differentiableAt (by simp)
            have hc := HasFDerivAt.comp (g := fun q : (Fin (n + 1) → ℝ) × ℝ => u q.1 q.2) r
              hpt.hasFDerivAt ((hasFDerivAt_const x r).prodMk (hasFDerivAt_id r))
            have hder : deriv (fun s => u x s) r =
                ((fderiv ℝ (fun q : (Fin (n + 1) → ℝ) × ℝ => u q.1 q.2) (x, r)).comp
                  ((0 : ℝ →L[ℝ] (Fin (n + 1) → ℝ)).prod (ContinuousLinearMap.id ℝ ℝ))) 1 :=
              hc.hasDerivAt.deriv
            simpa [ContinuousLinearMap.comp_apply] using hder
          exact (hct.congr hev.symm).continuousWithinAt
        exact hvi.continuousOn.comp
          (hux.prodMk (hφ_sm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
          (fun _ _ => Set.mem_univ _)
      have hcont_t2 : ContinuousOn (fun t => vecInner (u x t) (deriv (fun s => φ (x, s)) t))
          (Set.Icc a' b') :=
        hvi.continuousOn.comp
          ((hcont.comp (s := Set.Icc a' b') (continuous_const.prodMk continuous_id).continuousOn
              (fun t ht => ⟨Set.mem_univ _, (lt_of_lt_of_le ha'_gt ht.1).le,
                (lt_of_le_of_lt ht.2 hb'_lt).le⟩)).prodMk
            (hφ_t_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
          (fun _ _ => Set.mem_univ _)
      have hi_t1 : IntervalIntegrable (fun t => vecInner (deriv (fun s => u x s) t) (φ (x, t)))
          volume a' b' :=
        (hcont_t1.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
      have hi_t2 : IntervalIntegrable (fun t => vecInner (u x t) (deriv (fun s => φ (x, s)) t))
          volume a' b' :=
        (hcont_t2.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod (hi_t1.add hi_t2)
      have hφ_a' : φ (x, a') = 0 := hsupp x a' (fun h => not_lt_of_ge h.1 ha'_lt)
      have hφ_b' : φ (x, b') = 0 := hsupp x b' (fun h => not_lt_of_ge h.2 hb'_gt)
      have hend0 : vecInner (u x b') (φ (x, b')) - vecInner (u x a') (φ (x, a')) = 0 := by
        simp [hφ_a', hφ_b', vecInner]
      rw [hend0] at hftc
      rw [intervalIntegral.integral_add hi_t1 hi_t2] at hftc
      rw [intervalIntegral.integral_neg]
      linarith
    -- Step 2: PDE + Spatial IBP (Fubini with inner space integral on torusCell (n+1))
    have hstep2 : ∫ p in torusCell (n + 1) ×ˢ Set.Icc a' b',
        -(vecInner (deriv (fun s => u p.1 s) p.2) (φ (p.1, p.2))) =
      ∫ p in torusCell (n + 1) ×ˢ Set.Icc a' b',
        frobInner (fluxOf F (Du p.1 p.2)) (spatialGradAt (fun x => φ (x, p.2)) p.1) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.integral_prod_symm _ hiM, MeasureTheory.integral_prod_symm _ hiR]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht_oo : t ∈ Set.Ioo (-1 : ℝ) 0 := ⟨lt_of_lt_of_le ha'_gt ht.1, lt_of_le_of_lt ht.2 hb'_lt⟩
      have hflux_sm : ∀ c j, ContDiff ℝ ∞ (fun x => fluxOf F (spatialGradAt (fun y => u y t) x) c j) := by
        intro c j
        have hsg_sm : ContDiff ℝ ∞ (fun x => spatialGradAt (fun y => u y t) x) :=
          contDiff_pi.2 fun c' => contDiff_pi.2 fun j' =>
            partialX_smooth_3d (contDiff_pi.1 (hslice_sm t ht_oo) c') j'
        have hfl : ContDiff ℝ ∞ (fun P : Mat m (n + 1) => fluxOf F P c j) :=
          (hF.2.2.1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
        exact hfl.comp hsg_sm
      have hflux_per : ∀ c j, IsPeriodic2Pi (n + 1)
          (fun x => fluxOf F (spatialGradAt (fun y => u y t) x) c j) := by
        intro c j x k
        have h1 := hDu_per t ⟨ht_oo.1.le, ht_oo.2.le⟩ x k
        simp only [Du, ite_eq_left ht_oo] at h1
        dsimp only
        rw [h1]
      have hφt_sm : ∀ c, ContDiff ℝ ∞ (fun x => φ (x, t) c) := fun c =>
        (contDiff_pi.1 hφ_sm c).comp (contDiff_id.prodMk contDiff_const)
      have hφt_per : ∀ c, IsPeriodic2Pi (n + 1) (fun x => φ (x, t) c) := fun c x k =>
        congrFun (hφ_per t x k) c
      have hpt : (fun x => -(vecInner (deriv (fun s => u x s) t) (φ (x, t)))) =
          fun x => -(∑ c : Fin m, ∑ j : Fin (n + 1),
            partialX (fun y => fluxOf F (spatialGradAt (fun z => u z t) y) c j) j x * φ (x, t) c) := by
        funext x
        rw [hpde x t ht_oo]
        simp only [vecInner, spatialDivAt, Finset.sum_mul]
      rw [hpt, integral_neg]
      have hterm_int : ∀ c j, IntegrableOn
          (fun x => partialX (fun y => fluxOf F (spatialGradAt (fun z => u z t) y) c j) j x * φ (x, t) c)
          (torusCell (n + 1)) volume := fun c j =>
        (((partialX_smooth_3d (hflux_sm c j) j).continuous.mul (hφt_sm c).continuous).continuousOn.integrableOn_compact
          hcomp_cell).mono_set hsub_cell
      have hterm_int2 : ∀ c j, IntegrableOn
          (fun x => fluxOf F (spatialGradAt (fun z => u z t) x) c j * partialX (fun y => φ (y, t) c) j x)
          (torusCell (n + 1)) volume := fun c j =>
        (((hflux_sm c j).continuous.mul (partialX_smooth_3d (hφt_sm c) j).continuous).continuousOn.integrableOn_compact
          hcomp_cell).mono_set hsub_cell
      have hsum_intable : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin (n + 1) → ℝ) → ℝ),
          (∀ i ∈ s, IntegrableOn (f i) (torusCell (n + 1)) volume) →
          IntegrableOn (fun x => ∑ i ∈ s, f i x) (torusCell (n + 1)) volume := by
        intro ι s f hf
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hfeq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
            funext fun x => Finset.sum_insert ha
          rw [hfeq]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsum_int : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin (n + 1) → ℝ) → ℝ),
          (∀ i ∈ s, IntegrableOn (f i) (torusCell (n + 1)) volume) →
          ∫ x in torusCell (n + 1), ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in torusCell (n + 1), f i x := by
        intro ι s f hf
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          rw [integral_add (hf a (Finset.mem_insert_self a s))
            (hsum_intable s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
            ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      rw [hsum_int _ _ (fun c _ => hsum_intable _ _ fun j _ => hterm_int c j)]
      have hR_eq : (fun x => frobInner (fluxOf F (Du x t)) (spatialGradAt (fun y => φ (y, t)) x)) =
          fun x => ∑ c : Fin m, ∑ j : Fin (n + 1),
            fluxOf F (spatialGradAt (fun z => u z t) x) c j * partialX (fun y => φ (y, t) c) j x := by
        funext x; simp [Du, ht_oo.1, ht_oo.2, frobInner, spatialGradAt]
      rw [hR_eq, hsum_int _ _ (fun c _ => hsum_intable _ _ fun j _ => hterm_int2 c j),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hsum_int _ _ (fun j _ => hterm_int c j),
        hsum_int _ _ (fun j _ => hterm_int2 c j), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hibp := cell_ibp_any (hflux_sm c j) (hφt_sm c) (hflux_per c j) (hφt_per c) j
      linarith
    exact hstep1.trans hstep2

/-! ### Passive-dimension extension for `n > 3` (classical PDE preserved!) -/

private noncomputable def vecProj3 {n : ℕ} (hn : 3 ≤ n) : (Fin n → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def matProj3 {m n : ℕ} (hn : 3 ≤ n) : Mat m n →L[ℝ] Mat m 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P a i => P a ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def projMatEntry {m n : ℕ} (a : Fin m) (j : Fin n) : Mat m n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => P a j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def passiveDensity3 {m n : ℕ} (hn : 3 ≤ n) (F₃ : Mat m 3 → ℝ) :
    Mat m n → ℝ :=
  fun P => F₃ (matProj3 hn P) + (1 / 2 : ℝ) * ∑ a : Fin m, ∑ j : Fin n,
    if 3 ≤ j.1 then (P a j) ^ 2 else 0

private lemma sum_fin3_eq_filter {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin 3, f ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩) =
      ∑ j : Fin n, if j.1 < 3 then f j else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i (_ : i ∈ Finset.univ) => (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin n))
    (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩)
    (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj => ⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ => rfl)

private lemma passiveDensity3_uc {m n : ℕ} (hn : 3 ≤ n) {lam Lam : ℝ} {F₃ : Mat m 3 → ℝ}
    (hF : IsUniformlyConvexDensity m 3 F₃ lam Lam) :
    IsUniformlyConvexDensity m n (passiveDensity3 hn F₃) (min lam 1) (max Lam 1) := by
  obtain ⟨hlam, hle, hF_sm, hF_hess⟩ := hF
  have hq_sm : ContDiff ℝ ∞ (fun P : Mat m n => (1 / 2 : ℝ) * ∑ a : Fin m, ∑ j : Fin n,
      if 3 ≤ j.1 then (P a j) ^ 2 else 0) :=
    contDiff_const.mul (ContDiff.sum fun a _ => ContDiff.sum fun j _ => by
      by_cases hj : 3 ≤ j.1
      · simp only [ite_eq_left hj]; exact (projMatEntry a j).contDiff.pow 2
      · simp only [ite_eq_right hj]; exact contDiff_const)
  refine ⟨lt_min hlam zero_lt_one, le_trans (min_le_left _ _) (hle.trans (le_max_left _ _)),
    (hF_sm.comp (matProj3 hn).contDiff).add hq_sm, fun P V => ?_⟩
  have h1 : iteratedFDeriv ℝ 2 (fun Q : Mat m n => F₃ (matProj3 hn Q)) P ![V, V] =
      iteratedFDeriv ℝ 2 F₃ (matProj3 hn P) ![matProj3 hn V, matProj3 hn V] := by
    have hc := ContinuousLinearMap.iteratedFDeriv_comp_right (matProj3 hn) hF_sm P (i := 2) (by simp)
    change iteratedFDeriv ℝ 2 (F₃ ∘ matProj3 hn) P ![V, V] = _
    rw [hc]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i; fin_cases i <;> rfl
  have h2 : iteratedFDeriv ℝ 2 (fun Q : Mat m n => (1 / 2 : ℝ) * ∑ a : Fin m, ∑ j : Fin n,
      if 3 ≤ j.1 then (Q a j) ^ 2 else 0) P ![V, V] =
      ∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then V a j * V a j else 0 := by
    let g : Mat m n → ℝ := fun Q => (1 / 2 : ℝ) * ∑ a : Fin m, ∑ j : Fin n,
      if 3 ≤ j.1 then (Q a j) ^ 2 else 0
    have hfd1 : ∀ Q : Mat m n, HasFDerivAt g
        (∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then (Q a j) • projMatEntry a j else 0) Q := by
      intro Q
      have hterm : ∀ a j, HasFDerivAt (fun X : Mat m n => if 3 ≤ j.1 then (X a j) ^ 2 else 0)
          (if 3 ≤ j.1 then (2 * Q a j) • projMatEntry a j else 0) Q := by
        intro a j
        by_cases hj : 3 ≤ j.1
        · simp only [ite_eq_left hj]
          have hm := ((projMatEntry a j).hasFDerivAt (x := Q)).mul ((projMatEntry a j).hasFDerivAt (x := Q))
          have hsq : (fun X : Mat m n => (X a j) ^ 2) = fun X => projMatEntry a j X * projMatEntry a j X :=
            funext fun X => sq (X a j)
          rw [hsq]
          convert hm using 1
          ext X; simp [projMatEntry]; ring
        · simp only [ite_eq_right hj]; exact hasFDerivAt_const (0 : ℝ) Q
      have hcm := (HasFDerivAt.fun_sum fun (a : Fin m) (_ : a ∈ Finset.univ) =>
        HasFDerivAt.fun_sum fun (j : Fin n) (_ : j ∈ Finset.univ) => hterm a j).const_mul (1 / 2 : ℝ)
      convert hcm using 1
      ext X
      simp [projMatEntry, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : 3 ≤ j.1
      · simp [hj]; ring
      · simp [hj]
    have hfg : fderiv ℝ g = fun Q =>
        ∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then (Q a j) • projMatEntry a j else 0 :=
      funext fun Q => (hfd1 Q).fderiv
    have hsum_ev : ∀ (f : Fin m → Fin n → (Mat m n →L[ℝ] ℝ)) (W : Mat m n),
        (∑ a : Fin m, ∑ j : Fin n, f a j) W = ∑ a : Fin m, ∑ j : Fin n, f a j W := by
      intro f W; simp
    have hlin : IsLinearMap ℝ (fderiv ℝ g) := by
      rw [hfg]
      exact
        { map_add := fun X Y => by
            ext W
            show (∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then ((X + Y) a j) • projMatEntry a j else 0) W =
              (∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then (X a j) • projMatEntry a j else 0) W +
              (∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then (Y a j) • projMatEntry a j else 0) W
            simp only [hsum_ev, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : 3 ≤ j.1 <;> simp [hj, projMatEntry, add_mul]
          map_smul := fun c X => by
            ext W
            show (∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then ((c • X) a j) • projMatEntry a j else 0) W =
              c * (∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then (X a j) • projMatEntry a j else 0) W
            simp only [hsum_ev, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : 3 ≤ j.1 <;> simp [hj, projMatEntry, mul_assoc] }
    let L : Mat m n →L[ℝ] (Mat m n →L[ℝ] ℝ) := (hlin.mk' (fderiv ℝ g)).toContinuousLinearMap
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
    have hfd2 : fderiv ℝ (fderiv ℝ g) P = L := L.hasFDerivAt.fderiv
    rw [hfd2]
    change fderiv ℝ g V V = _
    rw [hfg]
    have hev : (∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then (V a j) • projMatEntry a j else 0) V =
        ∑ a : Fin m, ∑ j : Fin n, (if 3 ≤ j.1 then (V a j) • projMatEntry a j else 0) V := by
      simp
    rw [hev]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 3 ≤ j.1 <;> simp [hj, projMatEntry]
  have hadd : iteratedFDeriv ℝ 2 (passiveDensity3 hn F₃) P ![V, V] =
      iteratedFDeriv ℝ 2 F₃ (matProj3 hn P) ![matProj3 hn V, matProj3 hn V] +
        ∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then V a j * V a j else 0 := by
    have hsum := iteratedFDeriv_add_apply (i := 2) (x := P) (f := fun Q => F₃ (matProj3 hn Q))
      (g := fun Q => (1 / 2 : ℝ) * ∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then (Q a j) ^ 2 else 0)
      ((hF_sm.comp (matProj3 hn).contDiff).contDiffAt.of_le (by simp))
      (hq_sm.contDiffAt.of_le (by simp))
    have hsum' := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Mat m n) ℝ =>
      M ![V, V]) hsum
    simp only [add_apply] at hsum'
    have hf_eq : passiveDensity3 hn F₃ = (fun Q => F₃ (matProj3 hn Q)) +
        (fun Q => (1 / 2 : ℝ) * ∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then (Q a j) ^ 2 else 0) :=
      funext fun _ => rfl
    rw [hf_eq, hsum', h1, h2]
  have hfrob : frobNormSq V = frobNormSq (matProj3 hn V) +
      ∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then V a j * V a j else 0 := by
    unfold frobNormSq frobInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsplit : ∑ j : Fin n, V a j * V a j =
        (∑ j : Fin n, if j.1 < 3 then V a j * V a j else 0) +
        (∑ j : Fin n, if 3 ≤ j.1 then V a j * V a j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.1 < 3
      · have hnot : ¬(3 ≤ j.1) := by omega
        simp [hj, hnot]
      · have hge : 3 ≤ j.1 := by omega
        simp [hj, hge]
    rw [hsplit]
    congr 1
    exact (sum_fin3_eq_filter hn (fun j => V a j * V a j)).symm
  have hF_b := hF_hess (matProj3 hn P) (matProj3 hn V)
  have hnn1 : 0 ≤ frobNormSq (matProj3 hn V) := by
    unfold frobNormSq frobInner
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hnn2 : 0 ≤ ∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then V a j * V a j else 0 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => by
      by_cases hj : 3 ≤ j.1 <;> simp [hj, mul_self_nonneg]
  rw [hadd, hfrob]
  constructor
  · have h1' := mul_le_mul_of_nonneg_right (min_le_left lam 1) hnn1
    have h2' := mul_le_mul_of_nonneg_right (min_le_right lam 1) hnn2
    linarith
  · have h1' := mul_le_mul_of_nonneg_right (le_max_left Lam 1) hnn1
    have h2' := mul_le_mul_of_nonneg_right (le_max_right Lam 1) hnn2
    linarith

private lemma fluxOf_passiveDensity3 {m n : ℕ} (hn : 3 ≤ n) {F₃ : Mat m 3 → ℝ}
    (hF : ContDiff ℝ ∞ F₃) (P : Mat m n) :
    fluxOf (passiveDensity3 hn F₃) P = fun a j =>
      if h : j.1 < 3 then fluxOf F₃ (matProj3 hn P) a ⟨j.1, h⟩ else P a j := by
  have hfd_F : HasFDerivAt (fun Q : Mat m n => F₃ (matProj3 hn Q))
      ((fderiv ℝ F₃ (matProj3 hn P)).comp (matProj3 hn)) P :=
    (hF.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp P (matProj3 hn).hasFDerivAt
  have hfd_q : HasFDerivAt (fun Q : Mat m n => (1 / 2 : ℝ) * ∑ a : Fin m, ∑ j : Fin n,
      if 3 ≤ j.1 then (Q a j) ^ 2 else 0)
      (∑ a : Fin m, ∑ j : Fin n, if 3 ≤ j.1 then (P a j) • projMatEntry a j else 0) P := by
    have hterm : ∀ a j, HasFDerivAt (fun X : Mat m n => if 3 ≤ j.1 then (X a j) ^ 2 else 0)
        (if 3 ≤ j.1 then (2 * P a j) • projMatEntry a j else 0) P := by
      intro a j
      by_cases hj : 3 ≤ j.1
      · simp only [ite_eq_left hj]
        have hm := ((projMatEntry a j).hasFDerivAt (x := P)).mul ((projMatEntry a j).hasFDerivAt (x := P))
        have hsq : (fun X : Mat m n => (X a j) ^ 2) = fun X => projMatEntry a j X * projMatEntry a j X :=
          funext fun X => sq (X a j)
        rw [hsq]
        convert hm using 1
        ext X; simp [projMatEntry]; ring
      · simp only [ite_eq_right hj]; exact hasFDerivAt_const (0 : ℝ) P
    have hcm := (HasFDerivAt.fun_sum fun (a : Fin m) (_ : a ∈ Finset.univ) =>
      HasFDerivAt.fun_sum fun (j : Fin n) (_ : j ∈ Finset.univ) => hterm a j).const_mul (1 / 2 : ℝ)
    convert hcm using 1
    ext X
    simp [projMatEntry, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 3 ≤ j.1
    · simp [hj]; ring
    · simp [hj]
  have hfd := (hfd_F.fun_add hfd_q).fderiv
  funext a j
  show fderiv ℝ (passiveDensity3 hn F₃) P (Pi.single a (Pi.single j (1 : ℝ))) = _
  rw [show passiveDensity3 hn F₃ = fun Q => F₃ (matProj3 hn Q) +
      (1 / 2 : ℝ) * ∑ b : Fin m, ∑ k : Fin n, if 3 ≤ k.1 then (Q b k) ^ 2 else 0 from rfl, hfd]
  have heval : ∀ E : Mat m n,
      (((fderiv ℝ F₃ (matProj3 hn P)).comp (matProj3 hn)) +
        ∑ b : Fin m, ∑ k : Fin n, if 3 ≤ k.1 then (P b k) • projMatEntry b k else 0) E =
      fderiv ℝ F₃ (matProj3 hn P) (matProj3 hn E) +
        ∑ b : Fin m, ∑ k : Fin n, if 3 ≤ k.1 then P b k * E b k else 0 := by
    intro E
    change fderiv ℝ F₃ (matProj3 hn P) (matProj3 hn E) +
      (∑ b : Fin m, ∑ k : Fin n, if 3 ≤ k.1 then (P b k) • projMatEntry b k else 0) E = _
    congr 1
    have hs : (∑ b : Fin m, ∑ k : Fin n, if 3 ≤ k.1 then (P b k) • projMatEntry b k else 0) E =
        ∑ b : Fin m, ∑ k : Fin n, (if 3 ≤ k.1 then (P b k) • projMatEntry b k else 0) E := by simp
    rw [hs]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 3 ≤ k.1 <;> simp [hk, projMatEntry]
  rw [heval]
  by_cases hj : j.1 < 3
  · rw [dite_eq_left hj]
    have hp : matProj3 hn (Pi.single a (Pi.single j (1 : ℝ))) =
        Pi.single a (Pi.single (⟨j.1, hj⟩ : Fin 3) (1 : ℝ)) := by
      funext b k
      by_cases hba : b = a
      · subst hba
        by_cases hkj : k.1 = j.1
        · have hk : k = ⟨j.1, hj⟩ := Fin.ext hkj
          subst hk
          have hj' : (⟨j.1, Nat.lt_of_lt_of_le hj hn⟩ : Fin n) = j := Fin.ext rfl
          simp [matProj3, hj']
        · have hk : k ≠ ⟨j.1, hj⟩ := fun h => hkj (congrArg Fin.val h)
          have hj' : (⟨k.1, Nat.lt_of_lt_of_le k.2 hn⟩ : Fin n) ≠ j := fun h => hkj (congrArg Fin.val h)
          simp [matProj3, hk, hj']
      · simp [matProj3, hba]
    have hzero : ∑ b : Fin m, ∑ k : Fin n,
        (if 3 ≤ k.1 then P b k * ((Pi.single a (Pi.single j (1 : ℝ)) : Mat m n) b k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 3 ≤ k.1
      · have hkj : k ≠ j := fun h => by subst h; omega
        by_cases hba : b = a
        · subst hba; simp [hk, hkj]
        · simp [hk, hba]
      · simp [hk]
    rw [hp, hzero, add_zero]; rfl
  · rw [dite_eq_right hj]
    have hge : 3 ≤ j.1 := by omega
    have hp : matProj3 hn (Pi.single a (Pi.single j (1 : ℝ))) = 0 := by
      funext b k
      by_cases hba : b = a
      · subst hba
        have hk3 : k.1 < 3 := k.2
        have hkj : (⟨k.1, Nat.lt_of_lt_of_le k.2 hn⟩ : Fin n) ≠ j := fun h => by
          have hv : k.1 = j.1 := congrArg Fin.val h; omega
        simp [matProj3, hkj]
      · simp [matProj3, hba]
    have hval : ∑ b : Fin m, ∑ k : Fin n,
        (if 3 ≤ k.1 then P b k * ((Pi.single a (Pi.single j (1 : ℝ)) : Mat m n) b k) else 0) =
        P a j := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single j]
        · simp [hge]
        · intro k _ hkj; by_cases hk : 3 ≤ k.1 <;> simp [hk, hkj]
        · intro hj0; exact absurd (Finset.mem_univ j) hj0
      · intro b _ hba
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : 3 ≤ k.1 <;> simp [hk, hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hp, map_zero, zero_add, hval]

/-- **Theorem 1.1 (`\label{main3}`) in the unified `GradientFlowBlowup5D` framework**:
For `n = 3` and every `n > 3` (`m = 22`), there exist a smooth uniformly convex density `F`,
smooth periodic data at `t = -1`, and a unique energy solution `u` on `[-1, 0]` that is smooth
up to both ends off `({0} × 𝕋^{n-3}) × {0}`, globally continuous, uniformly spatially Lipschitz
with a dimension-independent constant `L`, and fails to be spatially differentiable at `t = 0` at
every point of `{0} × 𝕋^{n-3}`. -/
theorem theorem_1_1_main3_proved :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (hn : 3 ≤ n),
        ∃ (lam Lam : ℝ) (F : Mat 22 n → ℝ)
          (u₀ : (Fin n → ℝ) → (Fin 22 → ℝ))
          (u : (Fin n → ℝ) → ℝ → (Fin 22 → ℝ)),
          IsUniformlyConvexDensity 22 n F lam Lam ∧
          ContDiff ℝ ∞ u₀ ∧
          IsPeriodic2Pi n u₀ ∧
          IsEnergySolution 22 n F u₀ u ∧
          (∀ u', IsEnergySolution 22 n F u₀ u' →
            ∀ t ∈ Set.Icc (-1 : ℝ) 0,
              ∫ x in torusCell n, vecNormSq (u' x t - u x t) = 0) ∧
          ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2)
            {p : (Fin n → ℝ) × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(IsOnSingSet3 hn p.1 ∧ p.2 = 0)} ∧
          ContinuousOn (fun p : (Fin n → ℝ) × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0) ∧
          (∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ x y : Fin n → ℝ,
            vecNorm (u x t - u y t) ≤ L * vecNorm (x - y)) ∧
          (∀ x : Fin n → ℝ, IsOnSingSet3 hn x →
            ¬ DifferentiableAt ℝ (fun y => u y 0) x) := by
  obtain ⟨lam₃, Lam₃, L, F₃, u₃, hF₃_T, hL, hu₀₃, hper₃, hsm₃, hcont₃, hlip₃, hpde₃, hnd₃⟩ :=
    TorusGradFlow.Proofs.exists_dim3_classical_example
  have hF₃ : IsUniformlyConvexDensity 22 3 F₃ lam₃ Lam₃ := uniformConvex_of_torus hF₃_T
  refine ⟨L, hL, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  let F : Mat 22 (k + 1) → ℝ := passiveDensity3 hn F₃
  let u : (Fin (k + 1) → ℝ) → ℝ → (Fin 22 → ℝ) := fun x t => u₃ (vecProj3 hn x) t
  let u₀ : (Fin (k + 1) → ℝ) → (Fin 22 → ℝ) := fun x => u x (-1)
  have hF_uc : IsUniformlyConvexDensity 22 (k + 1) F (min lam₃ 1) (max Lam₃ 1) :=
    passiveDensity3_uc hn hF₃
  have hu₀_sm : ContDiff ℝ ∞ u₀ := hu₀₃.comp (vecProj3 hn).contDiff
  have hper : ∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic2Pi (k + 1) (fun x => u x t) := by
    intro t ht x m
    have h1 : vecProj3 hn (fun i => x i + 2 * Real.pi * (m i : ℝ)) =
        fun i : Fin 3 => vecProj3 hn x i + 2 * Real.pi * (m ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : ℝ) :=
      rfl
    change u₃ (vecProj3 hn (fun i => x i + 2 * Real.pi * (m i : ℝ))) t = u₃ (vecProj3 hn x) t
    rw [h1]
    exact hper₃ t ht (vecProj3 hn x) (fun i => m ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩)
  have hsm : ContDiffOn ℝ ∞ (fun p : (Fin (k + 1) → ℝ) × ℝ => u p.1 p.2)
      {p : (Fin (k + 1) → ℝ) × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(IsOnSingSet3 hn p.1 ∧ p.2 = 0)} := by
    let P : (Fin (k + 1) → ℝ) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ :=
      (vecProj3 hn).prodMap (ContinuousLinearMap.id ℝ ℝ)
    refine hsm₃.comp P.contDiff.contDiffOn fun p hp => ?_
    refine ⟨hp.1, fun h => hp.2 ⟨?_, h.1⟩⟩
    intro i
    exact h.2 i
  have hcont : ContinuousOn (fun p : (Fin (k + 1) → ℝ) × ℝ => u p.1 p.2)
      (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0) :=
    hcont₃.comp ((vecProj3 hn).continuous.prodMap continuous_id).continuousOn
      fun p hp => ⟨Set.mem_univ _, hp.2⟩
  have hlip : ∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ x y : Fin (k + 1) → ℝ,
      vecNorm (u x t - u y t) ≤ L * vecNorm (x - y) := by
    intro t ht x y
    have hproj_le : vecNorm (vecProj3 hn x - vecProj3 hn y) ≤ vecNorm (x - y) := by
      unfold vecNorm vecNormSq vecInner
      apply Real.sqrt_le_sqrt
      dsimp only [Pi.sub_apply]
      have hps : ∀ i : Fin 3, vecProj3 hn x i - vecProj3 hn y i =
          x ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ - y ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ := fun _ => rfl
      simp_rw [hps]
      rw [sum_fin3_eq_filter hn (fun j => (x j - y j) * (x j - y j))]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j.1 < 3
      · simp [hj]
      · simp [hj, mul_self_nonneg]
    exact (hlip₃ t ht (vecProj3 hn x) (vecProj3 hn y)).trans (mul_le_mul_of_nonneg_left hproj_le hL)
  have hpde : ∀ x : Fin (k + 1) → ℝ, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
      deriv (fun s => u x s) t =
        spatialDivAt (fun y => fluxOf F (spatialGradAt (fun z => u z t) y)) x := by
    intro x t ht
    have hopen : IsOpen (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 : Set ((Fin 3 → ℝ) × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    have hslice3 : ContDiff ℝ ∞ (fun z : Fin 3 → ℝ => u₃ z t) := by
      rw [contDiff_iff_contDiffAt]
      intro z
      have hsub : Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆
          {p : (Fin 3 → ℝ) × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 0 ∧ ¬(p.2 = 0 ∧ TorusGradFlow.IsZeroMod2Pi3 (le_refl 3) p.1)} :=
        fun p hp => ⟨⟨hp.2.1.le, hp.2.2.le⟩, fun h => hp.2.2.ne h.1⟩
      exact ((hsm₃.mono hsub).contDiffAt (hopen.mem_nhds ⟨Set.mem_univ z, ht⟩)).comp z
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hgrad_u : ∀ y : Fin (k + 1) → ℝ,
        spatialGradAt (fun z => u z t) y = fun c j =>
          if h : j.1 < 3 then spatialGradAt (fun z => u₃ z t) (vecProj3 hn y) c ⟨j.1, h⟩ else 0 := by
      intro y
      funext c j
      have huc : ContDiff ℝ ∞ (fun z : Fin 3 → ℝ => u₃ z t c) := contDiff_pi.1 hslice3 c
      have hc := HasFDerivAt.comp (g := fun z : Fin 3 → ℝ => u₃ z t c) y
        (huc.contDiffAt.differentiableAt (by simp)).hasFDerivAt (vecProj3 hn).hasFDerivAt
      show fderiv ℝ ((fun z => u₃ z t c) ∘ vecProj3 hn) y (Pi.single j 1) = _
      rw [hc.fderiv, ContinuousLinearMap.comp_apply]
      by_cases hj : j.1 < 3
      · rw [dite_eq_left hj]
        have h1 : vecProj3 hn (Pi.single j (1 : ℝ)) = Pi.single (⟨j.1, hj⟩ : Fin 3) (1 : ℝ) := by
          funext i
          by_cases hij : i.1 = j.1
          · have hi : i = ⟨j.1, hj⟩ := Fin.ext hij
            subst hi
            have hj' : (⟨j.1, Nat.lt_of_lt_of_le hj hn⟩ : Fin (k + 1)) = j := Fin.ext rfl
            simp [vecProj3, hj']
          · have hi : i ≠ ⟨j.1, hj⟩ := fun h => hij (congrArg Fin.val h)
            have hj' : (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin (k + 1)) ≠ j := fun h => hij (congrArg Fin.val h)
            simp [vecProj3, hi, hj']
        rw [h1]; rfl
      · rw [dite_eq_right hj]
        have h1 : vecProj3 hn (Pi.single j (1 : ℝ)) = 0 := by
          funext i
          have hi3 : i.1 < 3 := i.2
          have hj' : (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin (k + 1)) ≠ j := fun h => by
            have hv : i.1 = j.1 := congrArg Fin.val h; omega
          simp [vecProj3, hj']
        rw [h1, map_zero]
    have hflux_u : ∀ y : Fin (k + 1) → ℝ,
        fluxOf F (spatialGradAt (fun z => u z t) y) = fun c j =>
          if h : j.1 < 3 then fluxOf F₃ (spatialGradAt (fun z => u₃ z t) (vecProj3 hn y)) c ⟨j.1, h⟩
          else 0 := by
      intro y
      rw [fluxOf_passiveDensity3 hn hF₃.2.2.1, hgrad_u y]
      have hmp : matProj3 hn (fun c j =>
          if h : j.1 < 3 then spatialGradAt (fun z => u₃ z t) (vecProj3 hn y) c ⟨j.1, h⟩ else 0) =
          spatialGradAt (fun z => u₃ z t) (vecProj3 hn y) := by
        funext c i
        simp [matProj3, i.2]
      rw [hmp]
      funext c j
      by_cases hj : j.1 < 3
      · simp [hj]
      · simp [hj]
    have hdiv_eq : spatialDivAt (fun y => fluxOf F (spatialGradAt (fun z => u z t) y)) x =
        spatialDivAt (fun y => fluxOf F₃ (spatialGradAt (fun z => u₃ z t) y)) (vecProj3 hn x) := by
      funext c
      simp only [spatialDivAt]
      have hfl3_sm : ∀ i : Fin 3, ContDiff ℝ ∞
          (fun z : Fin 3 → ℝ => fluxOf F₃ (spatialGradAt (fun w => u₃ w t) z) c i) := by
        intro i
        have hsg_sm : ContDiff ℝ ∞ (fun z : Fin 3 → ℝ => spatialGradAt (fun w => u₃ w t) z) :=
          contDiff_pi.2 fun c' => contDiff_pi.2 fun i' =>
            partialX_smooth_3d (contDiff_pi.1 hslice3 c') i'
        exact ((hF₃.2.2.1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).comp hsg_sm
      have hterm : ∀ j : Fin (k + 1),
          partialX (fun y => fluxOf F (spatialGradAt (fun z => u z t) y) c j) j x =
          if h : j.1 < 3 then
            partialX (fun z => fluxOf F₃ (spatialGradAt (fun w => u₃ w t) z) c ⟨j.1, h⟩)
              ⟨j.1, h⟩ (vecProj3 hn x)
          else 0 := by
        intro j
        have heq_f : (fun y => fluxOf F (spatialGradAt (fun z => u z t) y) c j) =
            if h : j.1 < 3 then
              (fun z => fluxOf F₃ (spatialGradAt (fun w => u₃ w t) z) c ⟨j.1, h⟩) ∘ vecProj3 hn
            else fun _ => 0 := by
          funext y; rw [hflux_u y]; by_cases hj : j.1 < 3 <;> simp [hj]
        rw [heq_f]
        by_cases hj : j.1 < 3
        · rw [dite_eq_left hj, dite_eq_left hj]
          have hc := HasFDerivAt.comp (g := fun z => fluxOf F₃ (spatialGradAt (fun w => u₃ w t) z) c ⟨j.1, hj⟩) x
            ((hfl3_sm ⟨j.1, hj⟩).contDiffAt.differentiableAt (by simp)).hasFDerivAt (vecProj3 hn).hasFDerivAt
          show fderiv ℝ _ x (Pi.single j 1) = _
          rw [hc.fderiv, ContinuousLinearMap.comp_apply]
          have h1 : vecProj3 hn (Pi.single j (1 : ℝ)) = Pi.single (⟨j.1, hj⟩ : Fin 3) (1 : ℝ) := by
            funext i
            by_cases hij : i.1 = j.1
            · have hi : i = ⟨j.1, hj⟩ := Fin.ext hij
              subst hi
              have hj' : (⟨j.1, Nat.lt_of_lt_of_le hj hn⟩ : Fin (k + 1)) = j := Fin.ext rfl
              simp [vecProj3, hj']
            · have hi : i ≠ ⟨j.1, hj⟩ := fun h => hij (congrArg Fin.val h)
              have hj' : (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin (k + 1)) ≠ j := fun h => hij (congrArg Fin.val h)
              simp [vecProj3, hi, hj']
          rw [h1]; rfl
        · rw [dite_eq_right hj, dite_eq_right hj]
          simp [partialX]
      simp_rw [hterm]
      have hconv : (fun j : Fin (k + 1) =>
          if h : j.1 < 3 then
            partialX (fun z => fluxOf F₃ (spatialGradAt (fun w => u₃ w t) z) c ⟨j.1, h⟩)
              ⟨j.1, h⟩ (vecProj3 hn x)
          else 0) =
          fun j : Fin (k + 1) => if j.1 < 3 then
            (if h : j.1 < 3 then
              partialX (fun z => fluxOf F₃ (spatialGradAt (fun w => u₃ w t) z) c ⟨j.1, h⟩)
                ⟨j.1, h⟩ (vecProj3 hn x)
            else 0) else 0 := by
        funext j; by_cases hj : j.1 < 3 <;> simp [hj]
      rw [hconv, ← sum_fin3_eq_filter hn]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
    rw [hdiv_eq]
    exact hpde₃ (vecProj3 hn x) t ht
  have hsm_open : ContDiffOn ℝ ∞ (fun p : (Fin (k + 1) → ℝ) × ℝ => u p.1 p.2)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) :=
    hsm.mono fun p hp => ⟨⟨hp.2.1.le, hp.2.2.le⟩, fun h => hp.2.2.ne h.2⟩
  have hsol : IsEnergySolution 22 (k + 1) F u₀ u :=
    classical_to_unified_energy hF_uc hL hper hsm_open hcont hlip hpde
  refine ⟨min lam₃ 1, max Lam₃ 1, F, u₀, u, hF_uc, hu₀_sm, hper (-1) ⟨le_refl _, by norm_num⟩,
    hsol, fun u' hu' => energy_solution_unique hF_uc hu' hsol, hsm, hcont, hlip, ?_⟩
  -- Failure of spatial differentiability at t = 0 on {0} × T^{n-3}
  intro x hx hdiff
  let emb : (Fin 3 → ℝ) → (Fin (k + 1) → ℝ) :=
    fun z j => if h : j.1 < 3 then x j + z ⟨j.1, h⟩ else x j
  have hemb_diff : DifferentiableAt ℝ emb 0 := by
    refine differentiableAt_pi.2 fun j => ?_
    by_cases hj : j.1 < 3
    · have heq : (fun z : Fin 3 → ℝ => emb z j) = fun z => x j + z ⟨j.1, hj⟩ :=
        funext fun z => dite_eq_left hj
      rw [heq]
      exact (differentiableAt_const _).add (differentiableAt_apply (⟨j.1, hj⟩ : Fin 3) 0)
    · have heq : (fun z : Fin 3 → ℝ => emb z j) = fun _ => x j :=
        funext fun z => dite_eq_right hj
      rw [heq]
      exact differentiableAt_const _
  have hemb0 : emb 0 = x := by
    funext j
    dsimp only [emb]
    split_ifs with h
    · simp
    · rfl
  have hcomp_diff : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => u (emb z) 0) 0 :=
    (by rwa [hemb0] : DifferentiableAt ℝ (fun y => u y 0) (emb 0)).comp 0 hemb_diff
  have hfun_eq : (fun z : Fin 3 → ℝ => u (emb z) 0) = fun z => u₃ z 0 := by
    funext z
    have hp : vecProj3 hn (emb z) = fun i : Fin 3 =>
        z i + 2 * Real.pi * ((Classical.choose (hx i) : ℤ) : ℝ) := by
      funext i
      have hxi := Classical.choose_spec (hx i)
      have hval : emb z ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ =
          x ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ + z i := by
        dsimp only [emb]
        rw [dite_eq_left (show (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin (k + 1)).1 < 3 from i.2)]
      change emb z ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ = _
      rw [hval]
      linarith [hxi]
    change u₃ (vecProj3 hn (emb z)) 0 = u₃ z 0
    rw [hp]
    exact hper₃ 0 ⟨by norm_num, le_refl 0⟩ z (fun i => Classical.choose (hx i))
  rw [hfun_eq] at hcomp_diff
  exact hnd₃ hcomp_diff

end Proofs
end GradientFlowBlowup5D
