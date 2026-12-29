module

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import TorusGradFlow.Defs
public import TorusGradFlow.Proofs.PeriodicPoisson
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Section 3.1 (Part 2) & Lemma 3: Divergence-Free Auxiliary Flux via 12 Heat Modes

Constructs a smooth `2π`-periodic trace-free `3 × 4` potential `V` with `∑_j ∂_j V_{jμ} = g_μ`
and `∑_j V_{jj} = 0` from `exists_periodic_poisson_inv`, solves `V_{jμ} = ∑_{α,i} Q^α_{ij} ∂_i ∂_μ z^α`
explicitly with skew-symmetric `3 × 3` matrices `Q^α`, and sets `H^α_i = ∑_j ∂_j Q^α_{ij}` to
obtain `div H = 0` and `H : ∂_μ Z = g_μ`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff BigOperators
open MeasureTheory Set

namespace TorusGradFlow.Proofs

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-! ### Scalar spatial differentiation -/

private abbrev ScalarField := Vec 3 → ℝ → ℝ

private def D (j : Fin 3) (f : ScalarField) : ScalarField :=
  fun x t => pderiv j (fun y => f y t) x

private lemma idD (x : Vec 3) :
    HasFDerivAt (fun y : Vec 3 => y) (ContinuousLinearMap.id ℝ (Vec 3)) x := by
  apply hasFDerivAt_id

private lemma constD (x : Vec 3) (c : ℝ) :
    HasFDerivAt (fun _ : Vec 3 => c) (0 : Vec 3 →L[ℝ] ℝ) x := by
  apply hasFDerivAt_const

private lemma pd_add {f g : Vec 3 → ℝ} {x : Vec 3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv j (fun y => f y + g y) x = pderiv j f x + pderiv j g x := by
  exact congrArg (fun L : Vec 3 →L[ℝ] ℝ => L (Pi.single j 1))
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv

private lemma pd_sub {f g : Vec 3 → ℝ} {x : Vec 3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv j (fun y => f y - g y) x = pderiv j f x - pderiv j g x := by
  exact congrArg (fun L : Vec 3 →L[ℝ] ℝ => L (Pi.single j 1))
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv

private lemma pd_neg {f : Vec 3 → ℝ} {x : Vec 3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) :
    pderiv j (fun y => -f y) x = -pderiv j f x := by
  exact congrArg (fun L : Vec 3 →L[ℝ] ℝ => L (Pi.single j 1))
    hf.hasFDerivAt.neg.fderiv

private lemma pd_mul {f g : Vec 3 → ℝ} {x : Vec 3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv j (fun y => f y * g y) x =
      pderiv j f x * g x + f x * pderiv j g x := by
  refine (congrArg (fun L : Vec 3 →L[ℝ] ℝ => L (Pi.single j 1))
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv).trans ?_
  simp [pderiv, smul_eq_mul]; ring

private lemma pd_const_mul {f : Vec 3 → ℝ} {x : Vec 3} (j : Fin 3) (c : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    pderiv j (fun y => c * f y) x = c * pderiv j f x := by
  rw [pd_mul j (constD x c).differentiableAt hf]
  have hc : pderiv j (fun _ : Vec 3 => c) x = 0 := by
    unfold pderiv
    rw [(constD x c).fderiv]
    rfl
  rw [hc, zero_mul, zero_add]

private lemma pd_sum {ι : Type} [Fintype ι] (f : ι → Vec 3 → ℝ)
    (x : Vec 3) (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∑ i, f i y) x ∧
    ∀ j : Fin 3, pderiv j (fun y => ∑ i, f i y) x =
      ∑ i, pderiv j (f i) x := by
  classical
  have aux (s : Finset ι) :
      DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x ∧
      ∀ j : Fin 3, pderiv j (fun y => ∑ i ∈ s, f i y) x =
        ∑ i ∈ s, pderiv j (f i) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨(constD x 0).differentiableAt, ?_⟩
      intro j
      unfold pderiv
      rw [(constD x 0).fderiv]
      rfl
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(hf i).add ih.1, ?_⟩
      intro j
      rw [pd_add j (hf i) ih.1, ih.2 j]
  exact aux Finset.univ

private lemma smooth_fderiv {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) := by
  exact hf.fderiv_right (by simp)

private lemma smooth_pd {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : Fin 3) : ContDiff ℝ ∞ (pderiv j f) := by
  let L : (Vec 3 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Vec 3)
  exact L.contDiff.comp (smooth_fderiv hf)

private lemma pd_comm {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 3) (x : Vec 3) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have he (r s : Fin 3) :
      pderiv r (pderiv s f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single r 1) (Pi.single s 1) := by
    let L : (Vec 3 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single s (1 : ℝ) : Vec 3)
    have hd := ((smooth_fderiv hf).differentiable (by simp) x).hasFDerivAt
    have hc := L.hasFDerivAt.comp x hd
    change fderiv ℝ (L ∘ fderiv ℝ f) x (Pi.single r 1) = _
    rw [hc.fderiv]
    rfl
  rw [he i j, he j i]
  have hs : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hs _ _

/-! ### Smooth periodic scalar fields on a closed time interval -/

private def Reg (a b : ℝ) (f : ScalarField) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Set.Icc a b) ∧
    ∀ t ∈ Set.Icc a b, IsPeriodic (fun x => f x t)

variable {a b : ℝ}

private lemma reg_const (c : ℝ) : Reg a b (fun _ _ => c) := by
  exact ⟨contDiffOn_const, fun _ _ _ _ => rfl⟩

private lemma Reg.add {f g : ScalarField} (hf : Reg a b f) (hg : Reg a b g) :
    Reg a b (fun x t => f x t + g x t) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro t ht x k
  exact congrArg₂ (fun u v : ℝ => u + v) (hf.2 t ht x k) (hg.2 t ht x k)

private lemma Reg.sub {f g : ScalarField} (hf : Reg a b f) (hg : Reg a b g) :
    Reg a b (fun x t => f x t - g x t) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  intro t ht x k
  exact congrArg₂ (fun u v : ℝ => u - v) (hf.2 t ht x k) (hg.2 t ht x k)

private lemma Reg.neg {f : ScalarField} (hf : Reg a b f) :
    Reg a b (fun x t => -f x t) := by
  refine ⟨hf.1.neg, ?_⟩
  intro t ht x k
  exact congrArg (fun u : ℝ => -u) (hf.2 t ht x k)

private lemma Reg.mul {f g : ScalarField} (hf : Reg a b f) (hg : Reg a b g) :
    Reg a b (fun x t => f x t * g x t) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  intro t ht x k
  exact congrArg₂ (fun u v : ℝ => u * v) (hf.2 t ht x k) (hg.2 t ht x k)

private lemma reg_sum {ι : Type} [Fintype ι] (F : ι → ScalarField)
    (hF : ∀ i, Reg a b (F i)) :
    Reg a b (fun x t => ∑ i, F i x t) := by
  classical
  have aux (s : Finset ι) : Reg a b (fun x t => ∑ i ∈ s, F i x t) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using (reg_const (a := a) (b := b) 0)
    | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using (hF i).add ih
  exact aux Finset.univ

private lemma Reg.slice {f : ScalarField} (hf : Reg a b f) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ContDiff ℝ ∞ (fun x => f x t) := by
  have h : ContDiff ℝ ∞ (fun y : Vec 3 => (y, t)) := by
    fun_prop
  have hm : MapsTo (fun y : Vec 3 => (y, t)) Set.univ
      (Set.univ ×ˢ Set.Icc a b) := by
    intro y _
    exact ⟨Set.mem_univ _, ht⟩
  rw [← contDiffOn_univ]
  exact hf.1.comp h.contDiffOn hm

private lemma Reg.spatial {f : ScalarField} (hf : Reg a b f) (hab : a < b) (j : Fin 3) :
    Reg a b (D j f) := by
  let S : Set (Vec 3 × ℝ) := Set.univ ×ˢ Set.Icc a b
  have hs : UniqueDiffOn ℝ S := by
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  have hF : ContDiffOn ℝ ∞ (Function.uncurry f) S := hf.1
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ (Function.uncurry f) S) S :=
    hF.fderivWithin hs (by simp)
  constructor
  · let v : Vec 3 × ℝ := (Pi.single j 1, 0)
    let L : ((Vec 3 × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v
    have hl : ContDiffOn ℝ ∞
        (fun p => fderivWithin ℝ (Function.uncurry f) S p v) S :=
      L.contDiff.comp_contDiffOn hd
    refine hl.congr ?_
    rintro ⟨x, t⟩ hxt
    have ht : t ∈ Set.Icc a b := hxt.2
    have hm : MapsTo (fun y : Vec 3 => (y, t)) Set.univ S := by
      intro y _
      exact ⟨Set.mem_univ _, ht⟩
    have hi : HasFDerivAt (fun y : Vec 3 => (y, t))
        ((ContinuousLinearMap.id ℝ (Vec 3)).prod (0 : Vec 3 →L[ℝ] ℝ)) x :=
      (idD x).prodMk (constD x t)
    have hc := (hF.differentiableOn (by simp) (x, t) hxt).hasFDerivWithinAt.comp
      x hi.hasFDerivWithinAt hm
    have he := hc.hasFDerivAt (by simp)
    exact congrArg (fun M : Vec 3 →L[ℝ] ℝ => M (Pi.single j 1)) he.fderiv
  · intro t ht x k
    let d : Vec 3 := fun i => 2 * Real.pi * (k i : ℝ)
    have he : (fun y => f y t) ∘ (fun y : Vec 3 => y + d) =
        (fun y => f y t) := by
      funext y
      exact hf.2 t ht y k
    have hd' := ((hf.slice ht).differentiable (by simp) (x + d)).hasFDerivAt
    have hconst : HasFDerivAt (fun _ : Vec 3 => d)
        (0 : Vec 3 →L[ℝ] Vec 3) x := by
      apply hasFDerivAt_const
    have hshift : HasFDerivAt (fun y : Vec 3 => y + d)
        (ContinuousLinearMap.id ℝ (Vec 3)) x := by
      have h := (idD x).add hconst
      rw [add_zero] at h
      exact h
    have hc := hd'.comp x hshift
    rw [he] at hc
    exact congrArg (fun M : Vec 3 →L[ℝ] ℝ => M (Pi.single j 1)) hc.fderiv.symm

/-! ### The trace-free potential -/

private def makeV (P : Mat 3 4) (j : Fin 3) (μ : Fin 4) : ℝ :=
  if h : μ.val < 3 then
    -P j μ + (1 / 2 : ℝ) *
      ((if j = (⟨μ.val, h⟩ : Fin 3) then (1 : ℝ) else 0) *
        (∑ r : Fin 3, P r r.castSucc) - P ⟨μ.val, h⟩ j.castSucc)
  else
    -P j μ

private lemma makeV_trace (P : Mat 3 4) :
    makeV P 0 0 + makeV P 1 1 + makeV P 2 2 = 0 := by
  norm_num [makeV, Fin.sum_univ_three]; ring!

private lemma reg_makeV (P : Vec 3 → ℝ → Mat 3 4)
    (hP : ∀ i μ, Reg a b (fun x t => P x t i μ))
    (j : Fin 3) (μ : Fin 4) :
    Reg a b (fun x t => makeV (P x t) j μ) := by
  by_cases h : μ.val < 3
  · simp only [makeV, dite_eq_left h]
    let m : Fin 3 := ⟨μ.val, h⟩
    have hs := reg_sum (fun r : Fin 3 => fun x t => P x t r r.castSucc)
      (fun r => hP r r.castSucc)
    exact (hP j μ).neg.add
      ((reg_const (1 / 2 : ℝ)).mul
        (((reg_const (if j = m then (1 : ℝ) else 0)).mul hs).sub
          (hP m j.castSucc)))
  · simp only [makeV, dite_eq_right h]
    exact (hP j μ).neg

private lemma pd_makeV (P : Vec 3 → Mat 3 4) (x : Vec 3)
    (hP : ∀ i μ, DifferentiableAt ℝ (fun y => P y i μ) x)
    (j : Fin 3) (μ : Fin 4) :
    pderiv j (fun y => makeV (P y) j μ) x =
      makeV (fun i ν => pderiv j (fun y => P y i ν) x) j μ := by
  by_cases h : μ.val < 3
  · simp only [makeV, dite_eq_left h]
    let m : Fin 3 := ⟨μ.val, h⟩
    let c : ℝ := if j = m then 1 else 0
    have hs := pd_sum (fun r : Fin 3 => fun y => P y r r.castSucc) x
      (fun r => hP r r.castSucc)
    have hc : DifferentiableAt ℝ
        (fun y => c * ∑ r : Fin 3, P y r r.castSucc) x :=
      (constD x c).differentiableAt.mul hs.1
    have hn : DifferentiableAt ℝ
        (fun y => c * (∑ r : Fin 3, P y r r.castSucc) - P y m j.castSucc) x :=
      hc.sub (hP m j.castSucc)
    have hp : DifferentiableAt ℝ (fun y => -P y j μ) x :=
      (hP j μ).neg
    have hm : DifferentiableAt ℝ
        (fun y => (1 / 2 : ℝ) *
          (c * (∑ r : Fin 3, P y r r.castSucc) - P y m j.castSucc)) x :=
      (constD x (1 / 2 : ℝ)).differentiableAt.mul hn
    refine (pd_add j hp hm).trans ?_
    rw [pd_neg j (hP j μ), pd_const_mul j (1 / 2 : ℝ) hn]
    rw [pd_sub j hc (hP m j.castSucc), pd_const_mul j c hs.1, hs.2 j]
  · simp only [makeV, dite_eq_right h]
    exact pd_neg j (hP j μ)

private lemma makeV_div (P : Fin 3 → Mat 3 4)
    (hsym : ∀ i j μ, P i j μ = P j i μ) (μ : Fin 4) :
    (∑ j : Fin 3, makeV (P j) j μ) = -(∑ j : Fin 3, P j j μ) := by
  by_cases h : μ.val < 3
  · let m : Fin 3 := ⟨μ.val, h⟩
    have he :
        (∑ j : Fin 3, (if j = m then (1 : ℝ) else 0) *
          (∑ r : Fin 3, P j r r.castSucc)) =
          ∑ j : Fin 3, P j m j.castSucc := by
      calc
        _ = ∑ r : Fin 3, P m r r.castSucc := by
          simp [ite_mul]
        _ = _ := Finset.sum_congr rfl (fun r _ => hsym m r r.castSucc)
    simp only [makeV, dite_eq_left h, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [he]
    ring
  · simp only [makeV, dite_eq_right h, Finset.sum_neg_distrib]

private lemma exists_potential
    (a b : ℝ) (hab : a < b)
    (g : Fin 4 → Vec 3 → ℝ → ℝ)
    (hsmooth : ∀ μ : Fin 4,
      ContDiffOn ℝ ∞ (Function.uncurry (g μ)) (Set.univ ×ˢ Set.Icc a b))
    (hper : ∀ μ : Fin 4, ∀ t ∈ Set.Icc a b, IsPeriodic (fun x => g μ x t))
    (hmean : ∀ μ : Fin 4, ∀ t ∈ Set.Icc a b, ∫ x in torusCube 3, g μ x t = 0) :
    ∃ V : Vec 3 → ℝ → Mat 3 4,
      (∀ j μ, Reg a b (fun x t => V x t j μ)) ∧
      (∀ x t, V x t 0 0 + V x t 1 1 + V x t 2 2 = 0) ∧
      (∀ μ x, ∀ t ∈ Set.Icc a b,
        (∑ j : Fin 3, pderiv j (fun y => V y t j μ) x) = g μ x t) := by
  choose u hu₁ hu₂ hu₃ using
    (fun μ => exists_periodic_poisson_inv a b hab (g μ)
      (hsmooth μ) (hper μ) (hmean μ))
  have hu (μ : Fin 4) : Reg a b (u μ) := ⟨hu₁ μ, hu₂ μ⟩
  let P : Vec 3 → ℝ → Mat 3 4 := fun x t i μ => D i (u μ) x t
  have hP (i : Fin 3) (μ : Fin 4) : Reg a b (fun x t => P x t i μ) :=
    (hu μ).spatial hab i
  refine ⟨(fun x t => makeV (P x t)), reg_makeV P hP, ?_, ?_⟩
  · intro x t
    exact makeV_trace (P x t)
  · intro μ x t ht
    let L : Fin 3 → Mat 3 4 :=
      fun j i ν => pderiv j (fun y => P y t i ν) x
    have hL (i j : Fin 3) (ν : Fin 4) : L i j ν = L j i ν :=
      pd_comm ((hu ν).slice ht) i j x
    have hd (i : Fin 3) (ν : Fin 4) :
        DifferentiableAt ℝ (fun y => P y t i ν) x :=
      ((hP i ν).slice ht).differentiable (by simp) x
    calc
      _ = ∑ j : Fin 3, makeV (L j) j μ := by
        exact Finset.sum_congr rfl (fun j _ =>
          pd_makeV (fun y => P y t) x hd j μ)
      _ = -(∑ j : Fin 3, L j j μ) := makeV_div L hL μ
      _ = g μ x t := hu₃ μ x t ht

/-! ### Explicit skew matrices -/

private def tri (p q r : ℝ) : Mat 3 3 :=
  ![![0, p, q], ![-p, 0, r], ![-q, -r, 0]]

private lemma tri_skew (p q r : ℝ) (i j : Fin 3) :
    tri p q r i j = -tri p q r j i := by
  fin_cases i <;> fin_cases j <;> simp [tri]

private lemma reg_tri {p q r : ScalarField}
    (hp : Reg a b p) (hq : Reg a b q) (hr : Reg a b r)
    (i j : Fin 3) :
    Reg a b (fun x t => tri (p x t) (q x t) (r x t) i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact reg_const 0
    | exact hp
    | exact hq
    | exact hr
    | exact hp.neg
    | exact hq.neg
    | exact hr.neg

private def A (V : Mat 3 4) (r : Fin 6) : Mat 3 3 :=
  tri
    (![V 1 0 + V 0 0, V 0 0 - V 0 1, 0, -V 0 0, 0, 0] r)
    (![V 2 0, 0, -V 0 2, 0, 0, 0] r)
    (![0, V 2 1 - V 2 2, -(V 1 2 + V 2 2), 0, 0, V 2 2] r)

private def B (V : Mat 3 4) (r : Fin 6) : Mat 3 3 :=
  tri
    (![0, -V 0 3, 0, 0, 0, 0] r)
    (![V 2 3, 0, 0, 0, 0, 0] r)
    (![0, 0, -V 1 3, 0, 0, 0] r)

private lemma A_skew (V : Mat 3 4) (r : Fin 6) (i j : Fin 3) :
    A V r i j = -A V r j i := by
  unfold A
  apply tri_skew

private lemma B_skew (V : Mat 3 4) (r : Fin 6) (i j : Fin 3) :
    B V r i j = -B V r j i := by
  unfold B
  apply tri_skew

private lemma reg_A (V : Vec 3 → ℝ → Mat 3 4)
    (hV : ∀ i μ, Reg a b (fun x t => V x t i μ))
    (r : Fin 6) (i j : Fin 3) :
    Reg a b (fun x t => A (V x t) r i j) := by
  fin_cases r
  · exact reg_tri ((hV 1 0).add (hV 0 0)) (hV 2 0) (reg_const 0) i j
  · exact reg_tri ((hV 0 0).sub (hV 0 1)) (reg_const 0)
      ((hV 2 1).sub (hV 2 2)) i j
  · exact reg_tri (reg_const 0) (hV 0 2).neg
      ((hV 1 2).add (hV 2 2)).neg i j
  · exact reg_tri (hV 0 0).neg (reg_const 0) (reg_const 0) i j
  · exact reg_tri (reg_const 0) (reg_const 0) (reg_const 0) i j
  · exact reg_tri (reg_const 0) (reg_const 0) (hV 2 2) i j

private lemma reg_B (V : Vec 3 → ℝ → Mat 3 4)
    (hV : ∀ i μ, Reg a b (fun x t => V x t i μ))
    (r : Fin 6) (i j : Fin 3) :
    Reg a b (fun x t => B (V x t) r i j) := by
  fin_cases r
  · exact reg_tri (reg_const 0) (hV 2 3) (reg_const 0) i j
  · exact reg_tri (hV 0 3).neg (reg_const 0) (reg_const 0) i j
  · exact reg_tri (reg_const 0) (reg_const 0) (hV 1 3).neg i j
  · exact reg_tri (reg_const 0) (reg_const 0) (reg_const 0) i j
  · exact reg_tri (reg_const 0) (reg_const 0) (reg_const 0) i j
  · exact reg_tri (reg_const 0) (reg_const 0) (reg_const 0) i j

private lemma waves_eq :
    heatWaves =
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
        ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] := by
  funext r
  fin_cases r <;> rfl

private lemma wave_norm_ne (r : Fin 6) :
    vecNormSq (heatWaves r) ≠ 0 := by
  fin_cases r <;>
    norm_num [vecNormSq, vecDot, Fin.sum_univ_three, waves_eq]

private lemma sum_six (F : Fin 6 → ℝ) :
    (∑ r : Fin 6, F r) =
      F 0 + F 1 + F 2 + F 3 + F 4 + F 5 := by
  simp [Fin.sum_univ_succ]; ring!

private def waveTerm (V : Mat 3 4) (r : Fin 6) (i j : Fin 3)
    (μ : Fin 4) : ℝ :=
  heatWaves r i *
    (if h : μ.val < 3 then A V r i j * heatWaves r ⟨μ.val, h⟩
     else B V r i j)

private lemma wave_decomposition (V : Mat 3 4)
    (hV : V 0 0 + V 1 1 + V 2 2 = 0) (j : Fin 3) (μ : Fin 4) :
    (∑ r : Fin 6, ∑ i : Fin 3, waveTerm V r i j μ) = V j μ := by
  rw [sum_six]
  fin_cases j <;> fin_cases μ <;>
    norm_num [Fin.sum_univ_three, waveTerm, waves_eq, A, B, tri];
    linarith!

/-! ### Scalar heat factors and their spatial derivatives -/

private def waveIdx (α : Fin 12) : Fin 6 :=
  ⟨α.val / 2, Nat.div_lt_of_lt_mul α.isLt⟩

private def evenIdx (r : Fin 6) : Fin 12 :=
  ⟨2 * r.val, by omega⟩

private def oddIdx (r : Fin 6) : Fin 12 :=
  ⟨2 * r.val + 1, by omega⟩

private lemma waveIdx_even (r : Fin 6) : waveIdx (evenIdx r) = r := by
  apply Fin.ext
  simp only [waveIdx, evenIdx]
  omega

private lemma waveIdx_odd (r : Fin 6) : waveIdx (oddIdx r) = r := by
  apply Fin.ext
  simp only [waveIdx, oddIdx]
  omega

private lemma even_mod (r : Fin 6) : (evenIdx r).val % 2 = 0 := by
  simp only [evenIdx]
  omega

private lemma odd_mod (r : Fin 6) : (oddIdx r).val % 2 ≠ 0 := by
  simp only [oddIdx]
  omega

private lemma sum_pairs (F : Fin 12 → ℝ) :
    (∑ α : Fin 12, F α) =
      ∑ r : Fin 6, (F (evenIdx r) + F (oddIdx r)) := by
  simp [Fin.sum_univ_succ, evenIdx, oddIdx]; ring!

private def trig (α : Fin 12) (s : ℝ) : ℝ :=
  if α.val % 2 = 0 then -Real.sin s else Real.cos s

private def trigD (α : Fin 12) (s : ℝ) : ℝ :=
  if α.val % 2 = 0 then -Real.cos s else -Real.sin s

private lemma trig_deriv (α : Fin 12) (s : ℝ) :
    HasDerivAt (trig α) (trigD α s) s := by
  by_cases h : α.val % 2 = 0
  · have he : trig α = (fun u => -Real.sin u) := by
      funext u
      simp only [trig, ite_eq_left h]
    rw [he]
    simp only [trigD, ite_eq_left h]
    exact (Real.hasDerivAt_sin s).neg
  · have he : trig α = Real.cos := by
      funext u
      simp only [trig, ite_eq_right h]
    rw [he]
    simp only [trigD, ite_eq_right h]
    exact Real.hasDerivAt_cos s

private def phaseL (k : Vec 3) : Vec 3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, k i • (ContinuousLinearMap.proj i : Vec 3 →L[ℝ] ℝ)

private lemma phaseL_apply (k x : Vec 3) :
    phaseL k x = vecDot k x := by
  simp [phaseL, vecDot, Fin.sum_univ_three, smul_eq_mul]

private lemma phaseL_single (k : Vec 3) (j : Fin 3) :
    phaseL k (Pi.single j 1) = k j := by
  rw [phaseL_apply]
  simp [vecDot, Pi.single_apply]

private lemma phaseD (k x : Vec 3) :
    HasFDerivAt (fun y => vecDot k y) (phaseL k) x := by
  have he : (fun y => vecDot k y) = ⇑(phaseL k) :=
    funext fun y => (phaseL_apply k y).symm
  rw [he]
  exact (phaseL k).hasFDerivAt

private lemma pd_wave (k x : Vec 3) (j : Fin 3) (F : ℝ → ℝ)
    (hF : DifferentiableAt ℝ F (vecDot k x)) :
    pderiv j (fun y => F (vecDot k y)) x =
      k j * deriv F (vecDot k x) := by
  have hd := hF.hasFDerivAt.comp x (phaseD k x)
  change fderiv ℝ (F ∘ (fun y => vecDot k y)) x (Pi.single j 1) = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, phaseL_single]
  change fderiv ℝ F (vecDot k x) (k j) =
    k j * fderiv ℝ F (vecDot k x) 1
  simpa only [smul_eq_mul, mul_one] using
    (fderiv ℝ F (vecDot k x)).map_smul (k j) (1 : ℝ)

private lemma phase_period (r : Fin 6) (x : Vec 3) (k : Fin 3 → ℤ) :
    ∃ n : ℤ,
      vecDot (heatWaves r) (fun i => x i + 2 * Real.pi * (k i : ℝ)) =
        vecDot (heatWaves r) x + (n : ℝ) * (2 * Real.pi) := by
  let n : Fin 6 → ℤ :=
    ![k 0, k 1, k 2, k 0 + k 1, k 0 + k 2, k 1 + k 2]
  refine ⟨n r, ?_⟩
  fin_cases r <;>
    norm_num [n, vecDot, Fin.sum_univ_three, waves_eq] <;>
    ring

private lemma reg_sin (r : Fin 6) :
    Reg a b (fun x _ => Real.sin (vecDot (heatWaves r) x)) := by
  constructor
  · change ContDiffOn ℝ ∞
      (fun p : Vec 3 × ℝ => Real.sin (vecDot (heatWaves r) p.1)) _
    simp only [vecDot, Fin.sum_univ_three]
    fun_prop
  · intro t ht x k
    obtain ⟨n, hn⟩ := phase_period r x k
    exact (congrArg Real.sin hn).trans
      (Real.sin_add_int_mul_two_pi (vecDot (heatWaves r) x) n)

private lemma reg_cos (r : Fin 6) :
    Reg a b (fun x _ => Real.cos (vecDot (heatWaves r) x)) := by
  constructor
  · change ContDiffOn ℝ ∞
      (fun p : Vec 3 × ℝ => Real.cos (vecDot (heatWaves r) p.1)) _
    simp only [vecDot, Fin.sum_univ_three]
    fun_prop
  · intro t ht x k
    obtain ⟨n, hn⟩ := phase_period r x k
    exact (congrArg Real.cos hn).trans
      (Real.cos_add_int_mul_two_pi (vecDot (heatWaves r) x) n)

private lemma reg_trig (α : Fin 12) :
    Reg a b (fun x _ => trig α (vecDot (heatWaves (waveIdx α)) x)) := by
  by_cases h : α.val % 2 = 0
  · simp only [trig, ite_eq_left h]
    exact (reg_sin (waveIdx α)).neg
  · simp only [trig, ite_eq_right h]
    exact reg_cos (waveIdx α)

private lemma reg_trigD (α : Fin 12) :
    Reg a b (fun x _ => trigD α (vecDot (heatWaves (waveIdx α)) x)) := by
  by_cases h : α.val % 2 = 0
  · simp only [trigD, ite_eq_left h]
    exact (reg_cos (waveIdx α)).neg
  · simp only [trigD, ite_eq_right h]
    exact (reg_sin (waveIdx α)).neg

private lemma reg_exp_time (c : ℝ) :
    Reg a b (fun _ t => Real.exp (c * t)) := by
  constructor
  · change ContDiffOn ℝ ∞ (fun p : Vec 3 × ℝ => Real.exp (c * p.2)) _
    fun_prop
  · intro t ht x k
    rfl

private def zMode (μ : Fin 4) (α : Fin 12) (t s : ℝ) : ℝ :=
  let k := heatWaves (waveIdx α)
  if h : μ.val < 3 then
    Real.exp (-vecNormSq k * t) * k ⟨μ.val, h⟩ * trigD α s
  else
    Real.exp (-vecNormSq k * t) * (-vecNormSq k) * trig α s

private lemma zMode_diff (μ : Fin 4) (α : Fin 12) (t s : ℝ) :
    DifferentiableAt ℝ (zMode μ α t) s := by
  delta zMode
  by_cases h : μ.val < 3
  · simp only [dite_eq_left h]
    by_cases hα : α.val % 2 = 0
    · simp only [trigD, ite_eq_left hα]
      fun_prop
    · simp only [trigD, ite_eq_right hα]
      fun_prop
  · simp only [dite_eq_right h]
    by_cases hα : α.val % 2 = 0
    · simp only [trig, ite_eq_left hα]
      fun_prop
    · simp only [trig, ite_eq_right hα]
      fun_prop

private lemma gradZ_entry (x : Vec 3) (t : ℝ) (α : Fin 12) (i : Fin 3) :
    heatGradZ x t α i =
      Real.exp (-vecNormSq (heatWaves (waveIdx α)) * t) *
        heatWaves (waveIdx α) i *
        trig α (vecDot (heatWaves (waveIdx α)) x) := by
  by_cases h : α.val % 2 = 0 <;>
    simp only [heatGradZ, waveIdx, trig, h, ite_true, ite_false]; ring

private lemma amp_deriv (k : Vec 3) (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-vecNormSq k * s))
      (Real.exp (-vecNormSq k * t) * (-vecNormSq k)) t := by
  simpa only [mul_one] using
    ((hasDerivAt_id' t).const_mul (-vecNormSq k)).exp

private lemma gradZ_space_diff (x : Vec 3) (t : ℝ) :
    DifferentiableAt ℝ (fun y => heatGradZ y t) x := by
  refine differentiableAt_pi.mpr fun α => differentiableAt_pi.mpr fun i => ?_
  simp only [gradZ_entry]
  let k := heatWaves (waveIdx α)
  exact (constD x (Real.exp (-vecNormSq k * t) * k i)).differentiableAt.mul
    ((trig_deriv α (vecDot k x)).differentiableAt.comp x
      (phaseD k x).differentiableAt)

private lemma gradZ_time_diff (x : Vec 3) (t : ℝ) :
    DifferentiableAt ℝ (fun s => heatGradZ x s) t := by
  refine differentiableAt_pi.mpr fun α => differentiableAt_pi.mpr fun i => ?_
  simp only [gradZ_entry]
  let k := heatWaves (waveIdx α)
  exact (((amp_deriv k t).mul_const (k i)).mul_const
    (trig α (vecDot k x))).differentiableAt

private lemma eval_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Mat 12 3} {x : E} (hF : DifferentiableAt ℝ F x)
    (v : E) (α : Fin 12) (i : Fin 3) :
    fderiv ℝ F x v α i = fderiv ℝ (fun y => F y α i) x v := by
  let L₁ : Mat 12 3 →L[ℝ] Vec 3 := ContinuousLinearMap.proj α
  let L₂ : Vec 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L := L₂.comp L₁
  have hd := L.hasFDerivAt.comp x hF.hasFDerivAt
  change _ = fderiv ℝ (L ∘ F) x v
  rw [hd.fderiv]
  rfl

private lemma spacetime_entry (μ : Fin 4) (x : Vec 3) (t : ℝ)
    (α : Fin 12) (i : Fin 3) :
    spacetimeDerivZ μ x t α i =
      heatWaves (waveIdx α) i *
        zMode μ α t (vecDot (heatWaves (waveIdx α)) x) := by
  let k := heatWaves (waveIdx α)
  by_cases h : μ.val < 3
  · let m : Fin 3 := ⟨μ.val, h⟩
    simp only [spacetimeDerivZ, dite_eq_left h]
    change fderiv ℝ (fun y => heatGradZ y t) x (Pi.single m 1) α i = _
    rw [eval_fderiv (gradZ_space_diff x t)]
    change pderiv m (fun y => heatGradZ y t α i) x = _
    simp only [gradZ_entry]
    have hd := (trig_deriv α (vecDot k x)).differentiableAt
    have hc : DifferentiableAt ℝ (fun y => trig α (vecDot k y)) x :=
      hd.comp x (phaseD k x).differentiableAt
    rw [pd_const_mul m (Real.exp (-vecNormSq k * t) * k i) hc]
    rw [pd_wave k x m (trig α) hd, (trig_deriv α (vecDot k x)).deriv]
    simp only [zMode, dite_eq_left h, k, m]
    ring
  · simp only [spacetimeDerivZ, dite_eq_right h]
    change fderiv ℝ (fun s => heatGradZ x s) t 1 α i = _
    rw [eval_fderiv (gradZ_time_diff x t)]
    change deriv (fun s => heatGradZ x s α i) t = _
    simp only [gradZ_entry]
    have hd := ((amp_deriv k t).mul_const (k i)).mul_const
      (trig α (vecDot k x))
    rw [hd.deriv]
    simp only [zMode, dite_eq_right h, k]
    ring

private lemma spacetime_diff (μ : Fin 4) (x : Vec 3) (t : ℝ)
    (α : Fin 12) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => spacetimeDerivZ μ y t α i) x := by
  simp only [spacetime_entry]
  let k := heatWaves (waveIdx α)
  exact (constD x (k i)).differentiableAt.mul
    ((zMode_diff μ α t (vecDot k x)).comp x (phaseD k x).differentiableAt)

private lemma spacetime_pd (μ : Fin 4) (x : Vec 3) (t : ℝ)
    (α : Fin 12) (i j : Fin 3) :
    pderiv j (fun y => spacetimeDerivZ μ y t α i) x =
      heatWaves (waveIdx α) i *
        (heatWaves (waveIdx α) j *
          deriv (zMode μ α t) (vecDot (heatWaves (waveIdx α)) x)) := by
  simp only [spacetime_entry]
  let k := heatWaves (waveIdx α)
  have hd := zMode_diff μ α t (vecDot k x)
  have hc : DifferentiableAt ℝ (fun y => zMode μ α t (vecDot k y)) x :=
    hd.comp x (phaseD k x).differentiableAt
  rw [pd_const_mul j (k i) hc, pd_wave k x j (zMode μ α t) hd]

private lemma spacetime_symm (μ : Fin 4) (x : Vec 3) (t : ℝ)
    (α : Fin 12) (i j : Fin 3) :
    pderiv j (fun y => spacetimeDerivZ μ y t α i) x =
      pderiv i (fun y => spacetimeDerivZ μ y t α j) x := by
  rw [spacetime_pd, spacetime_pd]
  ring

/-! ### Combining the cosine and sine modes -/

private def mixer (α : Fin 12) (t s p q : ℝ) : ℝ :=
  let d := vecNormSq (heatWaves (waveIdx α))
  Real.exp (d * t) * (trigD α s * p - (1 / d) * trig α s * q)

private def qForm (V : Mat 3 4) (α : Fin 12) (i j : Fin 3)
    (x : Vec 3) (t : ℝ) : ℝ :=
  let r := waveIdx α
  mixer α t (vecDot (heatWaves r) x) (A V r i j) (B V r i j)

private lemma qForm_skew (V : Mat 3 4) (α : Fin 12)
    (i j : Fin 3) (x : Vec 3) (t : ℝ) :
    qForm V α i j x t = -qForm V α j i x t := by
  simp only [qForm, mixer]
  rw [A_skew V (waveIdx α) i j, B_skew V (waveIdx α) i j]
  ring

private lemma reg_qForm (V : Vec 3 → ℝ → Mat 3 4)
    (hV : ∀ i μ, Reg a b (fun x t => V x t i μ))
    (α : Fin 12) (i j : Fin 3) :
    Reg a b (fun x t => qForm (V x t) α i j x t) := by
  let r := waveIdx α
  let d := vecNormSq (heatWaves r)
  have ha := reg_A V hV r i j
  have hb := reg_B V hV r i j
  have ht : Reg a b (fun x _ => trig α (vecDot (heatWaves r) x)) :=
    reg_trig α
  have ht' : Reg a b (fun x _ => trigD α (vecDot (heatWaves r) x)) :=
    reg_trigD α
  exact (reg_exp_time d).mul
    ((ht'.mul ha).sub (((reg_const (1 / d)).mul ht).mul hb))

private lemma mixer_pair (r : Fin 6) (μ : Fin 4) (i : Fin 3)
    (t s p q : ℝ) :
    mixer (evenIdx r) t s p q *
        (heatWaves r i * zMode μ (evenIdx r) t s) +
      mixer (oddIdx r) t s p q *
        (heatWaves r i * zMode μ (oddIdx r) t s) =
      heatWaves r i *
        (if h : μ.val < 3 then p * heatWaves r ⟨μ.val, h⟩ else q) := by
  let k := heatWaves r
  let d := vecNormSq k
  have hd : d ≠ 0 := wave_norm_ne r
  have hexp : Real.exp (d * t) * Real.exp (-d * t) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  by_cases h : μ.val < 3
  · simp only [mixer, zMode, trig, trigD, waveIdx_even, waveIdx_odd,
      ite_eq_left (even_mod r), ite_eq_right (odd_mod r), dite_eq_left h]
    calc
      _ = (Real.exp (d * t) * Real.exp (-d * t)) *
          (Real.sin s ^ 2 + Real.cos s ^ 2) *
          (k i * (p * k ⟨μ.val, h⟩)) := by
        dsimp only [d, k]
        ring
      _ = _ := by
        rw [hexp, Real.sin_sq_add_cos_sq]
        simp [k]
  · simp only [mixer, zMode, trig, trigD, waveIdx_even, waveIdx_odd,
      ite_eq_left (even_mod r), ite_eq_right (odd_mod r), dite_eq_right h]
    calc
      _ = (Real.exp (d * t) * Real.exp (-d * t)) *
          (Real.sin s ^ 2 + Real.cos s ^ 2) *
          (d * (1 / d)) * (k i * q) := by
        dsimp only [d, k]
        ring
      _ = _ := by
        rw [hexp, Real.sin_sq_add_cos_sq]
        have hi : d * (1 / d) = 1 := by
          field_simp
        rw [hi]
        simp [k]

private lemma qForm_contract (V : Mat 3 4)
    (hV : V 0 0 + V 1 1 + V 2 2 = 0)
    (j : Fin 3) (μ : Fin 4) (x : Vec 3) (t : ℝ) :
    (∑ α : Fin 12, ∑ i : Fin 3,
      qForm V α i j x t * spacetimeDerivZ μ x t α i) = V j μ := by
  rw [sum_pairs]
  refine Eq.trans ?_ (wave_decomposition V hV j μ)
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [spacetime_entry, spacetime_entry]
  simp only [qForm, waveIdx_even, waveIdx_odd, waveTerm]
  exact mixer_pair r μ i t (vecDot (heatWaves r) x)
    (A V r i j) (B V r i j)

/-! ### Divergence identities for skew potentials -/

private lemma skew_sum (M : Mat 3 3) (hM : ∀ i j, M i j = -M j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, M i j) = 0 := by
  have he : (∑ i : Fin 3, ∑ j : Fin 3, M i j) =
      -(∑ i : Fin 3, ∑ j : Fin 3, M i j) := by
    calc
      _ = ∑ i : Fin 3, ∑ j : Fin 3, -M j i := by
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => hM i j
      _ = -(∑ i : Fin 3, ∑ j : Fin 3, M j i) := by
        simp only [Finset.sum_neg_distrib]
      _ = _ := congrArg Neg.neg Finset.sum_comm
  linarith

private lemma div_skew (Q : Fin 3 → Fin 3 → Vec 3 → ℝ)
    (hQ : ∀ i j, ContDiff ℝ ∞ (Q i j))
    (hsk : ∀ i j y, Q i j y = -Q j i y) (x : Vec 3) :
    (∑ i : Fin 3, pderiv i
      (fun y => ∑ j : Fin 3, pderiv j (Q i j) y) x) = 0 := by
  have hd (i j : Fin 3) : DifferentiableAt ℝ (pderiv j (Q i j)) x :=
    (smooth_pd (hQ i j) j).differentiable (by simp) x
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, pderiv i (pderiv j (Q i j)) x := by
      exact Finset.sum_congr rfl fun i _ =>
        (pd_sum (fun j => pderiv j (Q i j)) x (hd i)).2 i
    _ = 0 := by
      apply skew_sum
      intro i j
      have he : Q i j = (fun y => -Q j i y) := funext (hsk i j)
      have he' : pderiv j (fun y => -Q j i y) =
          (fun y => -pderiv j (Q j i) y) := by
        funext y
        exact pd_neg j ((hQ j i).differentiable (by simp) y)
      rw [he, he']
      rw [pd_neg i ((smooth_pd (hQ j i) j).differentiable (by simp) x)]
      rw [pd_comm (hQ j i) i j x]

private lemma contraction_div
    (Q : Fin 12 → Fin 3 → Fin 3 → Vec 3 → ℝ)
    (Z : Vec 3 → Mat 12 3) (x : Vec 3)
    (hQ : ∀ α i j, DifferentiableAt ℝ (Q α i j) x)
    (hZ : ∀ α i, DifferentiableAt ℝ (fun y => Z y α i) x)
    (hsk : ∀ α i j, Q α i j x = -Q α j i x)
    (hsym : ∀ α i j,
      pderiv j (fun y => Z y α i) x = pderiv i (fun y => Z y α j) x) :
    (∑ j : Fin 3, pderiv j (fun y =>
      ∑ α : Fin 12, ∑ i : Fin 3, Q α i j y * Z y α i) x) =
      ∑ α : Fin 12, ∑ i : Fin 3,
        (∑ j : Fin 3, pderiv j (Q α i j) x) * Z x α i := by
  let F : Fin 12 → Fin 3 → Fin 3 → Vec 3 → ℝ :=
    fun α i j y => Q α i j y * Z y α i
  have hF (α : Fin 12) (i j : Fin 3) : DifferentiableAt ℝ (F α i j) x :=
    (hQ α i j).mul (hZ α i)
  have hsum (α : Fin 12) (j : Fin 3) :=
    pd_sum (fun i => F α i j) x (fun i => hF α i j)
  have houter (j : Fin 3) :=
    pd_sum (fun α y => ∑ i : Fin 3, F α i j y) x
      (fun α => (hsum α j).1)
  calc
    _ = ∑ j : Fin 3, ∑ α : Fin 12, ∑ i : Fin 3,
        pderiv j (F α i j) x := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact ((houter j).2 j).trans
        (Finset.sum_congr rfl fun α _ => (hsum α j).2 j)
    _ = ∑ α : Fin 12, ∑ i : Fin 3, ∑ j : Fin 3,
        pderiv j (F α i j) x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
    _ = ∑ α : Fin 12, ∑ i : Fin 3, ∑ j : Fin 3,
        (pderiv j (Q α i j) x * Z x α i +
          Q α i j x * pderiv j (fun y => Z y α i) x) := by
      refine Finset.sum_congr rfl ?_
      intro α _
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      exact pd_mul j (hQ α i j) (hZ α i)
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro α _
      have hz : (∑ i : Fin 3, ∑ j : Fin 3,
          Q α i j x * pderiv j (fun y => Z y α i) x) = 0 := by
        apply skew_sum
        intro i j
        rw [hsk α i j, hsym α i j]
        ring
      simp only [Finset.sum_add_distrib, hz, add_zero, Finset.sum_mul]

private def flux (Q : Fin 12 → Fin 3 → Fin 3 → ScalarField)
    (x : Vec 3) (t : ℝ) : Mat 12 3 :=
  fun α i => ∑ j : Fin 3, D j (Q α i j) x t

private lemma flux_reg (hab : a < b)
    (Q : Fin 12 → Fin 3 → Fin 3 → ScalarField)
    (hQ : ∀ α i j, Reg a b (Q α i j)) (α : Fin 12) (i : Fin 3) :
    Reg a b (fun x t => flux Q x t α i) := by
  exact reg_sum (fun j => D j (Q α i j))
    (fun j => (hQ α i j).spatial hab j)

private lemma flux_smooth (hab : a < b)
    (Q : Fin 12 → Fin 3 → Fin 3 → ScalarField)
    (hQ : ∀ α i j, Reg a b (Q α i j)) :
    ContDiffOn ℝ ∞ (Function.uncurry (flux Q)) (Set.univ ×ˢ Set.Icc a b) := by
  refine contDiffOn_pi.mpr fun α => contDiffOn_pi.mpr fun i => ?_
  exact (flux_reg hab Q hQ α i).1

private lemma flux_periodic (hab : a < b)
    (Q : Fin 12 → Fin 3 → Fin 3 → ScalarField)
    (hQ : ∀ α i j, Reg a b (Q α i j)) :
    ∀ t ∈ Set.Icc a b, IsPeriodic (fun x => flux Q x t) := by
  intro t ht x k
  funext α i
  exact (flux_reg hab Q hQ α i).2 t ht x k

private lemma flux_div
    (Q : Fin 12 → Fin 3 → Fin 3 → ScalarField)
    (hQ : ∀ α i j, Reg a b (Q α i j))
    (hsk : ∀ α i j x t, Q α i j x t = -Q α j i x t) :
    ∀ x : Vec 3, ∀ t ∈ Set.Icc a b,
      rowDiv (fun y => flux Q y t) x = 0 := by
  intro x t ht
  funext α
  exact div_skew (fun i j y => Q α i j y t)
    (fun i j => (hQ α i j).slice ht)
    (fun i j y => hsk α i j y t) x

private lemma flux_contract
    (Q : Fin 12 → Fin 3 → Fin 3 → ScalarField)
    (hQ : ∀ α i j, Reg a b (Q α i j))
    (hsk : ∀ α i j x t, Q α i j x t = -Q α j i x t)
    (V : Vec 3 → ℝ → Mat 3 4)
    (hrep : ∀ (j : Fin 3) (μ : Fin 4) (x : Vec 3) (t : ℝ),
      (∑ α : Fin 12, ∑ i : Fin 3,
        Q α i j x t * spacetimeDerivZ μ x t α i) = V x t j μ)
    (μ : Fin 4) (x : Vec 3) (t : ℝ) (ht : t ∈ Set.Icc a b) :
    frobInner (flux Q x t) (spacetimeDerivZ μ x t) =
      ∑ j : Fin 3, pderiv j (fun y => V y t j μ) x := by
  have hd (α : Fin 12) (i j : Fin 3) :
      DifferentiableAt ℝ (fun y => Q α i j y t) x :=
    ((hQ α i j).slice ht).differentiable (by simp) x
  have hc := contraction_div (fun α i j y => Q α i j y t)
    (fun y => spacetimeDerivZ μ y t) x hd
    (spacetime_diff μ x t)
    (fun α i j => hsk α i j x t)
    (spacetime_symm μ x t)
  calc
    _ = ∑ j : Fin 3, pderiv j (fun y =>
        ∑ α : Fin 12, ∑ i : Fin 3,
          Q α i j y t * spacetimeDerivZ μ y t α i) x := hc.symm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro j _
      have he : (fun y => ∑ α : Fin 12, ∑ i : Fin 3,
          Q α i j y t * spacetimeDerivZ μ y t α i) =
          (fun y => V y t j μ) :=
        funext fun y => hrep j μ y t
      rw [he]

/-! ### Auxiliary flux -/

theorem exists_auxiliary_flux_on
    (a b : ℝ) (hab : a < b)
    (g : Fin 4 → Vec 3 → ℝ → ℝ)
    (hsmooth : ∀ μ : Fin 4,
      ContDiffOn ℝ ∞ (Function.uncurry (g μ)) (Set.univ ×ˢ Set.Icc a b))
    (hper : ∀ μ : Fin 4, ∀ t ∈ Set.Icc a b, IsPeriodic (fun x => g μ x t))
    (hmean : ∀ μ : Fin 4, ∀ t ∈ Set.Icc a b, ∫ x in torusCube 3, g μ x t = 0) :
    ∃ H : Vec 3 → ℝ → Mat 12 3,
      ContDiffOn ℝ ∞ (Function.uncurry H) (Set.univ ×ˢ Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, IsPeriodic (fun x => H x t)) ∧
      (∀ x : Vec 3, ∀ t ∈ Set.Icc a b, rowDiv (fun y => H y t) x = 0) ∧
      (∀ μ : Fin 4, ∀ x : Vec 3, ∀ t ∈ Set.Icc a b,
        frobInner (H x t) (spacetimeDerivZ μ x t) = g μ x t) := by
  obtain ⟨V, hV, htrace, hdiv⟩ :=
    exists_potential a b hab g hsmooth hper hmean
  let Q : Fin 12 → Fin 3 → Fin 3 → ScalarField :=
    fun α i j x t => qForm (V x t) α i j x t
  have hQ (α : Fin 12) (i j : Fin 3) : Reg a b (Q α i j) :=
    reg_qForm V hV α i j
  have hsk (α : Fin 12) (i j : Fin 3) (x : Vec 3) (t : ℝ) :
      Q α i j x t = -Q α j i x t :=
    qForm_skew (V x t) α i j x t
  have hrep (j : Fin 3) (μ : Fin 4) (x : Vec 3) (t : ℝ) :
      (∑ α : Fin 12, ∑ i : Fin 3,
        Q α i j x t * spacetimeDerivZ μ x t α i) = V x t j μ :=
    qForm_contract (V x t) (htrace x t) j μ x t
  refine ⟨flux Q, flux_smooth hab Q hQ, flux_periodic hab Q hQ,
    flux_div Q hQ hsk, ?_⟩
  intro μ x t ht
  exact (flux_contract Q hQ hsk V hrep μ x t ht).trans (hdiv μ x t ht)

theorem lemma_3_auxiliary_flux_proof
    (g : Fin 4 → Vec 3 → ℝ → ℝ)
    (hsmooth : ∀ μ : Fin 4,
      ContDiffOn ℝ ∞ (Function.uncurry (g μ)) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0))
    (hper : ∀ μ : Fin 4, ∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic (fun x => g μ x t))
    (hmean : ∀ μ : Fin 4, ∀ t ∈ Set.Icc (-1 : ℝ) 0, ∫ x in torusCube 3, g μ x t = 0) :
    ∃ H : Vec 3 → ℝ → Mat 12 3,
      ContDiffOn ℝ ∞ (Function.uncurry H) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 0) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 0, IsPeriodic (fun x => H x t)) ∧
      (∀ x : Vec 3, ∀ t ∈ Set.Icc (-1 : ℝ) 0, rowDiv (fun y => H y t) x = 0) ∧
      (∀ μ : Fin 4, ∀ x : Vec 3, ∀ t ∈ Set.Icc (-1 : ℝ) 0,
        frobInner (H x t) (spacetimeDerivZ μ x t) = g μ x t) :=
  exists_auxiliary_flux_on (-1) 0 (neg_lt_zero.mpr zero_lt_one) g hsmooth hper hmean

end TorusGradFlow.Proofs
