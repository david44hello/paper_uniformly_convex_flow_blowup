-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import GradientFlowBlowup5D.Proofs.EnergyUniqueness
public import GradientFlowBlowup5D.Proofs.FourierBasis
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib

/-!
# Finite-Dimensional Fourier–Galerkin ODE Approximations on $\mathbb{T}^n \times [0, 1]$

Proves:
1. `dissipative_global_ode`: global existence on `[0, 1]` for any globally Lipschitz
   dissipative (`⟪f y, y⟫ ≤ 0`) ODE on a real Hilbert space, by finite stepping with
   Mathlib's Picard–Lindelöf theorem (`IsPicardLindelof`).
2. `galerkin_approx`: for any smooth uniformly convex density `F` with `fluxOf F 0 = 0`,
   any `L²` initial data `v₀`, and any truncation level `N : ℕ`, constructs the smooth
   Galerkin approximation `(u_N, Du_N)` on `torusCell n × [0, 1]` satisfying the exact
   energy identity, uniform `N`-independent `L²` bounds, and modewise IBP identity.
-/

@[expose] public section

open scoped ContDiff BigOperators InnerProductSpace NNReal
open MeasureTheory Set Filter Topology Metric
open GradientFlowBlowup5D.FourierBasis

namespace GradientFlowBlowup5D

namespace GalerkinODE

/-! ## 1. Global Existence for Globally Lipschitz Dissipative ODEs on `[0, 1]` -/

/-- Monotonicity of squared norm along a dissipative ODE trajectory on `[a, b]`. -/
private lemma norm_le_of_dissipative_ode
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} (hf_diss : ∀ y, ⟪f y, y⟫_ℝ ≤ 0)
    {a b : ℝ} (hab : a ≤ b) {α : ℝ → E}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt α (f (α t)) (Set.Icc a b) t) :
    ∀ t ∈ Set.Icc a b, ‖α t‖ ≤ ‖α a‖ := by
  have hnorm_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun s => ‖α s‖ ^ 2) (2 * ⟪f (α t), α t⟫_ℝ) (Set.Icc a b) t := by
    intro t ht
    have hinner := (hderiv t ht).inner ℝ (hderiv t ht)
    have heq : (fun s => ⟪α s, α s⟫_ℝ) = (fun s => ‖α s‖ ^ 2) :=
      funext fun s => real_inner_self_eq_norm_sq (α s)
    rw [heq] at hinner
    convert hinner using 1
    rw [real_inner_comm (α t) (f (α t))]
    ring
  have hcont : ContinuousOn (fun s => ‖α s‖ ^ 2) (Set.Icc a b) := fun t ht =>
    (hnorm_deriv t ht).continuousWithinAt
  have hanti : AntitoneOn (fun s => ‖α s‖ ^ 2) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hnorm_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd := (hnorm_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
      rw [hd.deriv]
      linarith [hf_diss (α t)]
  intro t ht
  have hsq : ‖α t‖ ^ 2 ≤ ‖α a‖ ^ 2 := hanti (Set.left_mem_Icc.mpr hab) ht ht.1
  nlinarith [norm_nonneg (α t), norm_nonneg (α a)]

/-- Gluing two `HasDerivWithinAt` solutions of `y' = f y` across a shared endpoint `a`. -/
private lemma glue_ode_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {t₀ a b : ℝ} (h₀ : t₀ ≤ a) (hab : a ≤ b)
    {α β : ℝ → E} (hseam : α a = β a)
    (hα : ∀ t ∈ Set.Icc t₀ a, HasDerivWithinAt α (f (α t)) (Set.Icc t₀ a) t)
    (hβ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt β (f (β t)) (Set.Icc a b) t) :
    let γ : ℝ → E := fun t => if t ≤ a then α t else β t
    γ t₀ = α t₀ ∧ γ b = β b ∧
      ∀ t ∈ Set.Icc t₀ b, HasDerivWithinAt γ (f (γ t)) (Set.Icc t₀ b) t := by
  intro γ
  have hγ_left : Set.EqOn γ α (Set.Icc t₀ a) := fun t ht => by
    simp [γ, ht.2]
  have hγ_right : Set.EqOn γ β (Set.Icc a b) := fun t ht => by
    dsimp [γ]
    by_cases hta : t ≤ a
    · have hteq : t = a := le_antisymm hta ht.1
      rw [if_pos hta, hteq, hseam]
    · rw [if_neg hta]
  have hγ0 : γ t₀ = α t₀ := hγ_left (Set.left_mem_Icc.mpr h₀)
  have hγb : γ b = β b := hγ_right (Set.right_mem_Icc.mpr hab)
  refine ⟨hγ0, hγb, fun t ht => ?_⟩
  have hunion : Set.Icc t₀ b = Set.Icc t₀ a ∪ Set.Icc a b := (Set.Icc_union_Icc_eq_Icc h₀ hab).symm
  rw [hunion]
  rcases lt_trichotomy t a with hlt | hta | hgt
  · have ht1 : t ∈ Set.Icc t₀ a := ⟨ht.1, hlt.le⟩
    have hd1 : HasDerivWithinAt γ (f (γ t)) (Set.Icc t₀ a) t := by
      rw [hγ_left ht1]
      exact (hα t ht1).congr hγ_left (hγ_left ht1)
    have hnhds : Set.Icc t₀ a ∈ 𝓝[Set.Icc t₀ a ∪ Set.Icc a b] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio a, Iio_mem_nhds hlt, ?_⟩
      rintro s ⟨hs_lt, hs_u⟩
      rcases hs_u with h1 | h2
      · exact h1
      · exact absurd h2.1 (not_le.mpr hs_lt)
    exact hd1.mono_of_mem_nhdsWithin hnhds
  · subst hta
    have ht1 : t ∈ Set.Icc t₀ t := Set.right_mem_Icc.mpr h₀
    have ht2 : t ∈ Set.Icc t b := Set.left_mem_Icc.mpr hab
    have hd1 : HasDerivWithinAt γ (f (γ t)) (Set.Icc t₀ t) t := by
      rw [hγ_left ht1]
      exact (hα t ht1).congr hγ_left (hγ_left ht1)
    have hd2 : HasDerivWithinAt γ (f (γ t)) (Set.Icc t b) t := by
      rw [hγ_right ht2]
      exact (hβ t ht2).congr hγ_right (hγ_right ht2)
    exact hd1.union hd2
  · have ht2 : t ∈ Set.Icc a b := ⟨hgt.le, ht.2⟩
    have hd2 : HasDerivWithinAt γ (f (γ t)) (Set.Icc a b) t := by
      rw [hγ_right ht2]
      exact (hβ t ht2).congr hγ_right (hγ_right ht2)
    have hnhds : Set.Icc a b ∈ 𝓝[Set.Icc t₀ a ∪ Set.Icc a b] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Ioi a, Ioi_mem_nhds hgt, ?_⟩
      rintro s ⟨hs_gt, hs_u⟩
      rcases hs_u with h1 | h2
      · exact absurd h1.2 (not_le.mpr hs_gt)
      · exact h2
    exact hd2.mono_of_mem_nhdsWithin hnhds

/-- **Global existence on `[0, 1]`** for a globally Lipschitz dissipative autonomous ODE
`y' = f y` in a complete real inner product space. -/
theorem dissipative_global_ode
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : ℝ≥0} (hf_lip : LipschitzWith K f)
    (hf_diss : ∀ y, ⟪f y, y⟫_ℝ ≤ 0) (y₀ : E) :
    ∃ c : ℝ → E, c 0 = y₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt c (f (c t)) (Set.Icc (0 : ℝ) 1) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖c t‖ ≤ ‖y₀‖) := by
  let R : ℝ := ‖y₀‖ + 1
  let M : ℝ := ‖f 0‖ + (K : ℝ) * R + 1
  have hM_pos : 0 < M := by dsimp [M, R]; positivity
  let Mnn : ℝ≥0 := ⟨M, hM_pos.le⟩
  have hnorm_on_R : ∀ y : E, ‖y‖ ≤ R → ‖f y‖ ≤ M := by
    intro y hy
    have hlip : ‖f y - f 0‖ ≤ (K : ℝ) * ‖y - 0‖ := by
      simpa [dist_eq_norm] using hf_lip.dist_le_mul y 0
    have htri : ‖f y‖ ≤ ‖f 0‖ + ‖f y - f 0‖ := by
      calc ‖f y‖ = ‖f 0 + (f y - f 0)‖ := by abel_nf
        _ ≤ ‖f 0‖ + ‖f y - f 0‖ := norm_add_le _ _
    simp only [sub_zero] at hlip
    have hmul : (K : ℝ) * ‖y‖ ≤ (K : ℝ) * R := mul_le_mul_of_nonneg_left hy K.coe_nonneg
    dsimp [M]; linarith
  let S : ℕ := Nat.ceil M + 1
  have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
  have hstep_le : M * (1 / (S : ℝ)) ≤ 1 := by
    have hM_le : M ≤ (S : ℝ) := by
      dsimp [S]; push_cast
      linarith [Nat.le_ceil M]
    rw [mul_one_div, div_le_one hS_pos]
    exact hM_le
  -- Induct on k ≤ S to build a solution on [0, k / S]
  have hbuild : ∀ k : ℕ, ∃ α : ℝ → E, α 0 = y₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (S : ℝ)),
        HasDerivWithinAt α (f (α t)) (Set.Icc (0 : ℝ) ((k : ℝ) / (S : ℝ))) t) ∧
      ‖α ((k : ℝ) / (S : ℝ))‖ ≤ ‖y₀‖ := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => y₀, rfl, ?_, le_rfl⟩
      intro t ht
      simp only [Nat.cast_zero, zero_div, Set.Icc_self, Set.mem_singleton_iff] at ht ⊢
      subst ht
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.diff_self, nhdsWithin_empty]
      exact tendsto_bot
    | succ k ih =>
      obtain ⟨α, hα0, hα_deriv, hα_norm⟩ := ih
      set a : ℝ := (k : ℝ) / (S : ℝ)
      set b : ℝ := ((k + 1 : ℕ) : ℝ) / (S : ℝ)
      have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hS_pos.le
      have hab : a ≤ b := by
        dsimp [a, b]
        apply div_le_div_of_nonneg_right _ hS_pos.le
        push_cast; linarith
      have hba : b - a = 1 / (S : ℝ) := by
        dsimp [a, b]; push_cast; ring
      -- Apply Picard-Lindelöf on [a, b] starting from α a
      have hPL : IsPicardLindelof (fun _ : ℝ => f) ⟨a, Set.left_mem_Icc.mpr hab⟩
          (α a) 1 0 Mnn K := by
        refine
          { lipschitzOnWith := fun _ _ => hf_lip.lipschitzOnWith
            continuousOn := fun _ _ => continuousOn_const
            norm_le := fun _ _ y hy => by
              have hyR : ‖y‖ ≤ R := by
                have hdist : ‖y - α a‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
                have htri : ‖y‖ ≤ ‖α a‖ + ‖y - α a‖ := by
                  calc ‖y‖ = ‖α a + (y - α a)‖ := by abel_nf
                    _ ≤ ‖α a‖ + ‖y - α a‖ := norm_add_le _ _
                dsimp [R]; linarith
              exact hnorm_on_R y hyR
            mul_max_le := by
              change M * max (b - a) (a - a) ≤ (1 : ℝ) - 0
              rw [sub_self, sub_zero, max_eq_left (sub_nonneg.mpr hab), hba]
              exact hstep_le }
      obtain ⟨β, hβa, hβ_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      have hβb_norm : ‖β b‖ ≤ ‖y₀‖ := by
        have h1 := norm_le_of_dissipative_ode hf_diss hab hβ_deriv b (Set.right_mem_Icc.mpr hab)
        rw [hβa] at h1
        exact h1.trans hα_norm
      have hglue := glue_ode_interval ha0 hab hβa.symm hα_deriv hβ_deriv
      refine ⟨fun t => if t ≤ a then α t else β t, ?_, hglue.2.2, ?_⟩
      · rw [hglue.1, hα0]
      · rw [hglue.2.1]; exact hβb_norm
  obtain ⟨c, hc0, hc_deriv, _⟩ := hbuild S
  have hSS : ((S : ℝ) / (S : ℝ)) = 1 := div_self hS_pos.ne'
  rw [hSS] at hc_deriv
  refine ⟨c, hc0, hc_deriv, fun t ht => ?_⟩
  have h := norm_le_of_dissipative_ode hf_diss zero_le_one hc_deriv t ht
  rwa [hc0] at h

/-! ## 2. Galerkin Approximation System on `basisUpTo n N` -/

/-- Finite mode index `Fin m × { β : BasisIdx n // β ∈ basisUpTo n N }`. -/
abbrev GalIdx (m n N : ℕ) := Fin m × { β : BasisIdx n // β ∈ basisUpTo n N }

/-- Galerkin coefficient space `EuclideanSpace ℝ (GalIdx m n N)`. -/
abbrev GalSpace (m n N : ℕ) := EuclideanSpace ℝ (GalIdx m n N)

/-- Reconstructed Galerkin spatial field `u_N(x) ∈ ℝ^m`. -/
noncomputable def galU {m n N : ℕ} (c : GalSpace m n N) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun a => ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N }, c (a, β) * psi n β.1 x

/-- Reconstructed Galerkin spatial gradient `Du_N(x) ∈ ℝ^{m × n}`. -/
noncomputable def galDU {m n N : ℕ} (c : GalSpace m n N) (x : Fin n → ℝ) : Mat m n :=
  fun a j => ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N }, c (a, β) * partialX (psi n β.1) j x

/-- Galerkin ODE right-hand side `G_N(c)_{a, β} = - ∫_{T^n} ∑_j (DF(Du_N))_{a,j} ∂_j ψ_β`. -/
noncomputable def galRHS {m n N : ℕ} (F : Mat m n → ℝ) (c : GalSpace m n N) : GalSpace m n N :=
  (WithLp.equiv 2 (GalIdx m n N → ℝ)).symm fun p =>
    - ∑ j : Fin n, ∫ x in torusCell n, fluxOf F (galDU c x) p.1 j * partialX (psi n p.2.1) j x

lemma galU_contDiff {m n N : ℕ} (c : GalSpace m n N) : ContDiff ℝ ∞ (galU c) := by
  rw [contDiff_pi]
  intro a
  exact ContDiff.sum fun β _ => contDiff_const.mul (psi_contDiff n β.1)

lemma galU_periodic {m n N : ℕ} (c : GalSpace m n N) : IsPeriodic2Pi n (galU c) := by
  intro x k
  funext a
  unfold galU
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [psi_periodic n β.1 x k]

lemma galDU_periodic {m n N : ℕ} (c : GalSpace m n N) : IsPeriodic2Pi n (galDU c) := by
  intro x k
  funext a j
  unfold galDU
  refine Finset.sum_congr rfl fun β _ => ?_
  simp_rw [partialX_psi, psi_periodic n (flipIdx β.1) x k]

lemma spatialGradAt_galU {m n N : ℕ} (c : GalSpace m n N) (x : Fin n → ℝ) :
    spatialGradAt (galU c) x = galDU c x := by
  funext a j
  unfold spatialGradAt galU galDU partialX
  have hfd : HasFDerivAt (fun y => ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N }, c (a, β) * psi n β.1 y)
      (∑ β : { β : BasisIdx n // β ∈ basisUpTo n N }, c (a, β) • fderiv ℝ (psi n β.1) x) x :=
    HasFDerivAt.fun_sum fun β _ => ((psi_contDiff n β.1).differentiable (by decide) x).hasFDerivAt.const_mul _
  rw [hfd.fderiv]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ))) _ _

lemma galU_l2_norm_sq {m n N : ℕ} (c : GalSpace m n N) :
    ∫ x in torusCell n, vecNormSq (galU c x) = ‖c‖ ^ 2 := by
  have hcont : ∀ a : Fin m, ∀ β₁ β₂ : { β : BasisIdx n // β ∈ basisUpTo n N },
      IntegrableOn (fun x => (c (a, β₁) * psi n β₁.1 x) * (c (a, β₂) * psi n β₂.1 x))
        (torusCell n) volume := fun a β₁ β₂ => by
    exact ((psi_memLp n β₁.1).const_mul _).integrable_mul ((psi_memLp n β₂.1).const_mul _)
  have hcomp : ∀ a : Fin m,
      ∫ x in torusCell n, galU c x a * galU c x a =
        ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N }, c (a, β) ^ 2 := by
    intro a
    have hexp : ∀ x, galU c x a * galU c x a =
        ∑ β₁ : { β : BasisIdx n // β ∈ basisUpTo n N },
          ∑ β₂ : { β : BasisIdx n // β ∈ basisUpTo n N },
            (c (a, β₁) * psi n β₁.1 x) * (c (a, β₂) * psi n β₂.1 x) := fun x => by
      unfold galU
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β₁ _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun β₁ _ => integrable_finsetSum _ fun β₂ _ => hcont a β₁ β₂]
    refine Finset.sum_congr rfl fun β₁ _ => ?_
    rw [integral_finsetSum _ fun β₂ _ => hcont a β₁ β₂]
    have hterm : ∀ β₂ : { β : BasisIdx n // β ∈ basisUpTo n N },
        ∫ x in torusCell n, (c (a, β₁) * psi n β₁.1 x) * (c (a, β₂) * psi n β₂.1 x) =
        if β₁ = β₂ then c (a, β₁) ^ 2 else 0 := fun β₂ => by
      have hpull : (fun x => (c (a, β₁) * psi n β₁.1 x) * (c (a, β₂) * psi n β₂.1 x)) =
          (fun x => (c (a, β₁) * c (a, β₂)) * (psi n β₁.1 x * psi n β₂.1 x)) := by
        funext x; ring
      rw [hpull, integral_const_mul, psi_orthonormal_integral]
      by_cases h : β₁ = β₂
      · subst h; simp [sq]
      · have hval : β₁.1 ≠ β₂.1 := fun hv => h (Subtype.ext hv)
        simp [h, hval]
    simp_rw [hterm]
    simp
  have hsum_int : ∀ a : Fin m, IntegrableOn (fun x => galU c x a * galU c x a) (torusCell n) volume := by
    intro a
    have hmem : MemLp (fun x => galU c x a) 2 (volume.restrict (torusCell n)) :=
      memLp_finsetSum _ fun β _ => (psi_memLp n β.1).const_mul _
    exact hmem.integrable_mul hmem
  unfold vecNormSq vecInner
  rw [integral_finsetSum _ fun a _ => hsum_int a]
  simp_rw [hcomp]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun β _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma galU_coeff {m n N : ℕ} (c : GalSpace m n N) (a : Fin m)
    (β : { β : BasisIdx n // β ∈ basisUpTo n N }) :
    ∫ x in torusCell n, galU c x a * psi n β.1 x = c (a, β) := by
  unfold galU
  have hexp : ∀ x, (∑ γ : { γ : BasisIdx n // γ ∈ basisUpTo n N }, c (a, γ) * psi n γ.1 x) * psi n β.1 x =
      ∑ γ : { γ : BasisIdx n // γ ∈ basisUpTo n N }, c (a, γ) * (psi n γ.1 x * psi n β.1 x) := fun x => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun γ _ => ((psi_memLp n γ.1).integrable_mul (psi_memLp n β.1)).const_mul _]
  have hterm : ∀ γ : { γ : BasisIdx n // γ ∈ basisUpTo n N },
      ∫ x in torusCell n, c (a, γ) * (psi n γ.1 x * psi n β.1 x) =
      if γ = β then c (a, β) else 0 := fun γ => by
    rw [integral_const_mul, psi_orthonormal_integral]
    by_cases h : γ = β
    · subst h; simp
    · have hval : γ.1 ≠ β.1 := fun hv => h (Subtype.ext hv)
      simp [h, hval]
  simp_rw [hterm]
  simp

private lemma partialX_psi_bound (n N : ℕ) (β : { β : BasisIdx n // β ∈ basisUpTo n N })
    (j : Fin n) (x : Fin n → ℝ) :
    |partialX (psi n β.1) j x| ≤ (N : ℝ) * (Real.sqrt 2 * normConst n) := by
  rw [partialX_psi, abs_mul]
  have hfreq : |freqCoeff β.1 j| ≤ (N : ℝ) := by
    have hle : maxFreq β.1 ≤ N := (mem_basisUpTo_iff β.1).mp β.2
    cases hβ : β.1 with
    | zero => simp [freqCoeff]
    | cos k hk =>
      simp only [freqCoeff, abs_neg]
      have h1 : (k j).natAbs ≤ maxFreq (.cos k hk) :=
        Finset.le_sup (f := fun i : Fin n => (k i).natAbs) (Finset.mem_univ j)
      have h2 : (k j).natAbs ≤ N := h1.trans (hβ ▸ hle)
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast h2
    | sin k hk =>
      simp only [freqCoeff]
      have h1 : (k j).natAbs ≤ maxFreq (.sin k hk) :=
        Finset.le_sup (f := fun i : Fin n => (k i).natAbs) (Finset.mem_univ j)
      have h2 : (k j).natAbs ≤ N := h1.trans (hβ ▸ hle)
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast h2
  exact mul_le_mul hfreq (psi_bound n (flipIdx β.1) x) (abs_nonneg _) (Nat.cast_nonneg N)

private lemma galDU_diff_pointwise_bound {m n N : ℕ} (c₁ c₂ : GalSpace m n N) (x : Fin n → ℝ) :
    frobNormSq (galDU c₁ x - galDU c₂ x) ≤
      (n : ℝ) * (Fintype.card { β : BasisIdx n // β ∈ basisUpTo n N } : ℝ) *
        ((N : ℝ) * (Real.sqrt 2 * normConst n)) ^ 2 * ‖c₁ - c₂‖ ^ 2 := by
  set B : ℝ := (N : ℝ) * (Real.sqrt 2 * normConst n)
  have hB : 0 ≤ B := by dsimp [B]; unfold normConst; positivity
  set cardβ : ℕ := Fintype.card { β : BasisIdx n // β ∈ basisUpTo n N }
  have h_entry : ∀ a : Fin m, ∀ j : Fin n,
      (galDU c₁ x a j - galDU c₂ x a j) ^ 2 ≤
        (cardβ : ℝ) * B ^ 2 * ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N }, (c₁ (a, β) - c₂ (a, β)) ^ 2 := by
    intro a j
    have hdiff : galDU c₁ x a j - galDU c₂ x a j =
        ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N }, (c₁ (a, β) - c₂ (a, β)) * partialX (psi n β.1) j x := by
      unfold galDU
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [hdiff]
    have hcs : (∑ β : { β : BasisIdx n // β ∈ basisUpTo n N },
        (c₁ (a, β) - c₂ (a, β)) * partialX (psi n β.1) j x) ^ 2 ≤
        (∑ β : { β : BasisIdx n // β ∈ basisUpTo n N }, (c₁ (a, β) - c₂ (a, β)) ^ 2) *
        (∑ β : { β : BasisIdx n // β ∈ basisUpTo n N }, (partialX (psi n β.1) j x) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hbd2 : ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N }, (partialX (psi n β.1) j x) ^ 2 ≤
        (cardβ : ℝ) * B ^ 2 := by
      calc ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N }, (partialX (psi n β.1) j x) ^ 2
          ≤ ∑ _β : { β : BasisIdx n // β ∈ basisUpTo n N }, B ^ 2 := by
            refine Finset.sum_le_sum fun β _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (partialX_psi_bound n N β j x) 2
        _ = (cardβ : ℝ) * B ^ 2 := by simp [cardβ]
    calc (∑ β : { β : BasisIdx n // β ∈ basisUpTo n N },
          (c₁ (a, β) - c₂ (a, β)) * partialX (psi n β.1) j x) ^ 2
        ≤ (∑ β, (c₁ (a, β) - c₂ (a, β)) ^ 2) * ((cardβ : ℝ) * B ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_left hbd2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = (cardβ : ℝ) * B ^ 2 * ∑ β, (c₁ (a, β) - c₂ (a, β)) ^ 2 := by ring
  unfold frobNormSq frobInner
  calc ∑ a : Fin m, ∑ j : Fin n, (galDU c₁ x a j - galDU c₂ x a j) * (galDU c₁ x a j - galDU c₂ x a j)
      = ∑ a : Fin m, ∑ j : Fin n, (galDU c₁ x a j - galDU c₂ x a j) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => (sq _).symm
    _ ≤ ∑ a : Fin m, ∑ _j : Fin n,
          (cardβ : ℝ) * B ^ 2 * ∑ β, (c₁ (a, β) - c₂ (a, β)) ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => h_entry a j
    _ = (n : ℝ) * (cardβ : ℝ) * B ^ 2 *
          ∑ a : Fin m, ∑ β, (c₁ (a, β) - c₂ (a, β)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ = (n : ℝ) * (cardβ : ℝ) * B ^ 2 * ‖c₁ - c₂‖ ^ 2 := by
        congr 1
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun β _ => ?_
        change (c₁ (a, β) - c₂ (a, β)) ^ 2 = ‖(c₁ - c₂) (a, β)‖ ^ 2
        simp [Real.norm_eq_abs, sq_abs]

lemma galRHS_lipschitz {m n N : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam) :
    ∃ K : ℝ≥0, LipschitzWith K (galRHS (m := m) (n := n) (N := N) F) := by
  set B : ℝ := (N : ℝ) * (Real.sqrt 2 * normConst n)
  have hB : 0 ≤ B := by dsimp [B]; unfold normConst; positivity
  set cardβ : ℕ := Fintype.card { β : BasisIdx n // β ∈ basisUpTo n N }
  have hLam_nn : 0 ≤ Lam := le_trans hF.1.le hF.2.1
  set Cdu : ℝ := (n : ℝ) * (cardβ : ℝ) * B ^ 2
  have hCdu : 0 ≤ Cdu := by dsimp [Cdu]; positivity
  set Ksq : ℝ := ((m : ℝ) * (cardβ : ℝ)) * (volCell n * (n : ℝ) * B * Lam) ^ 2 * Cdu
  have hKsq : 0 ≤ Ksq := by dsimp [Ksq]; have := (volCell_pos n).le; positivity
  set Kreal : ℝ := Real.sqrt Ksq + 1
  have hK_pos : 0 ≤ Kreal := by dsimp [Kreal]; positivity
  refine ⟨⟨Kreal, hK_pos⟩, LipschitzWith.of_dist_le_mul fun c₁ c₂ => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  suffices hsq : ‖galRHS F c₁ - galRHS F c₂‖ ^ 2 ≤ Kreal ^ 2 * ‖c₁ - c₂‖ ^ 2 by
    change ‖galRHS F c₁ - galRHS F c₂‖ ≤ Kreal * ‖c₁ - c₂‖
    have hnn1 : 0 ≤ ‖galRHS F c₁ - galRHS F c₂‖ := norm_nonneg _
    have hnn2 : 0 ≤ Kreal * ‖c₁ - c₂‖ := mul_nonneg hK_pos (norm_nonneg _)
    nlinarith [mul_pow Kreal ‖c₁ - c₂‖ 2]
  have hflux_cont : ∀ c : GalSpace m n N, Continuous (fun x => fluxOf F (galDU c x)) := fun c => by
    have hdu : Continuous (galDU c) :=
      continuous_pi fun a => continuous_pi fun j =>
        continuous_finsetSum _ fun β _ => continuous_const.mul (by
          have heq : partialX (psi n β.1) j = fun x => freqCoeff β.1 j * psi n (flipIdx β.1) x :=
            funext (partialX_psi n β.1 j)
          rw [heq]
          exact continuous_const.mul (psi_contDiff n (flipIdx β.1)).continuous)
    have hf : Continuous (fluxOf F) :=
      continuous_pi fun a => continuous_pi fun j =>
        (hF.2.2.1.continuous_fderiv (by decide)).clm_apply continuous_const
    exact hf.comp hdu
  have hcompact : IsCompact (closure (torusCell n)) := by
    have hsub : torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
      fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))
  have hint : ∀ (c : GalSpace m n N) (a : Fin m) (j : Fin n)
      (β : { β : BasisIdx n // β ∈ basisUpTo n N }),
      IntegrableOn (fun x => fluxOf F (galDU c x) a j * partialX (psi n β.1) j x)
        (torusCell n) volume := fun c a j β => by
    have hc : Continuous (fun x => fluxOf F (galDU c x) a j * partialX (psi n β.1) j x) := by
      have h1 : Continuous (fun x => fluxOf F (galDU c x) a j) :=
        (continuous_apply j).comp ((continuous_apply a).comp (hflux_cont c))
      have h2 : Continuous (partialX (psi n β.1) j) := by
        have heq : partialX (psi n β.1) j = fun x => freqCoeff β.1 j * psi n (flipIdx β.1) x :=
          funext (partialX_psi n β.1 j)
        rw [heq]
        exact continuous_const.mul (psi_contDiff n (flipIdx β.1)).continuous
      exact h1.mul h2
    exact (hc.continuousOn.integrableOn_compact hcompact).mono_set subset_closure
  -- Uniform pointwise bound on every entry of `fluxOf F (galDU c₁ x) - fluxOf F (galDU c₂ x)`
  have hentry_bd : ∀ (x : Fin n → ℝ) (a : Fin m) (j : Fin n),
      |fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j| ≤
        Lam * Real.sqrt Cdu * ‖c₁ - c₂‖ := by
    intro x a j
    have hfl := (flux_monotone_and_lipschitz hF (galDU c₁ x) (galDU c₂ x)).2
    have hdu := galDU_diff_pointwise_bound c₁ c₂ x
    have hsingle : (fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j) ^ 2 ≤
        frobNormSq (fluxOf F (galDU c₁ x) - fluxOf F (galDU c₂ x)) := by
      unfold frobNormSq frobInner
      have hrow : (fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j) ^ 2 ≤
          ∑ k : Fin n, (fluxOf F (galDU c₁ x) a k - fluxOf F (galDU c₂ x) a k) *
            (fluxOf F (galDU c₁ x) a k - fluxOf F (galDU c₂ x) a k) := by
        rw [sq]
        exact Finset.single_le_sum (f := fun k =>
            (fluxOf F (galDU c₁ x) a k - fluxOf F (galDU c₂ x) a k) *
            (fluxOf F (galDU c₁ x) a k - fluxOf F (galDU c₂ x) a k))
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
      have hmat : (∑ k : Fin n, (fluxOf F (galDU c₁ x) a k - fluxOf F (galDU c₂ x) a k) *
          (fluxOf F (galDU c₁ x) a k - fluxOf F (galDU c₂ x) a k)) ≤
          ∑ b : Fin m, ∑ k : Fin n, (fluxOf F (galDU c₁ x) b k - fluxOf F (galDU c₂ x) b k) *
            (fluxOf F (galDU c₁ x) b k - fluxOf F (galDU c₂ x) b k) :=
        Finset.single_le_sum (f := fun b => ∑ k : Fin n,
            (fluxOf F (galDU c₁ x) b k - fluxOf F (galDU c₂ x) b k) *
            (fluxOf F (galDU c₁ x) b k - fluxOf F (galDU c₂ x) b k))
          (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
      exact hrow.trans hmat
    have hsq_le : (fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j) ^ 2 ≤
        (Lam * Real.sqrt Cdu * ‖c₁ - c₂‖) ^ 2 := by
      calc (fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j) ^ 2
          ≤ Lam ^ 2 * frobNormSq (galDU c₁ x - galDU c₂ x) := hsingle.trans hfl
        _ ≤ Lam ^ 2 * (Cdu * ‖c₁ - c₂‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdu (sq_nonneg Lam)
        _ = (Lam * Real.sqrt Cdu * ‖c₁ - c₂‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hCdu]; ring
    nlinarith [abs_nonneg (fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j),
      sq_abs (fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j),
      show 0 ≤ Lam * Real.sqrt Cdu * ‖c₁ - c₂‖ by positivity]
  have hcoord : ∀ (a : Fin m) (β : { β : BasisIdx n // β ∈ basisUpTo n N }),
      |(galRHS F c₁ - galRHS F c₂) (a, β)| ≤
        volCell n * (n : ℝ) * B * Lam * Real.sqrt Cdu * ‖c₁ - c₂‖ := by
    intro a β
    have hdiff_eq : (galRHS F c₁ - galRHS F c₂) (a, β) =
        - ∑ j : Fin n, ∫ x in torusCell n,
            (fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j) * partialX (psi n β.1) j x := by
      change (- ∑ j : Fin n, ∫ x in torusCell n, fluxOf F (galDU c₁ x) a j * partialX (psi n β.1) j x) -
          (- ∑ j : Fin n, ∫ x in torusCell n, fluxOf F (galDU c₂ x) a j * partialX (psi n β.1) j x) = _
      have h1 : ∀ u v : ℝ, (-u) - (-v) = -(u - v) := fun u v => by ring
      rw [h1, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_sub (hint c₁ a j β) (hint c₂ a j β)]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hdiff_eq, abs_neg]
    calc |∑ j : Fin n, ∫ x in torusCell n,
            (fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j) * partialX (psi n β.1) j x|
        ≤ ∑ j : Fin n, |∫ x in torusCell n,
            (fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j) * partialX (psi n β.1) j x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, volCell n * (Lam * Real.sqrt Cdu * ‖c₁ - c₂‖ * B) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc |∫ x in torusCell n,
                (fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j) * partialX (psi n β.1) j x|
              ≤ ∫ x in torusCell n,
                |(fluxOf F (galDU c₁ x) a j - fluxOf F (galDU c₂ x) a j) * partialX (psi n β.1) j x| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _x in torusCell n, (Lam * Real.sqrt Cdu * ‖c₁ - c₂‖ * B) := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                  (integrableOn_const (hs := (torusCell_volume_lt_top n).ne)) ?_
                filter_upwards with x
                rw [abs_mul]
                exact mul_le_mul (hentry_bd x a j) (partialX_psi_bound n N β j x)
                  (abs_nonneg _) (by positivity)
            _ = volCell n * (Lam * Real.sqrt Cdu * ‖c₁ - c₂‖ * B) := by
                rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, torusCell_volume_real]
      _ = volCell n * (n : ℝ) * B * Lam * Real.sqrt Cdu * ‖c₁ - c₂‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  calc ∑ a : Fin m, ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N },
        ‖(galRHS F c₁ - galRHS F c₂) (a, β)‖ ^ 2
      ≤ ∑ _a : Fin m, ∑ _β : { β : BasisIdx n // β ∈ basisUpTo n N },
          (volCell n * (n : ℝ) * B * Lam * Real.sqrt Cdu * ‖c₁ - c₂‖) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun β _ => ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord a β) 2
    _ = Ksq * ‖c₁ - c₂‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Ksq, cardβ]
        have hsq : (volCell n * (n : ℝ) * B * Lam * Real.sqrt Cdu * ‖c₁ - c₂‖) ^ 2 =
            (volCell n * (n : ℝ) * B * Lam) ^ 2 * Cdu * ‖c₁ - c₂‖ ^ 2 := by
          have h1 : (volCell n * (n : ℝ) * B * Lam * Real.sqrt Cdu * ‖c₁ - c₂‖) ^ 2 =
              (volCell n * (n : ℝ) * B * Lam) ^ 2 * (Real.sqrt Cdu) ^ 2 * ‖c₁ - c₂‖ ^ 2 := by ring
          rw [h1, Real.sq_sqrt hCdu]
        rw [hsq]
        ring
    _ ≤ Kreal ^ 2 * ‖c₁ - c₂‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : Ksq ≤ Kreal ^ 2 := by
          dsimp [Kreal]
          nlinarith [Real.sq_sqrt hKsq, Real.sqrt_nonneg Ksq]
        exact h1

lemma galRHS_inner_self {m n N : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam) (c : GalSpace m n N) :
    ⟪galRHS F c, c⟫_ℝ =
      - ∫ x in torusCell n, frobInner (fluxOf F (galDU c x)) (galDU c x) := by
  have hflux_cont : Continuous (fun x => fluxOf F (galDU c x)) := by
    have hdu : Continuous (galDU c) :=
      continuous_pi fun a => continuous_pi fun j =>
        continuous_finsetSum _ fun β _ => continuous_const.mul (by
          have heq : partialX (psi n β.1) j = fun x => freqCoeff β.1 j * psi n (flipIdx β.1) x :=
            funext (partialX_psi n β.1 j)
          rw [heq]
          exact continuous_const.mul (psi_contDiff n (flipIdx β.1)).continuous)
    have hf : Continuous (fluxOf F) :=
      continuous_pi fun a => continuous_pi fun j =>
        (hF.2.2.1.continuous_fderiv (by decide)).clm_apply continuous_const
    exact hf.comp hdu
  have hcompact : IsCompact (closure (torusCell n)) := by
    have hsub : torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
      fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))
  have hint : ∀ (a : Fin m) (j : Fin n) (β : { β : BasisIdx n // β ∈ basisUpTo n N }),
      IntegrableOn (fun x => c (a, β) * (fluxOf F (galDU c x) a j * partialX (psi n β.1) j x))
        (torusCell n) volume := fun a j β => by
    have hc : Continuous (fun x => c (a, β) * (fluxOf F (galDU c x) a j * partialX (psi n β.1) j x)) := by
      have h1 : Continuous (fun x => fluxOf F (galDU c x) a j) :=
        (continuous_apply j).comp ((continuous_apply a).comp hflux_cont)
      have h2 : Continuous (partialX (psi n β.1) j) := by
        have heq : partialX (psi n β.1) j = fun x => freqCoeff β.1 j * psi n (flipIdx β.1) x :=
          funext (partialX_psi n β.1 j)
        rw [heq]
        exact continuous_const.mul (psi_contDiff n (flipIdx β.1)).continuous
      exact continuous_const.mul (h1.mul h2)
    exact (hc.continuousOn.integrableOn_compact hcompact).mono_set subset_closure
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  change ∑ a : Fin m, ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N },
      c (a, β) * -∑ j : Fin n, ∫ x in torusCell n, fluxOf F (galDU c x) a j * partialX (psi n β.1) j x = _
  calc ∑ a : Fin m, ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N },
        c (a, β) * -∑ j : Fin n, ∫ x in torusCell n, fluxOf F (galDU c x) a j * partialX (psi n β.1) j x
      = - ∑ a : Fin m, ∑ j : Fin n, ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N },
          ∫ x in torusCell n, c (a, β) * (fluxOf F (galDU c x) a j * partialX (psi n β.1) j x) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, ← integral_const_mul]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
    _ = - ∑ a : Fin m, ∑ j : Fin n, ∫ x in torusCell n,
          fluxOf F (galDU c x) a j * galDU c x a j := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_finsetSum _ fun β _ => hint a j β]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N },
            c (a, β) * (fluxOf F (galDU c x) a j * partialX (psi n β.1) j x) =
          fluxOf F (galDU c x) a j * galDU c x a j
        unfold galDU
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
    _ = - ∫ x in torusCell n, frobInner (fluxOf F (galDU c x)) (galDU c x) := by
        congr 1
        unfold frobInner
        have hint_aj : ∀ (a : Fin m) (j : Fin n),
            IntegrableOn (fun x => fluxOf F (galDU c x) a j * galDU c x a j) (torusCell n) volume := by
          intro a j
          have heq : (fun x => fluxOf F (galDU c x) a j * galDU c x a j) =
              fun x => ∑ β : { β : BasisIdx n // β ∈ basisUpTo n N },
                c (a, β) * (fluxOf F (galDU c x) a j * partialX (psi n β.1) j x) := by
            funext x; unfold galDU; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
          rw [heq]
          exact integrable_finsetSum _ fun β _ => hint a j β
        have hstep1 : ∀ a : Fin m,
            (∑ j : Fin n, ∫ x in torusCell n, fluxOf F (galDU c x) a j * galDU c x a j) =
            ∫ x in torusCell n, ∑ j : Fin n, fluxOf F (galDU c x) a j * galDU c x a j := fun a =>
          (integral_finsetSum Finset.univ fun j _ => hint_aj a j).symm
        simp_rw [hstep1]
        exact (integral_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun j _ => hint_aj a j).symm

lemma galRHS_dissipative {m n N : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam) (hF0 : fluxOf F 0 = 0)
    (c : GalSpace m n N) :
    ⟪galRHS F c, c⟫_ℝ ≤ 0 := by
  rw [galRHS_inner_self hF c]
  have hnonneg : 0 ≤ ∫ x in torusCell n, frobInner (fluxOf F (galDU c x)) (galDU c x) := by
    refine integral_nonneg fun x => ?_
    have hmon := (flux_monotone_and_lipschitz hF (galDU c x) 0).1
    rw [hF0, sub_zero, sub_zero] at hmon
    have hfn : 0 ≤ frobNormSq (galDU c x) := by
      unfold frobNormSq frobInner
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact (mul_nonneg hF.1.le hfn).trans hmon
  linarith

/-- **Galerkin Approximation Theorem on `torusCell n × [0, 1]`**:
Given a smooth uniformly convex density `F` with `fluxOf F 0 = 0`, `L²` initial data `v₀`,
and truncation level `N : ℕ`, there exists a `C¹` Galerkin coefficient curve `c : ℝ → GalSpace m n N`
satisfying the ODE, exact energy identity, uniform `N`-independent `L²` bounds, and modewise
integration-by-parts identity. -/
theorem galerkin_approx {m n : ℕ} {F : Mat m n → ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyConvexDensity m n F lam Lam) (hF0 : fluxOf F 0 = 0)
    (v₀ : (Fin n → ℝ) → (Fin m → ℝ))
    (hv₀ : ∀ a : Fin m, MemLp (fun x => v₀ x a) 2 (volume.restrict (torusCell n)))
    (N : ℕ) :
    ∃ c : ℝ → GalSpace m n N,
      (∀ (a : Fin m) (β : { β : BasisIdx n // β ∈ basisUpTo n N }),
        c 0 (a, β) = ∫ x in torusCell n, v₀ x a * psi n β.1 x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt c (galRHS F (c t)) (Set.Icc (0 : ℝ) 1) t) ∧
      (‖c 0‖ ^ 2 ≤ ∫ x in torusCell n, vecNormSq (v₀ x)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖c t‖ ^ 2 ≤ ∫ x in torusCell n, vecNormSq (v₀ x)) ∧
      ((1 / 2 : ℝ) * ‖c 1‖ ^ 2 +
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          frobInner (fluxOf F (galDU (c p.2) p.1)) (galDU (c p.2) p.1) =
        (1 / 2 : ℝ) * ‖c 0‖ ^ 2) ∧
      (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, vecNormSq (galU (c p.2) p.1) ≤
        ∫ x in torusCell n, vecNormSq (v₀ x)) ∧
      (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (galDU (c p.2) p.1) ≤
        (∫ x in torusCell n, vecNormSq (v₀ x)) / (2 * lam)) ∧
      (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (fluxOf F (galDU (c p.2) p.1)) ≤
        Lam ^ 2 * (∫ x in torusCell n, vecNormSq (v₀ x)) / (2 * lam)) ∧
      (∀ (a : Fin m) (β : { β : BasisIdx n // β ∈ basisUpTo n N }) (η : ℝ → ℝ),
        ContDiff ℝ ∞ η →
        c 1 (a, β) * η 1 - c 0 (a, β) * η 0 -
          ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, galU (c p.2) p.1 a * psi n β.1 p.1 * deriv η p.2 =
        - ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            fluxOf F (galDU (c p.2) p.1) a j * partialX (psi n β.1) j p.1 * η p.2) := by
  let c₀ : GalSpace m n N :=
    (WithLp.equiv 2 (GalIdx m n N → ℝ)).symm fun p =>
      ∫ x in torusCell n, v₀ x p.1 * psi n p.2.1 x
  have hc₀_norm : ‖c₀‖ ^ 2 ≤ ∫ x in torusCell n, vecNormSq (v₀ x) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    unfold vecNormSq vecInner
    have hv₀_sq : ∀ a : Fin m, IntegrableOn (fun x => v₀ x a * v₀ x a) (torusCell n) volume :=
      fun a => (hv₀ a).integrable_mul (hv₀ a)
    rw [integral_finsetSum Finset.univ fun a _ => hv₀_sq a]
    refine Finset.sum_le_sum fun a _ => ?_
    have hb := (psiLp_orthonormal n).sum_inner_products_le (s := basisUpTo n N)
      ((hv₀ a).toLp (fun x => v₀ x a))
    have hnorm : ‖(hv₀ a).toLp (fun x => v₀ x a)‖ ^ 2 = ∫ x in torusCell n, v₀ x a * v₀ x a := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hv₀ a).coeFn_toLp] with x hx
      simp [hx, sq]
    rw [hnorm] at hb
    refine le_trans (le_of_eq ?_) hb
    rw [← Finset.sum_coe_sort (basisUpTo n N)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [real_inner_comm, inner_psiLp_eq, Real.norm_eq_abs, Real.norm_eq_abs]
    change |∫ x in torusCell n, v₀ x a * psi n β.1 x| ^ 2 =
      |∫ x in torusCell n, ((hv₀ a).toLp (fun x => v₀ x a) : (Fin n → ℝ) → ℝ) x * psi n β.1 x| ^ 2
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [(hv₀ a).coeFn_toLp] with x hx
    rw [hx]
  obtain ⟨K, hK⟩ := galRHS_lipschitz (m := m) (n := n) (N := N) hF
  obtain ⟨c, hc0, hc_deriv, hc_norm⟩ := dissipative_global_ode hK (galRHS_dissipative hF hF0) c₀
  have hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1) := fun t ht => (hc_deriv t ht).continuousWithinAt
  have hc_norm_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖c t‖ ^ 2 ≤ ∫ x in torusCell n, vecNormSq (v₀ x) :=
    fun t ht => (pow_le_pow_left₀ (norm_nonneg _) (hc_norm t ht) 2).trans hc₀_norm
  -- Joint continuity helpers on `closure (torusCell n) ×ˢ Icc 0 1`
  have hcompact_cyl : IsCompact (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hsub : torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
      fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
    exact ((isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))).prod
      isCompact_Icc
  have hcyl_sub : torusCell n ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono subset_closure Set.Ioo_subset_Icc_self
  have hcoord_cont : ∀ p : GalIdx m n N, Continuous (fun v : GalSpace m n N => v p) := fun p =>
    (continuous_apply p).comp (WithLp.linearEquiv 2 ℝ (GalIdx m n N → ℝ)).toContinuousLinearMap.continuous
  have hgalU_contOn : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => galU (c p.2) p.1)
      (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_pi]
    intro a
    refine continuousOn_finsetSum _ fun β _ => ContinuousOn.mul ?_ ?_
    · exact (hcoord_cont (a, β)).comp_continuousOn (hc_cont.comp continuousOn_snd
        fun p hp => hp.2)
    · exact ((psi_contDiff n β.1).continuous.comp continuous_fst).continuousOn
  have hgalDU_contOn : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => galDU (c p.2) p.1)
      (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_pi]
    intro a
    rw [continuousOn_pi]
    intro j
    refine continuousOn_finsetSum _ fun β _ => ContinuousOn.mul ?_ ?_
    · exact (hcoord_cont (a, β)).comp_continuousOn (hc_cont.comp continuousOn_snd
        fun p hp => hp.2)
    · have hcont_dx : Continuous (partialX (psi n β.1) j) := by
        have heq : partialX (psi n β.1) j = fun x => freqCoeff β.1 j * psi n (flipIdx β.1) x :=
          funext (partialX_psi n β.1 j)
        rw [heq]
        exact continuous_const.mul (psi_contDiff n (flipIdx β.1)).continuous
      exact (hcont_dx.comp continuous_fst).continuousOn
  have hflux_contOn : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => fluxOf F (galDU (c p.2) p.1))
      (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hf : Continuous (fluxOf F) :=
      continuous_pi fun a => continuous_pi fun j =>
        (hF.2.2.1.continuous_fderiv (by decide)).clm_apply continuous_const
    exact hf.comp_continuousOn hgalDU_contOn
  have hdiss_int : IntegrableOn
      (fun p : (Fin n → ℝ) × ℝ => frobInner (fluxOf F (galDU (c p.2) p.1)) (galDU (c p.2) p.1))
      (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
    have hc_prod : ContinuousOn
        (fun p : (Fin n → ℝ) × ℝ => frobInner (fluxOf F (galDU (c p.2) p.1)) (galDU (c p.2) p.1))
        (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
      unfold frobInner
      refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun j _ => ?_
      exact (((continuous_apply j).comp (continuous_apply a)).comp_continuousOn hflux_contOn).mul
        (((continuous_apply j).comp (continuous_apply a)).comp_continuousOn hgalDU_contOn)
    exact (hc_prod.integrableOn_compact hcompact_cyl).mono_set hcyl_sub
  have henergy :
      (1 / 2 : ℝ) * ‖c 1‖ ^ 2 +
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          frobInner (fluxOf F (galDU (c p.2) p.1)) (galDU (c p.2) p.1) =
      (1 / 2 : ℝ) * ‖c 0‖ ^ 2 := by
    have hftc : ∫ t in (0 : ℝ)..1, ⟪galRHS F (c t), c t⟫_ℝ =
        (1 / 2 : ℝ) * ‖c 1‖ ^ 2 - (1 / 2 : ℝ) * ‖c 0‖ ^ 2 := by
      have hderiv_half : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivWithinAt (fun s => (1 / 2 : ℝ) * ‖c s‖ ^ 2) ⟪galRHS F (c t), c t⟫_ℝ
            (Set.Icc (0 : ℝ) 1) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have h1 := ((hc_deriv t ht).inner ℝ (hc_deriv t ht)).const_mul (1 / 2 : ℝ)
        have heq : (fun s => (1 / 2 : ℝ) * ⟪c s, c s⟫_ℝ) = (fun s => (1 / 2 : ℝ) * ‖c s‖ ^ 2) :=
          funext fun s => by rw [real_inner_self_eq_norm_sq]
        rw [heq] at h1
        convert h1 using 1
        rw [real_inner_comm (c t) (galRHS F (c t))]
        ring
      have hcont_rhs : ContinuousOn (fun t => ⟪galRHS F (c t), c t⟫_ℝ) (Set.Icc (0 : ℝ) 1) :=
        (hK.continuous.comp_continuousOn hc_cont).inner hc_cont
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun t ht => (hderiv_half t (by rwa [Set.uIcc_of_le zero_le_one])).continuousWithinAt)
        (fun t ht => (hderiv_half t (by rw [Set.uIcc_of_le zero_le_one]; exact Set.Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2))
        (hcont_rhs.intervalIntegrable_of_Icc zero_le_one)
    have hfub : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          frobInner (fluxOf F (galDU (c p.2) p.1)) (galDU (c p.2) p.1) =
        - ∫ t in (0 : ℝ)..1, ⟪galRHS F (c t), c t⟫_ℝ := by
      have hi : Integrable (fun p : (Fin n → ℝ) × ℝ =>
            frobInner (fluxOf F (galDU (c p.2) p.1)) (galDU (c p.2) p.1))
          ((volume.restrict (torusCell n)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hdiss_int
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
      have hioo : ∫ t in Set.Ioo (0 : ℝ) 1,
            ∫ x in torusCell n, frobInner (fluxOf F (galDU (c t) x)) (galDU (c t) x) =
          ∫ t in Set.Ioc (0 : ℝ) 1,
            ∫ x in torusCell n, frobInner (fluxOf F (galDU (c t) x)) (galDU (c t) x) :=
        setIntegral_congr_set Ioo_ae_eq_Ioc
      rw [hioo, ← intervalIntegral.integral_of_le zero_le_one]
      have heq_t : ∀ t : ℝ,
          (∫ x in torusCell n, frobInner (fluxOf F (galDU (c t) x)) (galDU (c t) x)) =
          - ⟪galRHS F (c t), c t⟫_ℝ := fun t => by
        rw [galRHS_inner_self hF (c t), neg_neg]
      simp_rw [heq_t, intervalIntegral.integral_neg]
    linarith
  have hu_bound : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, vecNormSq (galU (c p.2) p.1) ≤
      ∫ x in torusCell n, vecNormSq (v₀ x) := by
    have hint_u : IntegrableOn (fun p : (Fin n → ℝ) × ℝ => vecNormSq (galU (c p.2) p.1))
        (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
      have hc_u : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => vecNormSq (galU (c p.2) p.1))
          (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
        unfold vecNormSq vecInner
        refine continuousOn_finsetSum _ fun a _ => ?_
        exact ((continuous_apply a).comp_continuousOn hgalU_contOn).mul
          ((continuous_apply a).comp_continuousOn hgalU_contOn)
      exact (hc_u.integrableOn_compact hcompact_cyl).mono_set hcyl_sub
    have hi : Integrable (fun p : (Fin n → ℝ) × ℝ => vecNormSq (galU (c p.2) p.1))
        ((volume.restrict (torusCell n)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_u
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
    simp_rw [galU_l2_norm_sq]
    have hle : ∫ t in Set.Ioo (0 : ℝ) 1, ‖c t‖ ^ 2 ≤
        ∫ _t in Set.Ioo (0 : ℝ) 1, ∫ x in torusCell n, vecNormSq (v₀ x) := by
      refine integral_mono_ae (hi.integral_prod_right.congr (Eventually.of_forall fun t =>
        galU_l2_norm_sq (c t)))
        (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
      exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
        hc_norm_sq t (Set.Ioo_subset_Icc_self ht)
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_mul] at hle
    exact hle
  have hdu_int : IntegrableOn (fun p : (Fin n → ℝ) × ℝ => frobNormSq (galDU (c p.2) p.1))
      (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
    have hc_du : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => frobNormSq (galDU (c p.2) p.1))
        (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
      unfold frobNormSq frobInner
      refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun j _ => ?_
      exact (((continuous_apply j).comp (continuous_apply a)).comp_continuousOn hgalDU_contOn).mul
        (((continuous_apply j).comp (continuous_apply a)).comp_continuousOn hgalDU_contOn)
    exact (hc_du.integrableOn_compact hcompact_cyl).mono_set hcyl_sub
  have hdu_bound : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (galDU (c p.2) p.1) ≤
      (∫ x in torusCell n, vecNormSq (v₀ x)) / (2 * lam) := by
    have hlam_le : lam * ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (galDU (c p.2) p.1) ≤
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          frobInner (fluxOf F (galDU (c p.2) p.1)) (galDU (c p.2) p.1) := by
      rw [← integral_const_mul]
      refine integral_mono (hdu_int.const_mul lam) hdiss_int fun p => ?_
      have hmon := (flux_monotone_and_lipschitz hF (galDU (c p.2) p.1) 0).1
      rwa [hF0, sub_zero, sub_zero] at hmon
    have h1 : lam * ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (galDU (c p.2) p.1) ≤
        (1 / 2 : ℝ) * ∫ x in torusCell n, vecNormSq (v₀ x) := by
      have h0 : 0 ≤ (1 / 2 : ℝ) * ‖c 1‖ ^ 2 := by positivity
      have hc0_le : ‖c 0‖ ^ 2 ≤ ∫ x in torusCell n, vecNormSq (v₀ x) := by rwa [hc0]
      linarith
    rw [le_div_iff₀ (by linarith [hF.1] : 0 < 2 * lam)]
    linarith
  have hflux_bound : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (fluxOf F (galDU (c p.2) p.1)) ≤
      Lam ^ 2 * (∫ x in torusCell n, vecNormSq (v₀ x)) / (2 * lam) := by
    have hflux_int : IntegrableOn
        (fun p : (Fin n → ℝ) × ℝ => frobNormSq (fluxOf F (galDU (c p.2) p.1)))
        (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
      have hc_f : ContinuousOn
          (fun p : (Fin n → ℝ) × ℝ => frobNormSq (fluxOf F (galDU (c p.2) p.1)))
          (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
        unfold frobNormSq frobInner
        refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun j _ => ?_
        exact (((continuous_apply j).comp (continuous_apply a)).comp_continuousOn hflux_contOn).mul
          (((continuous_apply j).comp (continuous_apply a)).comp_continuousOn hflux_contOn)
      exact (hc_f.integrableOn_compact hcompact_cyl).mono_set hcyl_sub
    have hle : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (fluxOf F (galDU (c p.2) p.1)) ≤
        Lam ^ 2 * ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, frobNormSq (galDU (c p.2) p.1) := by
      rw [← integral_const_mul]
      refine integral_mono hflux_int (hdu_int.const_mul (Lam ^ 2)) fun p => ?_
      have hlip := (flux_monotone_and_lipschitz hF (galDU (c p.2) p.1) 0).2
      rwa [hF0, sub_zero, sub_zero] at hlip
    calc _ ≤ Lam ^ 2 * ((∫ x in torusCell n, vecNormSq (v₀ x)) / (2 * lam)) :=
          hle.trans (mul_le_mul_of_nonneg_left hdu_bound (sq_nonneg Lam))
      _ = Lam ^ 2 * (∫ x in torusCell n, vecNormSq (v₀ x)) / (2 * lam) := by ring
  -- Modewise integration by parts on [0, 1]
  have hibp : ∀ (a : Fin m) (β : { β : BasisIdx n // β ∈ basisUpTo n N }) (η : ℝ → ℝ),
      ContDiff ℝ ∞ η →
      c 1 (a, β) * η 1 - c 0 (a, β) * η 0 -
        ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, galU (c p.2) p.1 a * psi n β.1 p.1 * deriv η p.2 =
      - ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          fluxOf F (galDU (c p.2) p.1) a j * partialX (psi n β.1) j p.1 * η p.2 := by
    intro a β η hη
    have hcoord_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => c s (a, β)) (galRHS F (c t) (a, β)) (Set.Icc (0 : ℝ) 1) t := by
      intro t ht
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GalIdx m n N => ℝ) (a, β)).comp
        (WithLp.linearEquiv 2 ℝ (GalIdx m n N → ℝ)).toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt
        t (hc_deriv t ht)
    have hprod_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => c s (a, β) * η s)
          (galRHS F (c t) (a, β) * η t + c t (a, β) * deriv η t) (Set.Icc (0 : ℝ) 1) t := by
      intro t ht
      exact (hcoord_deriv t ht).mul
        ((hη.differentiable (by decide) t).hasDerivAt.hasDerivWithinAt)
    have hcont1 : ContinuousOn (fun t => galRHS F (c t) (a, β) * η t) (Set.Icc (0 : ℝ) 1) :=
      ((hcoord_cont (a, β)).comp_continuousOn (hK.continuous.comp_continuousOn hc_cont)).mul
        hη.continuous.continuousOn
    have hcont2 : ContinuousOn (fun t => c t (a, β) * deriv η t) (Set.Icc (0 : ℝ) 1) :=
      ((hcoord_cont (a, β)).comp_continuousOn hc_cont).mul
        (hη.continuous_deriv (by decide)).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht => (hprod_deriv t ht).continuousWithinAt)
      (fun t ht => (hprod_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      ((hcont1.add hcont2).intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc zero_le_one)
      (hcont2.intervalIntegrable_of_Icc zero_le_one)] at hftc
    have hterm_u : ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          galU (c p.2) p.1 a * psi n β.1 p.1 * deriv η p.2 =
        ∫ t in (0 : ℝ)..1, c t (a, β) * deriv η t := by
      have hint_uη : IntegrableOn
          (fun p : (Fin n → ℝ) × ℝ => galU (c p.2) p.1 a * psi n β.1 p.1 * deriv η p.2)
          (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
        have hc_uη : ContinuousOn
            (fun p : (Fin n → ℝ) × ℝ => galU (c p.2) p.1 a * psi n β.1 p.1 * deriv η p.2)
            (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) :=
          (((continuous_apply a).comp_continuousOn hgalU_contOn).mul
            (((psi_contDiff n β.1).continuous.comp continuous_fst).continuousOn)).mul
            (((hη.continuous_deriv (by decide)).comp continuous_snd).continuousOn)
        exact (hc_uη.integrableOn_compact hcompact_cyl).mono_set hcyl_sub
      have hi : Integrable (fun p : (Fin n → ℝ) × ℝ => galU (c p.2) p.1 a * psi n β.1 p.1 * deriv η p.2)
          ((volume.restrict (torusCell n)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_uη
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      congr 1; funext t
      change ∫ x in torusCell n, galU (c t) x a * psi n β.1 x * deriv η t = _
      rw [integral_mul_const, galU_coeff]
    have hterm_flux : - ∑ j : Fin n, ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
          fluxOf F (galDU (c p.2) p.1) a j * partialX (psi n β.1) j p.1 * η p.2 =
        ∫ t in (0 : ℝ)..1, galRHS F (c t) (a, β) * η t := by
      have hint_fj : ∀ j : Fin n, IntegrableOn
          (fun p : (Fin n → ℝ) × ℝ =>
            fluxOf F (galDU (c p.2) p.1) a j * partialX (psi n β.1) j p.1 * η p.2)
          (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) volume := fun j => by
        have hc_fj : ContinuousOn
            (fun p : (Fin n → ℝ) × ℝ =>
              fluxOf F (galDU (c p.2) p.1) a j * partialX (psi n β.1) j p.1 * η p.2)
            (closure (torusCell n) ×ˢ Set.Icc (0 : ℝ) 1) := by
          have hdx : Continuous (partialX (psi n β.1) j) := by
            have heq : partialX (psi n β.1) j = fun x => freqCoeff β.1 j * psi n (flipIdx β.1) x :=
              funext (partialX_psi n β.1 j)
            rw [heq]
            exact continuous_const.mul (psi_contDiff n (flipIdx β.1)).continuous
          exact ((((continuous_apply j).comp (continuous_apply a)).comp_continuousOn hflux_contOn).mul
            ((hdx.comp continuous_fst).continuousOn)).mul
            ((hη.continuous.comp continuous_snd).continuousOn)
        exact (hc_fj.integrableOn_compact hcompact_cyl).mono_set hcyl_sub
      have hrewrite : ∀ j : Fin n,
          ∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1,
            fluxOf F (galDU (c p.2) p.1) a j * partialX (psi n β.1) j p.1 * η p.2 =
          ∫ t in (0 : ℝ)..1,
            (∫ x in torusCell n, fluxOf F (galDU (c t) x) a j * partialX (psi n β.1) j x) * η t := by
        intro j
        have hi : Integrable (fun p : (Fin n → ℝ) × ℝ =>
            fluxOf F (galDU (c p.2) p.1) a j * partialX (psi n β.1) j p.1 * η p.2)
            ((volume.restrict (torusCell n)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_fj j
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi,
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        congr 1; funext t
        change ∫ x in torusCell n, fluxOf F (galDU (c t) x) a j * partialX (psi n β.1) j x * η t = _
        rw [integral_mul_const]
      simp_rw [hrewrite]
      have hint_j_int : ∀ j : Fin n, IntervalIntegrable
          (fun t => (∫ x in torusCell n, fluxOf F (galDU (c t) x) a j * partialX (psi n β.1) j x) * η t)
          volume 0 1 := by
        intro j
        have hi : Integrable (fun p : (Fin n → ℝ) × ℝ =>
            fluxOf F (galDU (c p.2) p.1) a j * partialX (psi n β.1) j p.1 * η p.2)
            ((volume.restrict (torusCell n)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_fj j
        have h1 : Integrable (fun t =>
            (∫ x in torusCell n, fluxOf F (galDU (c t) x) a j * partialX (psi n β.1) j x) * η t)
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
          simpa only [integral_mul_const] using hi.integral_prod_right
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        exact h1
      rw [← intervalIntegral.integral_finsetSum (fun j _ => hint_j_int j),
        ← intervalIntegral.integral_neg]
      congr 1; funext t
      change -∑ j : Fin n, (∫ x in torusCell n, fluxOf F (galDU (c t) x) a j * partialX (psi n β.1) j x) * η t =
        (-∑ j : Fin n, ∫ x in torusCell n, fluxOf F (galDU (c t) x) a j * partialX (psi n β.1) j x) * η t
      rw [neg_mul, Finset.sum_mul]
    rw [hterm_u, hterm_flux]
    linarith
  refine ⟨c, ?_, hc_deriv, ?_, hc_norm_sq, henergy, hu_bound, hdu_bound, hflux_bound, hibp⟩
  · intro a β; rw [hc0]; rfl
  · rwa [hc0]

end GalerkinODE

end GradientFlowBlowup5D
