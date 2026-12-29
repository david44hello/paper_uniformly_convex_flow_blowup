-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import GradientFlowBlowup5D.Proofs.EnergyUniqueness
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.PiLex
import Mathlib

/-!
# Real Orthonormal Fourier Basis on $\mathbb{T}^n$ and $\mathbb{T}^n \times (0, 1)$

Constructs:
1. `wrapToCell n`: exact $(2\pi\mathbb{Z})^n$-periodic retraction onto `torusCell n`.
2. `BasisIdx n` and `psi n β`: explicit countable smooth real orthonormal basis of
   $L^2(\mathbb{T}^n)$ closed under `partialX` up to scalar factors.
3. `torusHilbertBasis n : HilbertBasis (BasisIdx n) ℝ (Lp ℝ 2 (volume.restrict (torusCell n)))`
   and `cylinder01HilbertBasis n` on `torusCell n ×ˢ Ioo 0 1`.
4. Periodic integration by parts and Parseval-based distributional gradient / time-integrated
   Parseval helpers.
-/

@[expose] public section

open scoped ContDiff BigOperators InnerProductSpace
open MeasureTheory Set Filter Topology

namespace GradientFlowBlowup5D

namespace FourierBasis

/-! ## 1. Periodic wrapping onto `torusCell n = (-π, π]^n` -/

/-- Wrap a real number into `(-π, π]` modulo `2πℤ`. -/
noncomputable def wrap1D (r : ℝ) : ℝ :=
  r - 2 * Real.pi * (⌈(r - Real.pi) / (2 * Real.pi)⌉ : ℝ)

lemma wrap1D_mem_Ioc (r : ℝ) : wrap1D r ∈ Set.Ioc (-Real.pi) Real.pi := by
  unfold wrap1D
  have h2pi : 0 < 2 * Real.pi := by positivity
  set q : ℝ := (r - Real.pi) / (2 * Real.pi)
  have hle : q ≤ (⌈q⌉ : ℝ) := Int.le_ceil q
  have hlt : (⌈q⌉ : ℝ) < q + 1 := Int.ceil_lt_add_one q
  have hmul1 : r - Real.pi ≤ 2 * Real.pi * (⌈q⌉ : ℝ) := by
    have := (div_le_iff₀ h2pi).mp hle
    linarith
  have hmul2 : 2 * Real.pi * (⌈q⌉ : ℝ) < r + Real.pi := by
    have h1 : 2 * Real.pi * (⌈q⌉ : ℝ) < 2 * Real.pi * (q + 1) :=
      mul_lt_mul_of_pos_left hlt h2pi
    have h2 : 2 * Real.pi * (q + 1) = r + Real.pi := by
      dsimp [q]; field_simp [h2pi.ne']; ring
    linarith
  exact ⟨by linarith, by linarith⟩

lemma wrap1D_eq_of_mem_Ioc {r : ℝ} (hr : r ∈ Set.Ioc (-Real.pi) Real.pi) :
    wrap1D r = r := by
  unfold wrap1D
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hceil : ⌈(r - Real.pi) / (2 * Real.pi)⌉ = 0 := by
    rw [Int.ceil_eq_iff]
    constructor
    · norm_num
      rw [lt_div_iff₀ h2pi]
      linarith [hr.1]
    · norm_num
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hr.2]) h2pi.le
  simp [hceil]

lemma wrap1D_add_int (r : ℝ) (k : ℤ) :
    wrap1D (r + 2 * Real.pi * (k : ℝ)) = wrap1D r := by
  unfold wrap1D
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : (r + 2 * Real.pi * (k : ℝ) - Real.pi) / (2 * Real.pi) =
      (r - Real.pi) / (2 * Real.pi) + (k : ℝ) := by
    field_simp [h2pi]; ring
  rw [hdiv, Int.ceil_add_intCast]
  push_cast
  ring

lemma measurable_wrap1D : Measurable wrap1D := by
  unfold wrap1D
  have hceil : Measurable (fun x : ℝ => (⌈x⌉ : ℝ)) :=
    (measurable_from_top.comp (Monotone.measurable (fun _ _ h => Int.ceil_mono h)))
  exact measurable_id.sub (measurable_const.mul
    (hceil.comp ((measurable_id.sub measurable_const).div_const _)))

/-- Wrap `x : Fin n → ℝ` coordinatewise into `torusCell n = (-π, π]^n`. -/
noncomputable def wrapToCell (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => wrap1D (x i)

lemma wrapToCell_mem (n : ℕ) (x : Fin n → ℝ) : wrapToCell n x ∈ torusCell n :=
  fun i _ => wrap1D_mem_Ioc (x i)

lemma wrapToCell_eq_of_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ torusCell n) :
    wrapToCell n x = x := by
  funext i
  exact wrap1D_eq_of_mem_Ioc (hx i (Set.mem_univ i))

lemma wrapToCell_periodic (n : ℕ) : IsPeriodic2Pi n (wrapToCell n) := by
  intro x k
  funext i
  exact wrap1D_add_int (x i) (k i)

lemma comp_wrapToCell_periodic {n : ℕ} {E : Type*} (f : (Fin n → ℝ) → E) :
    IsPeriodic2Pi n (fun x => f (wrapToCell n x)) := by
  intro x k
  simp only [wrapToCell_periodic n x k]

lemma measurable_wrapToCell (n : ℕ) : Measurable (wrapToCell n) :=
  measurable_pi_iff.mpr fun i => measurable_wrap1D.comp (measurable_pi_apply i)

/-! ## 2. Real Orthonormal Fourier Basis Index & Functions -/

/-- Index type for the real orthonormal Fourier basis of `L²(torusCell n)`:
constant mode `zero`, plus `cos` and `sin` for lexicographically positive integer frequencies. -/
inductive BasisIdx (n : ℕ) : Type
  | zero : BasisIdx n
  | cos (k : Fin n → ℤ) (hk : toLex (0 : Fin n → ℤ) < toLex k) : BasisIdx n
  | sin (k : Fin n → ℤ) (hk : toLex (0 : Fin n → ℤ) < toLex k) : BasisIdx n
  deriving DecidableEq

instance instCountableBasisIdx (n : ℕ) : Countable (BasisIdx n) := by
  let enc : BasisIdx n → Option ((Fin n → ℤ) × Bool)
    | .zero => none
    | .cos k _ => some (k, false)
    | .sin k _ => some (k, true)
  have hinj : Function.Injective enc := by
    intro a b h
    cases a <;> cases b <;> simp [enc] at h
    · rfl
    · subst h; rfl
    · subst h; rfl
  exact hinj.countable

/-- Maximum coordinate frequency `‖k‖_∞` of a basis mode. -/
def maxFreq {n : ℕ} : BasisIdx n → ℕ
  | .zero => 0
  | .cos k _ => Finset.univ.sup fun i : Fin n => (k i).natAbs
  | .sin k _ => Finset.univ.sup fun i : Fin n => (k i).natAbs

/-- Finite set of all basis modes with frequency `‖k‖_∞ ≤ N`. -/
noncomputable def basisUpTo (n N : ℕ) : Finset (BasisIdx n) := by
  classical
  let box : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let posBox : Finset (Fin n → ℤ) := box.filter (fun k => toLex (0 : Fin n → ℤ) < toLex k)
  exact insert .zero
    ((posBox.attach.image fun ⟨k, hk⟩ => BasisIdx.cos k (Finset.mem_filter.mp hk).2) ∪
     (posBox.attach.image fun ⟨k, hk⟩ => BasisIdx.sin k (Finset.mem_filter.mp hk).2))

lemma mem_basisUpTo_iff {n N : ℕ} (β : BasisIdx n) :
    β ∈ basisUpTo n N ↔ maxFreq β ≤ N := by
  classical
  unfold basisUpTo
  have hbox_mem : ∀ k : Fin n → ℤ,
      k ∈ (Fintype.piFinset fun _ : Fin n => Finset.Icc (-(N : ℤ)) (N : ℤ)) ↔
        (Finset.univ.sup fun i : Fin n => (k i).natAbs) ≤ N := by
    intro k
    rw [Fintype.mem_piFinset, Finset.sup_le_iff]
    constructor
    · intro h i _
      have hi := Finset.mem_Icc.mp (h i)
      omega
    · intro h i
      have hi := h i (Finset.mem_univ i)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  cases β with
  | zero =>
    simp [maxFreq]
  | cos k hk =>
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_filter, maxFreq, reduceCtorEq, false_or]
    constructor
    · rintro (⟨k', ⟨hk'b, _⟩, heq⟩ | ⟨k', _, heq⟩)
      · cases heq
        exact (hbox_mem k).mp hk'b
      · cases heq
    · intro hle
      left
      exact ⟨k, ⟨(hbox_mem k).mpr hle, hk⟩, rfl⟩
  | sin k hk =>
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_filter, maxFreq, reduceCtorEq, false_or]
    constructor
    · rintro (⟨k', _, heq⟩ | ⟨k', ⟨hk'b, _⟩, heq⟩)
      · cases heq
      · cases heq
        exact (hbox_mem k).mp hk'b
    · intro hle
      right
      exact ⟨k, ⟨(hbox_mem k).mpr hle, hk⟩, rfl⟩

/-- Swap `cos k ↔ sin k`, fixing `zero`. -/
def flipIdx {n : ℕ} : BasisIdx n → BasisIdx n
  | .zero => .zero
  | .cos k hk => .sin k hk
  | .sin k hk => .cos k hk

lemma flipIdx_involutive (n : ℕ) : Function.Involutive (flipIdx (n := n)) := by
  intro β; cases β <;> rfl

lemma maxFreq_flipIdx {n : ℕ} (β : BasisIdx n) : maxFreq (flipIdx β) = maxFreq β := by
  cases β <;> rfl

lemma flipIdx_mem_basisUpTo {n N : ℕ} {β : BasisIdx n} :
    flipIdx β ∈ basisUpTo n N ↔ β ∈ basisUpTo n N := by
  rw [mem_basisUpTo_iff, mem_basisUpTo_iff, maxFreq_flipIdx]

/-- Scalar factor arising in `∂_j (psi n β) = freqCoeff β j * psi n (flipIdx β)`. -/
def freqCoeff {n : ℕ} : BasisIdx n → Fin n → ℝ
  | .zero, _ => 0
  | .cos k _, j => -(k j : ℝ)
  | .sin k _, j => (k j : ℝ)

lemma freqCoeff_flipIdx {n : ℕ} (β : BasisIdx n) (j : Fin n) :
    freqCoeff (flipIdx β) j = -freqCoeff β j := by
  cases β <;> simp [flipIdx, freqCoeff]

/-- Volume of `torusCell n = (-π, π]^n`. -/
noncomputable def volCell (n : ℕ) : ℝ := (2 * Real.pi) ^ n

lemma volCell_pos (n : ℕ) : 0 < volCell n := by
  unfold volCell; positivity

/-- Normalization factor `(2π)^{-n/2}`. -/
noncomputable def normConst (n : ℕ) : ℝ := (Real.sqrt (volCell n))⁻¹

lemma normConst_sq (n : ℕ) : (normConst n) ^ 2 = (volCell n)⁻¹ := by
  unfold normConst
  rw [inv_pow, Real.sq_sqrt (volCell_pos n).le]

/-- Explicit real orthonormal Fourier basis functions on `ℝⁿ` (`2π`-periodic). -/
noncomputable def psi (n : ℕ) : BasisIdx n → (Fin n → ℝ) → ℝ
  | .zero, _ => normConst n
  | .cos k _, x => Real.sqrt 2 * normConst n * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)
  | .sin k _, x => Real.sqrt 2 * normConst n * Real.sin (∑ i : Fin n, (k i : ℝ) * x i)

lemma psi_contDiff (n : ℕ) (β : BasisIdx n) : ContDiff ℝ ∞ (psi n β) := by
  cases β with
  | zero => exact contDiff_const
  | cos k _ =>
    change ContDiff ℝ ∞ (fun x : Fin n → ℝ =>
      Real.sqrt 2 * normConst n * Real.cos (∑ i : Fin n, (k i : ℝ) * x i))
    have hlin : ContDiff ℝ ∞ (fun x : Fin n → ℝ => ∑ i : Fin n, (k i : ℝ) * x i) :=
      ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
    exact contDiff_const.mul (Real.contDiff_cos.comp hlin)
  | sin k _ =>
    change ContDiff ℝ ∞ (fun x : Fin n → ℝ =>
      Real.sqrt 2 * normConst n * Real.sin (∑ i : Fin n, (k i : ℝ) * x i))
    have hlin : ContDiff ℝ ∞ (fun x : Fin n → ℝ => ∑ i : Fin n, (k i : ℝ) * x i) :=
      ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
    exact contDiff_const.mul (Real.contDiff_sin.comp hlin)

lemma psi_periodic (n : ℕ) (β : BasisIdx n) : IsPeriodic2Pi n (psi n β) := by
  intro x m
  cases β with
  | zero => rfl
  | cos k _ =>
    dsimp only [psi]
    congr 1
    have hsum : (∑ i : Fin n, (k i : ℝ) * (x i + 2 * Real.pi * (m i : ℝ))) =
        (∑ i : Fin n, (k i : ℝ) * x i) + ((∑ i : Fin n, k i * m i : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum, Real.cos_add_int_mul_two_pi]
  | sin k _ =>
    dsimp only [psi]
    congr 1
    have hsum : (∑ i : Fin n, (k i : ℝ) * (x i + 2 * Real.pi * (m i : ℝ))) =
        (∑ i : Fin n, (k i : ℝ) * x i) + ((∑ i : Fin n, k i * m i : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum, Real.sin_add_int_mul_two_pi]

lemma psi_bound (n : ℕ) (β : BasisIdx n) (x : Fin n → ℝ) :
    |psi n β x| ≤ Real.sqrt 2 * normConst n := by
  have hnc : 0 ≤ normConst n := by unfold normConst; positivity
  cases β with
  | zero =>
    unfold psi
    rw [abs_of_nonneg hnc]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  | cos k _ =>
    unfold psi
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc Real.sqrt 2 * normConst n * |Real.cos _|
        ≤ Real.sqrt 2 * normConst n * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = Real.sqrt 2 * normConst n := mul_one _
  | sin k _ =>
    unfold psi
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc Real.sqrt 2 * normConst n * |Real.sin _|
        ≤ Real.sqrt 2 * normConst n * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ = Real.sqrt 2 * normConst n := mul_one _

lemma partialX_psi (n : ℕ) (β : BasisIdx n) (j : Fin n) (x : Fin n → ℝ) :
    partialX (psi n β) j x = freqCoeff β j * psi n (flipIdx β) x := by
  unfold partialX
  cases β with
  | zero =>
    change fderiv ℝ (fun _ : Fin n → ℝ => normConst n) x (Pi.single j (1 : ℝ)) = _
    simp [psi, freqCoeff, flipIdx]
  | cos k hk =>
    let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun y => ∑ i : Fin n, (k i : ℝ) * y i
          map_add' := fun y z => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by simp [mul_add]
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
    have hL : ∀ y, L y = ∑ i : Fin n, (k i : ℝ) * y i := fun _ => rfl
    have hL_single : L (Pi.single j (1 : ℝ)) = (k j : ℝ) := by
      rw [hL, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · simp
    have hfd : HasFDerivAt (psi n (.cos k hk))
        ((Real.sqrt 2 * normConst n * (-Real.sin (L x))) • L) x := by
      have h1 : HasFDerivAt (fun y => Real.cos (L y)) ((-Real.sin (L x)) • L) x :=
        (Real.hasDerivAt_cos (L x)).comp_hasFDerivAt x L.hasFDerivAt
      have h2 := h1.const_mul (Real.sqrt 2 * normConst n)
      have heq_f : psi n (.cos k hk) = fun y => Real.sqrt 2 * normConst n * Real.cos (L y) := by
        funext y; simp [psi, hL]
      have heq_d : (Real.sqrt 2 * normConst n * (-Real.sin (L x))) • L =
          (Real.sqrt 2 * normConst n) • ((-Real.sin (L x)) • L) := by
        rw [smul_smul]
      rw [heq_f, heq_d]
      exact h2
    rw [hfd.fderiv]
    change (Real.sqrt 2 * normConst n * (-Real.sin (L x))) * L (Pi.single j (1 : ℝ)) = _
    rw [hL_single, hL]
    dsimp only [psi, flipIdx, freqCoeff]
    ring
  | sin k hk =>
    let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun y => ∑ i : Fin n, (k i : ℝ) * y i
          map_add' := fun y z => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by simp [mul_add]
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
    have hL : ∀ y, L y = ∑ i : Fin n, (k i : ℝ) * y i := fun _ => rfl
    have hL_single : L (Pi.single j (1 : ℝ)) = (k j : ℝ) := by
      rw [hL, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · simp
    have hfd : HasFDerivAt (psi n (.sin k hk))
        ((Real.sqrt 2 * normConst n * Real.cos (L x)) • L) x := by
      have h1 : HasFDerivAt (fun y => Real.sin (L y)) ((Real.cos (L x)) • L) x :=
        (Real.hasDerivAt_sin (L x)).comp_hasFDerivAt x L.hasFDerivAt
      have h2 := h1.const_mul (Real.sqrt 2 * normConst n)
      have heq_f : psi n (.sin k hk) = fun y => Real.sqrt 2 * normConst n * Real.sin (L y) := by
        funext y; simp [psi, hL]
      have heq_d : (Real.sqrt 2 * normConst n * Real.cos (L x)) • L =
          (Real.sqrt 2 * normConst n) • ((Real.cos (L x)) • L) := by
        rw [smul_smul]
      rw [heq_f, heq_d]
      exact h2
    rw [hfd.fderiv]
    change (Real.sqrt 2 * normConst n * Real.cos (L x)) * L (Pi.single j (1 : ℝ)) = _
    rw [hL_single, hL]
    dsimp only [psi, flipIdx, freqCoeff]
    ring

/-! ## 3. Exact Orthonormality on `torusCell n` -/

private lemma integral_Ioc_cexp_int (k : ℤ) :
    ∫ t in Set.Ioc (-Real.pi) Real.pi,
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
    if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ite_true,
      intervalIntegral.integral_const, Complex.real_smul, sub_neg_eq_add]
    push_cast
    ring
  · simp only [hk, ite_false]
    have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun t =>
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ))
          (Complex.I * (k : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (k : ℂ))
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * (Complex.I * (k : ℂ))) t :=
        h1.cexp
      have h3 := h2.div_const (Complex.I * (k : ℂ))
      have hsimp : Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * (Complex.I * (k : ℂ)) /
          (Complex.I * (k : ℂ)) = Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) :=
        mul_div_cancel_right₀ _ hne
      simpa only [F, hsimp] using h3
    have hint : IntervalIntegrable
        (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) volume (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have heq : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [heq, sub_self]

private lemma restrict_torusCell_eq_pi (n : ℕ) :
    (volume.restrict (torusCell n) : Measure (Fin n → ℝ)) =
      Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  unfold torusCell
  rw [volume_pi, Measure.restrict_pi_pi]

lemma torusCell_volume_lt_top (n : ℕ) : volume (torusCell n) < ⊤ := by
  unfold torusCell
  rw [volume_pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top

lemma integral_torusCell_cexp (n : ℕ) (k : Fin n → ℤ) :
    ∫ x in torusCell n,
      Complex.exp (Complex.I * ((∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ)) =
    if k = 0 then (volCell n : ℂ) else 0 := by
  induction n with
  | zero =>
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    have hcell : torusCell 0 = Set.univ := by ext x; simp [torusCell]
    have hvol : (volume (Set.univ : Set (Fin 0 → ℝ))).toReal = 1 := by
      rw [volume_pi, Measure.pi_univ]
      simp
    simp [hcell, volCell, Measure.real, hvol]
  | succ m ih =>
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))).symm
    have hpre : e ⁻¹' torusCell (m + 1) = Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell m := by
      ext ⟨t, y⟩
      simp only [Set.mem_preimage, Set.mem_prod, torusCell, Set.mem_pi, Set.mem_univ, forall_const,
        e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      constructor
      · intro hx
        refine ⟨by simpa using hx 0, fun i => ?_⟩
        simpa [Fin.insertNth_apply_succAbove] using hx i.succ
      · rintro ⟨ht, hy⟩ i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ht
        · simpa [Fin.insertNth_apply_succAbove] using hy j
    have hmp_res : MeasurePreserving e
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell m))
        (volume.restrict (torusCell (m + 1))) := by
      rw [← hpre]
      exact hmp.restrict_preimage_emb e.measurableEmbedding _
    rw [← hmp_res.integral_comp e.measurableEmbedding
      (fun x => Complex.exp (Complex.I * ((∑ i : Fin (m + 1), (k i : ℝ) * x i : ℝ) : ℂ)))]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    let k' : Fin m → ℤ := fun i => k i.succ
    have hsplit : ∀ p : ℝ × (Fin m → ℝ),
        Complex.exp (Complex.I * ((∑ i : Fin (m + 1), (k i : ℝ) * e p i : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (k 0 : ℂ) * (p.1 : ℂ)) *
        Complex.exp (Complex.I * ((∑ i : Fin m, (k' i : ℝ) * p.2 i : ℝ) : ℂ)) := by
      rintro ⟨t, y⟩
      rw [← Complex.exp_add]
      congr 1
      rw [Fin.sum_univ_succ]
      have he0 : e (t, y) 0 = t := by simp [e]
      have hes : ∀ i : Fin m, e (t, y) i.succ = y i := fun i => by
        exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℝ) 0 t y i
      simp_rw [he0, hes]
      dsimp only [k']
      push_cast
      ring
    simp_rw [hsplit]
    have hpm := MeasureTheory.integral_prod_mul
      (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      (ν := volume.restrict (torusCell m))
      (f := fun t : ℝ => Complex.exp (Complex.I * (k 0 : ℂ) * (t : ℂ)))
      (g := fun y : Fin m → ℝ => Complex.exp (Complex.I * ((∑ i : Fin m, (k' i : ℝ) * y i : ℝ) : ℂ)))
    rw [hpm, integral_Ioc_cexp_int, ih k']
    by_cases hk0 : k 0 = 0
    · by_cases hk' : k' = 0
      · have hk : k = 0 := by
          funext i
          refine Fin.cases hk0 (fun j => congrFun hk' j) i
        simp [hk, hk0, hk', volCell, pow_succ']
      · have hk : k ≠ 0 := fun h => hk' (funext fun j => congrFun h j.succ)
        simp [hk, hk0, hk']
    · have hk : k ≠ 0 := fun h => hk0 (congrFun h 0)
      simp [hk, hk0]

lemma integral_torusCell_cos (n : ℕ) (k : Fin n → ℤ) :
    ∫ x in torusCell n, Real.cos (∑ i : Fin n, (k i : ℝ) * x i) =
    if k = 0 then volCell n else 0 := by
  have hint : IntegrableOn
      (fun x : Fin n → ℝ => Complex.exp (Complex.I * ((∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ)))
      (torusCell n) volume := by
    refine Integrable.mono'
      (integrableOn_const (hs := (torusCell_volume_lt_top n).ne) (C := (1 : ℝ))) ?_ ?_
    · exact (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards with x
      have harg : Complex.I * ((∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ) =
          ((∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hre := congrArg Complex.re (integral_torusCell_cexp n k)
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint] at hre
  have heq : (fun x : Fin n → ℝ =>
      Complex.reCLM (Complex.exp (Complex.I * ((∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ)))) =
      (fun x => Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) := by
    funext x
    rw [Complex.reCLM_apply, mul_comm, Complex.exp_ofReal_mul_I_re]
  rw [heq] at hre
  by_cases hk : k = 0
  · simp only [hk, ite_true, Complex.ofReal_re] at hre ⊢; exact hre
  · simp only [hk, ite_false, Complex.zero_re] at hre ⊢; exact hre

lemma integral_torusCell_sin (n : ℕ) (k : Fin n → ℤ) :
    ∫ x in torusCell n, Real.sin (∑ i : Fin n, (k i : ℝ) * x i) = 0 := by
  have hint : IntegrableOn
      (fun x : Fin n → ℝ => Complex.exp (Complex.I * ((∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ)))
      (torusCell n) volume := by
    refine Integrable.mono'
      (integrableOn_const (hs := (torusCell_volume_lt_top n).ne) (C := (1 : ℝ))) ?_ ?_
    · exact (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards with x
      have harg : Complex.I * ((∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ) =
          ((∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [harg, Complex.norm_exp_ofReal_mul_I]
  have him := congrArg Complex.im (integral_torusCell_cexp n k)
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint] at him
  have heq : (fun x : Fin n → ℝ =>
      Complex.imCLM (Complex.exp (Complex.I * ((∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ)))) =
      (fun x => Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) := by
    funext x
    rw [Complex.imCLM_apply, mul_comm, Complex.exp_ofReal_mul_I_im]
  rw [heq] at him
  by_cases hk : k = 0
  · simp only [hk, ite_true, Complex.ofReal_im] at him ⊢; exact him
  · simp only [hk, ite_false, Complex.zero_im] at him ⊢; exact him

private lemma lex_add_pos {n : ℕ} {k l : Fin n → ℤ}
    (hk : toLex (0 : Fin n → ℤ) < toLex k) (hl : toLex (0 : Fin n → ℤ) < toLex l) :
    k + l ≠ 0 := by
  intro hsum
  have h1 : toLex (0 : Fin n → ℤ) < toLex (k + l) := by
    obtain ⟨i, hi_eq, hi_lt⟩ := hk
    obtain ⟨j, hj_eq, hj_lt⟩ := hl
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨i, fun r hr => ?_, ?_⟩
      · have hkr : (0 : ℤ) = k r := hi_eq r hr
        have hlr : (0 : ℤ) = l r := hj_eq r (lt_trans hr hij)
        change (0 : ℤ) = k r + l r
        omega
      · have hli : (0 : ℤ) = l i := hj_eq i hij
        have hki : (0 : ℤ) < k i := hi_lt
        change (0 : ℤ) < k i + l i
        omega
    · refine ⟨i, fun r hr => ?_, ?_⟩
      · have hkr : (0 : ℤ) = k r := hi_eq r hr
        have hlr : (0 : ℤ) = l r := hj_eq r hr
        change (0 : ℤ) = k r + l r
        omega
      · have hki : (0 : ℤ) < k i := hi_lt
        have hli : (0 : ℤ) < l i := hj_lt
        change (0 : ℤ) < k i + l i
        omega
    · refine ⟨j, fun r hr => ?_, ?_⟩
      · have hkr : (0 : ℤ) = k r := hi_eq r (lt_trans hr hji)
        have hlr : (0 : ℤ) = l r := hj_eq r hr
        change (0 : ℤ) = k r + l r
        omega
      · have hkj : (0 : ℤ) = k j := hi_eq j hji
        have hlj : (0 : ℤ) < l j := hj_lt
        change (0 : ℤ) < k j + l j
        omega
  rw [hsum] at h1
  exact lt_irrefl _ h1

private lemma lex_pos_ne_zero {n : ℕ} {k : Fin n → ℤ}
    (hk : toLex (0 : Fin n → ℤ) < toLex k) : k ≠ 0 := by
  intro h; rw [h] at hk; exact lt_irrefl _ hk

lemma torusCell_volume_real (n : ℕ) : (volume (torusCell n)).toReal = volCell n := by
  have h := integral_torusCell_cos n 0
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, Real.cos_zero,
    ite_true, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real] at h
  exact h

private lemma integrableOn_cos_torusCell (n : ℕ) (k : Fin n → ℤ) :
    IntegrableOn (fun x : Fin n → ℝ => Real.cos (∑ i : Fin n, (k i : ℝ) * x i))
      (torusCell n) volume := by
  refine Integrable.mono' (integrableOn_const (hs := (torusCell_volume_lt_top n).ne) (C := (1 : ℝ)))
    (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _

private lemma integrableOn_sin_torusCell (n : ℕ) (k : Fin n → ℤ) :
    IntegrableOn (fun x : Fin n → ℝ => Real.sin (∑ i : Fin n, (k i : ℝ) * x i))
      (torusCell n) volume := by
  refine Integrable.mono' (integrableOn_const (hs := (torusCell_volume_lt_top n).ne) (C := (1 : ℝ)))
    (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _

lemma psi_orthonormal_integral (n : ℕ) (β₁ β₂ : BasisIdx n) :
    ∫ x in torusCell n, psi n β₁ x * psi n β₂ x = if β₁ = β₂ then 1 else 0 := by
  have hv : volCell n ≠ 0 := (volCell_pos n).ne'
  have hnc2 : (normConst n) ^ 2 = (volCell n)⁻¹ := normConst_sq n
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  cases β₁ with
  | zero =>
    cases β₂ with
    | zero =>
      simp only [psi, ite_true, MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
        torusCell_volume_real]
      have : normConst n * normConst n = (volCell n)⁻¹ := by rw [← sq, hnc2]
      rw [this]; field_simp [hv]
    | cos k hk =>
      simp only [psi, reduceCtorEq, ite_false]
      have heq : (fun x : Fin n → ℝ =>
          normConst n * (Real.sqrt 2 * normConst n * Real.cos (∑ i : Fin n, (k i : ℝ) * x i))) =
          (fun x => (normConst n * (Real.sqrt 2 * normConst n)) *
            Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) := by funext x; ring
      rw [heq, integral_const_mul, integral_torusCell_cos, if_neg (lex_pos_ne_zero hk), mul_zero]
    | sin k hk =>
      simp only [psi, reduceCtorEq, ite_false]
      have heq : (fun x : Fin n → ℝ =>
          normConst n * (Real.sqrt 2 * normConst n * Real.sin (∑ i : Fin n, (k i : ℝ) * x i))) =
          (fun x => (normConst n * (Real.sqrt 2 * normConst n)) *
            Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) := by funext x; ring
      rw [heq, integral_const_mul, integral_torusCell_sin, mul_zero]
  | cos k hk =>
    cases β₂ with
    | zero =>
      simp only [psi, reduceCtorEq, ite_false]
      have heq : (fun x : Fin n → ℝ =>
          Real.sqrt 2 * normConst n * Real.cos (∑ i : Fin n, (k i : ℝ) * x i) * normConst n) =
          (fun x => (Real.sqrt 2 * normConst n * normConst n) *
            Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) := by funext x; ring
      rw [heq, integral_const_mul, integral_torusCell_cos, if_neg (lex_pos_ne_zero hk), mul_zero]
    | cos l hl =>
      have htrig : ∀ x : Fin n → ℝ,
          psi n (.cos k hk) x * psi n (.cos l hl) x =
          (volCell n)⁻¹ * (Real.cos (∑ i : Fin n, ((k - l) i : ℝ) * x i) +
            Real.cos (∑ i : Fin n, ((k + l) i : ℝ) * x i)) := by
        intro x
        dsimp only [psi]
        have hsub : (∑ i : Fin n, ((k - l) i : ℝ) * x i) =
            (∑ i : Fin n, (k i : ℝ) * x i) - (∑ i : Fin n, (l i : ℝ) * x i) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; simp; ring
        have hadd : (∑ i : Fin n, ((k + l) i : ℝ) * x i) =
            (∑ i : Fin n, (k i : ℝ) * x i) + (∑ i : Fin n, (l i : ℝ) * x i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; simp; ring
        rw [hsub, hadd, Real.cos_sub, Real.cos_add]
        have hc : (Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n) = 2 * (volCell n)⁻¹ := by
          calc (Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n)
              = (Real.sqrt 2) ^ 2 * (normConst n) ^ 2 := by ring
            _ = 2 * (volCell n)⁻¹ := by rw [hsq2, hnc2]
        have hstep : (Real.sqrt 2 * normConst n * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) *
            (Real.sqrt 2 * normConst n * Real.cos (∑ i : Fin n, (l i : ℝ) * x i)) =
            ((Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n)) *
              (Real.cos (∑ i : Fin n, (k i : ℝ) * x i) * Real.cos (∑ i : Fin n, (l i : ℝ) * x i)) := by
          ring
        rw [hstep, hc]; ring
      simp_rw [htrig]
      rw [integral_const_mul, integral_add (integrableOn_cos_torusCell n (k - l))
        (integrableOn_cos_torusCell n (k + l)),
        integral_torusCell_cos, integral_torusCell_cos,
        if_neg (lex_add_pos hk hl), add_zero]
      by_cases hkl : k = l
      · subst hkl
        simp only [sub_self, ite_true]
        field_simp [hv]
      · have hne : k - l ≠ 0 := sub_ne_zero.mpr hkl
        have hne_idx : BasisIdx.cos k hk ≠ BasisIdx.cos l hl := fun h => hkl (by cases h; rfl)
        simp [hne, hne_idx]
    | sin l hl =>
      simp only [reduceCtorEq, ite_false]
      have htrig : ∀ x : Fin n → ℝ,
          psi n (.cos k hk) x * psi n (.sin l hl) x =
          (volCell n)⁻¹ * (Real.sin (∑ i : Fin n, ((k + l) i : ℝ) * x i) -
            Real.sin (∑ i : Fin n, ((k - l) i : ℝ) * x i)) := by
        intro x
        dsimp only [psi]
        have hsub : (∑ i : Fin n, ((k - l) i : ℝ) * x i) =
            (∑ i : Fin n, (k i : ℝ) * x i) - (∑ i : Fin n, (l i : ℝ) * x i) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; simp; ring
        have hadd : (∑ i : Fin n, ((k + l) i : ℝ) * x i) =
            (∑ i : Fin n, (k i : ℝ) * x i) + (∑ i : Fin n, (l i : ℝ) * x i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; simp; ring
        rw [hsub, hadd, Real.sin_sub, Real.sin_add]
        have hc : (Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n) = 2 * (volCell n)⁻¹ := by
          calc (Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n)
              = (Real.sqrt 2) ^ 2 * (normConst n) ^ 2 := by ring
            _ = 2 * (volCell n)⁻¹ := by rw [hsq2, hnc2]
        have hstep : (Real.sqrt 2 * normConst n * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) *
            (Real.sqrt 2 * normConst n * Real.sin (∑ i : Fin n, (l i : ℝ) * x i)) =
            ((Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n)) *
              (Real.cos (∑ i : Fin n, (k i : ℝ) * x i) * Real.sin (∑ i : Fin n, (l i : ℝ) * x i)) := by
          ring
        rw [hstep, hc]; ring
      simp_rw [htrig]
      rw [integral_const_mul, integral_sub (integrableOn_sin_torusCell n (k + l))
        (integrableOn_sin_torusCell n (k - l)),
        integral_torusCell_sin, integral_torusCell_sin, sub_self, mul_zero]
  | sin k hk =>
    cases β₂ with
    | zero =>
      simp only [psi, reduceCtorEq, ite_false]
      have heq : (fun x : Fin n → ℝ =>
          Real.sqrt 2 * normConst n * Real.sin (∑ i : Fin n, (k i : ℝ) * x i) * normConst n) =
          (fun x => (Real.sqrt 2 * normConst n * normConst n) *
            Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) := by funext x; ring
      rw [heq, integral_const_mul, integral_torusCell_sin, mul_zero]
    | cos l hl =>
      simp only [reduceCtorEq, ite_false]
      have htrig : ∀ x : Fin n → ℝ,
          psi n (.sin k hk) x * psi n (.cos l hl) x =
          (volCell n)⁻¹ * (Real.sin (∑ i : Fin n, ((k + l) i : ℝ) * x i) +
            Real.sin (∑ i : Fin n, ((k - l) i : ℝ) * x i)) := by
        intro x
        dsimp only [psi]
        have hsub : (∑ i : Fin n, ((k - l) i : ℝ) * x i) =
            (∑ i : Fin n, (k i : ℝ) * x i) - (∑ i : Fin n, (l i : ℝ) * x i) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; simp; ring
        have hadd : (∑ i : Fin n, ((k + l) i : ℝ) * x i) =
            (∑ i : Fin n, (k i : ℝ) * x i) + (∑ i : Fin n, (l i : ℝ) * x i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; simp; ring
        rw [hsub, hadd, Real.sin_sub, Real.sin_add]
        have hc : (Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n) = 2 * (volCell n)⁻¹ := by
          calc (Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n)
              = (Real.sqrt 2) ^ 2 * (normConst n) ^ 2 := by ring
            _ = 2 * (volCell n)⁻¹ := by rw [hsq2, hnc2]
        have hstep : (Real.sqrt 2 * normConst n * Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) *
            (Real.sqrt 2 * normConst n * Real.cos (∑ i : Fin n, (l i : ℝ) * x i)) =
            ((Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n)) *
              (Real.sin (∑ i : Fin n, (k i : ℝ) * x i) * Real.cos (∑ i : Fin n, (l i : ℝ) * x i)) := by
          ring
        rw [hstep, hc]; ring
      simp_rw [htrig]
      rw [integral_const_mul, integral_add (integrableOn_sin_torusCell n (k + l))
        (integrableOn_sin_torusCell n (k - l)),
        integral_torusCell_sin, integral_torusCell_sin, add_zero, mul_zero]
    | sin l hl =>
      have htrig : ∀ x : Fin n → ℝ,
          psi n (.sin k hk) x * psi n (.sin l hl) x =
          (volCell n)⁻¹ * (Real.cos (∑ i : Fin n, ((k - l) i : ℝ) * x i) -
            Real.cos (∑ i : Fin n, ((k + l) i : ℝ) * x i)) := by
        intro x
        dsimp only [psi]
        have hsub : (∑ i : Fin n, ((k - l) i : ℝ) * x i) =
            (∑ i : Fin n, (k i : ℝ) * x i) - (∑ i : Fin n, (l i : ℝ) * x i) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; simp; ring
        have hadd : (∑ i : Fin n, ((k + l) i : ℝ) * x i) =
            (∑ i : Fin n, (k i : ℝ) * x i) + (∑ i : Fin n, (l i : ℝ) * x i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; simp; ring
        rw [hsub, hadd, Real.cos_sub, Real.cos_add]
        have hc : (Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n) = 2 * (volCell n)⁻¹ := by
          calc (Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n)
              = (Real.sqrt 2) ^ 2 * (normConst n) ^ 2 := by ring
            _ = 2 * (volCell n)⁻¹ := by rw [hsq2, hnc2]
        have hstep : (Real.sqrt 2 * normConst n * Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) *
            (Real.sqrt 2 * normConst n * Real.sin (∑ i : Fin n, (l i : ℝ) * x i)) =
            ((Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n)) *
              (Real.sin (∑ i : Fin n, (k i : ℝ) * x i) * Real.sin (∑ i : Fin n, (l i : ℝ) * x i)) := by
          ring
        rw [hstep, hc]; ring
      simp_rw [htrig]
      rw [integral_const_mul, integral_sub (integrableOn_cos_torusCell n (k - l))
        (integrableOn_cos_torusCell n (k + l)),
        integral_torusCell_cos, integral_torusCell_cos,
        if_neg (lex_add_pos hk hl), sub_zero]
      by_cases hkl : k = l
      · subst hkl
        simp only [sub_self, ite_true]
        field_simp [hv]
      · have hne : k - l ≠ 0 := sub_ne_zero.mpr hkl
        have hne_idx : BasisIdx.sin k hk ≠ BasisIdx.sin l hl := fun h => hkl (by cases h; rfl)
        simp [hne, hne_idx]

/-! ## 4. Exact Parseval and `HilbertBasis` on `torusCell n` -/

lemma psi_memLp (n : ℕ) (β : BasisIdx n) :
    MemLp (psi n β) 2 (volume.restrict (torusCell n)) := by
  haveI : IsFiniteMeasure (volume.restrict (torusCell n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact torusCell_volume_lt_top n⟩
  exact MemLp.of_bound (psi_contDiff n β).continuous.aestronglyMeasurable
    (Real.sqrt 2 * normConst n) (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using psi_bound n β x)

/-- Basis vector `psi n β` viewed as an element of `Lp ℝ 2 (volume.restrict (torusCell n))`. -/
noncomputable def psiLp (n : ℕ) (β : BasisIdx n) :
    Lp ℝ 2 (volume.restrict (torusCell n)) :=
  (psi_memLp n β).toLp (psi n β)

lemma inner_psiLp_eq {n : ℕ} (f : Lp ℝ 2 (volume.restrict (torusCell n))) (β : BasisIdx n) :
    ⟪f, psiLp n β⟫_ℝ = ∫ x in torusCell n, f x * psi n β x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(psi_memLp n β).coeFn_toLp] with x hx
  change (psiLp n β : (Fin n → ℝ) → ℝ) x * (f : (Fin n → ℝ) → ℝ) x = (f : (Fin n → ℝ) → ℝ) x * psi n β x
  rw [show (psiLp n β : (Fin n → ℝ) → ℝ) x = psi n β x from hx, mul_comm]

lemma psiLp_orthonormal (n : ℕ) : Orthonormal ℝ (psiLp n) := by
  rw [orthonormal_iff_ite]
  intro β₁ β₂
  rw [inner_psiLp_eq]
  have h : (∫ x in torusCell n, (psiLp n β₁ : (Fin n → ℝ) → ℝ) x * psi n β₂ x) =
      ∫ x in torusCell n, psi n β₁ x * psi n β₂ x := by
    refine integral_congr_ae ?_
    filter_upwards [(psi_memLp n β₁).coeFn_toLp] with x hx
    change (psiLp n β₁ : (Fin n → ℝ) → ℝ) x * psi n β₂ x = psi n β₁ x * psi n β₂ x
    rw [show (psiLp n β₁ : (Fin n → ℝ) → ℝ) x = psi n β₁ x from hx]
  rw [h, psi_orthonormal_integral]

/-- Parseval's identity in terms of `psi n β` directly from `torusCell_parseval`. -/
lemma psi_parseval (n : ℕ) {f g : (Fin n → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (torusCell n)))
    (hg : MemLp g 2 (volume.restrict (torusCell n))) :
    HasSum (fun β : BasisIdx n =>
      (∫ x in torusCell n, f x * psi n β x) * (∫ x in torusCell n, g x * psi n β x))
      (∫ x in torusCell n, f x * g x) := by
  obtain ⟨V, hV, hp⟩ := torusCell_parseval n
  -- First identify V = volCell n by testing f = g = 1
  have h1mem : MemLp (fun _ : Fin n → ℝ => (1 : ℝ)) 2 (volume.restrict (torusCell n)) := by
    haveI : IsFiniteMeasure (volume.restrict (torusCell n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact torusCell_volume_lt_top n⟩
    exact memLp_const 1
  have hVeq : V = volCell n := by
    have h1 := hp _ _ h1mem h1mem
    have hzero_term : (fun k : Fin n → ℤ =>
        (∫ x in torusCell n, 1 * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) *
        (∫ x in torusCell n, 1 * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) +
        (∫ x in torusCell n, 1 * Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) *
        (∫ x in torusCell n, 1 * Real.sin (∑ i : Fin n, (k i : ℝ) * x i))) =
        fun k => if k = 0 then (volCell n) ^ 2 else 0 := by
      funext k
      simp only [one_mul, integral_torusCell_cos, integral_torusCell_sin, mul_zero, add_zero]
      split_ifs <;> ring
    rw [hzero_term] at h1
    have hsingle : HasSum (fun k : Fin n → ℤ => if k = 0 then (volCell n) ^ 2 else 0)
        ((volCell n) ^ 2) := hasSum_ite_eq 0 ((volCell n) ^ 2)
    have hu := h1.unique hsingle
    have hint1 : (∫ x in torusCell n, (1 : ℝ) * 1) = volCell n := by
      simp [MeasureTheory.setIntegral_const, Measure.real, torusCell_volume_real]
    rw [hint1] at hu
    have hvpos := volCell_pos n
    have hmul : V * volCell n = volCell n * volCell n := by linarith [sq (volCell n)]
    exact mul_right_cancel₀ hvpos.ne' hmul
  subst hVeq
  let mp : (Fin n → ℤ) → ℝ := fun k =>
    (∫ x in torusCell n, f x * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) *
    (∫ x in torusCell n, g x * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) +
    (∫ x in torusCell n, f x * Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) *
    (∫ x in torusCell n, g x * Real.sin (∑ i : Fin n, (k i : ℝ) * x i))
  have hmp_neg : ∀ k : Fin n → ℤ, mp (-k) = mp k := fun k => by
    unfold mp
    have hcos : ∀ x : Fin n → ℝ,
        Real.cos (∑ i : Fin n, ((-k) i : ℝ) * x i) = Real.cos (∑ i : Fin n, (k i : ℝ) * x i) := by
      intro x
      have : (∑ i : Fin n, ((-k) i : ℝ) * x i) = -(∑ i : Fin n, (k i : ℝ) * x i) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; simp
      rw [this, Real.cos_neg]
    have hsin : ∀ x : Fin n → ℝ,
        Real.sin (∑ i : Fin n, ((-k) i : ℝ) * x i) = -Real.sin (∑ i : Fin n, (k i : ℝ) * x i) := by
      intro x
      have : (∑ i : Fin n, ((-k) i : ℝ) * x i) = -(∑ i : Fin n, (k i : ℝ) * x i) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; simp
      rw [this, Real.sin_neg]
    simp_rw [hcos, hsin, mul_neg, integral_neg, neg_mul_neg]
  have hhp : HasSum (fun k => (volCell n)⁻¹ * mp k) (∫ x in torusCell n, f x * g x) := by
    have h := (hp f g hf hg).mul_left (volCell n)⁻¹
    have hv := (volCell_pos n).ne'
    simpa [mp, inv_mul_cancel_left₀ hv] using h
  have hterm_zero :
      (∫ x in torusCell n, f x * psi n .zero x) * (∫ x in torusCell n, g x * psi n .zero x) =
      (volCell n)⁻¹ * mp 0 := by
    unfold psi mp
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, Real.cos_zero,
      Real.sin_zero, mul_one, mul_zero, integral_zero, add_zero, integral_mul_const]
    calc (∫ x in torusCell n, f x) * normConst n * ((∫ x in torusCell n, g x) * normConst n)
        = (normConst n) ^ 2 * ((∫ x in torusCell n, f x) * (∫ x in torusCell n, g x)) := by ring
      _ = (volCell n)⁻¹ * ((∫ x in torusCell n, f x) * (∫ x in torusCell n, g x)) := by
          rw [normConst_sq]
  have hterm_pair : ∀ (k : Fin n → ℤ) (hk : toLex (0 : Fin n → ℤ) < toLex k),
      (∫ x in torusCell n, f x * psi n (.cos k hk) x) *
      (∫ x in torusCell n, g x * psi n (.cos k hk) x) +
      (∫ x in torusCell n, f x * psi n (.sin k hk) x) *
      (∫ x in torusCell n, g x * psi n (.sin k hk) x) =
      (volCell n)⁻¹ * mp k + (volCell n)⁻¹ * mp (-k) := by
    intro k hk
    rw [hmp_neg k]
    unfold psi mp
    have hmul : ∀ (h : (Fin n → ℝ) → ℝ) (t : (Fin n → ℝ) → ℝ),
        (∫ x in torusCell n, h x * (Real.sqrt 2 * normConst n * t x)) =
        (Real.sqrt 2 * normConst n) * ∫ x in torusCell n, h x * t x := fun h t => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    simp_rw [hmul]
    have hc : (Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n) = 2 * (volCell n)⁻¹ := by
      calc (Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n)
          = (Real.sqrt 2) ^ 2 * (normConst n) ^ 2 := by ring
        _ = 2 * (volCell n)⁻¹ := by rw [Real.sq_sqrt (by norm_num), normConst_sq]
    have hstep :
        (Real.sqrt 2 * normConst n * ∫ x in torusCell n, f x * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) *
        (Real.sqrt 2 * normConst n * ∫ x in torusCell n, g x * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) +
        (Real.sqrt 2 * normConst n * ∫ x in torusCell n, f x * Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) *
        (Real.sqrt 2 * normConst n * ∫ x in torusCell n, g x * Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) =
        ((Real.sqrt 2 * normConst n) * (Real.sqrt 2 * normConst n)) *
        ((∫ x in torusCell n, f x * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) *
         (∫ x in torusCell n, g x * Real.cos (∑ i : Fin n, (k i : ℝ) * x i)) +
         (∫ x in torusCell n, f x * Real.sin (∑ i : Fin n, (k i : ℝ) * x i)) *
         (∫ x in torusCell n, g x * Real.sin (∑ i : Fin n, (k i : ℝ) * x i))) := by ring
    rw [hstep, hc]; ring
  have hs_sq : ∀ {h : (Fin n → ℝ) → ℝ}, MemLp h 2 (volume.restrict (torusCell n)) →
      Summable (fun β : BasisIdx n => (∫ x in torusCell n, h x * psi n β x) ^ 2) := by
    intro h hh
    refine summable_of_sum_le (fun _ => sq_nonneg _) (c := ‖hh.toLp h‖ ^ 2) fun s => ?_
    have hb := (psiLp_orthonormal n).sum_inner_products_le (s := s) (hh.toLp h)
    refine le_trans (le_of_eq ?_) hb
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [real_inner_comm, inner_psiLp_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x hx
    rw [hx]
  have hs_f := hs_sq hf
  have hs_g := hs_sq hg
  let term : BasisIdx n → ℝ := fun β =>
    (∫ x in torusCell n, f x * psi n β x) * (∫ x in torusCell n, g x * psi n β x)
  have hsumm : Summable term := by
    refine Summable.of_norm_bounded (g := fun β =>
      ((∫ x in torusCell n, f x * psi n β x) ^ 2 + (∫ x in torusCell n, g x * psi n β x) ^ 2) / 2)
      ((hs_f.add hs_g).div_const 2) fun β => ?_
    rw [Real.norm_eq_abs]
    dsimp [term]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((∫ x in torusCell n, f x * psi n β x) -
      (∫ x in torusCell n, g x * psi n β x)),
      sq_nonneg ((∫ x in torusCell n, f x * psi n β x) +
      (∫ x in torusCell n, g x * psi n β x))]
  -- Show tsum term = ∫ f * g by comparing partial sums over symmetric boxes `basisUpTo n N`
  have hhas : HasSum term (∑' β, term β) := hsumm.hasSum
  suffices htsum : (∑' β, term β) = ∫ x in torusCell n, f x * g x by
    rwa [htsum] at hhas
  -- Both series converge along the cofinal sequence of boxes N ↦ basisUpTo n N / box N
  let box : ℕ → Finset (Fin n → ℤ) := fun N =>
    Fintype.piFinset fun _ : Fin n => Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hbox_cofinal : Tendsto box atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun k => Finset.univ.sup fun i : Fin n => (k i).natAbs), fun N hN => ?_⟩
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    have h1 : (k i).natAbs ≤ Finset.univ.sup (fun j : Fin n => (k j).natAbs) :=
      Finset.le_sup (f := fun j : Fin n => (k j).natAbs) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin n => (k j).natAbs) ≤
        s.sup (fun l => Finset.univ.sup fun j : Fin n => (l j).natAbs) :=
      Finset.le_sup (f := fun l => Finset.univ.sup fun j : Fin n => (l j).natAbs) hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hbasis_cofinal : Tendsto (basisUpTo n) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup maxFreq, fun N hN => ?_⟩
    intro β hβ
    rw [mem_basisUpTo_iff]
    exact (Finset.le_sup (f := maxFreq) hβ).trans hN
  have hlim1 : Tendsto (fun N => ∑ β ∈ basisUpTo n N, term β) atTop (nhds (∑' β, term β)) :=
    hhas.comp hbasis_cofinal
  have hlim2 : Tendsto (fun N => ∑ k ∈ box N, (volCell n)⁻¹ * mp k) atTop
      (nhds (∫ x in torusCell n, f x * g x)) :=
    hhp.comp hbox_cofinal
  have heq_box : ∀ N, ∑ β ∈ basisUpTo n N, term β = ∑ k ∈ box N, (volCell n)⁻¹ * mp k := by
    intro N
    classical
    let posBox : Finset (Fin n → ℤ) :=
      (box N).filter (fun k => toLex (0 : Fin n → ℤ) < toLex k)
    let negBox : Finset (Fin n → ℤ) :=
      posBox.image (fun k => -k)
    -- Partition box N into {0}, posBox, negBox
    have hpart_box : box N = insert 0 (posBox ∪ negBox) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_union, posBox, negBox, Finset.mem_filter,
        Finset.mem_image]
      constructor
      · intro hk
        by_cases h0 : k = 0
        · exact Or.inl h0
        · by_cases hpos : toLex (0 : Fin n → ℤ) < toLex k
          · exact Or.inr (Or.inl ⟨hk, hpos⟩)
          · right; right
            refine ⟨-k, ⟨?_, ?_⟩, neg_neg k⟩
            · rw [Fintype.mem_piFinset] at hk ⊢
              intro i
              have hi := Finset.mem_Icc.mp (hk i)
              exact Finset.mem_Icc.mpr ⟨by simp; omega, by simp; omega⟩
            · have hlt : toLex k < toLex (0 : Fin n → ℤ) :=
                lt_of_le_of_ne (not_lt.mp hpos) (fun h => h0 (by simpa using h))
              obtain ⟨i, hi_eq, hi_lt⟩ := hlt
              refine ⟨i, fun j hj => ?_, ?_⟩
              · have hkj : k j = (0 : ℤ) := hi_eq j hj
                change (0 : ℤ) = -k j
                omega
              · have hki : k i < (0 : ℤ) := hi_lt
                change (0 : ℤ) < -k i
                omega
      · rintro (rfl | ⟨hk, _⟩ | ⟨l, ⟨hl, _⟩, rfl⟩)
        · rw [Fintype.mem_piFinset]; intro i; exact Finset.mem_Icc.mpr ⟨by simp, by simp⟩
        · exact hk
        · rw [Fintype.mem_piFinset] at hl ⊢
          intro i
          have hi := Finset.mem_Icc.mp (hl i)
          exact Finset.mem_Icc.mpr ⟨by simp only [Pi.neg_apply]; omega,
            by simp only [Pi.neg_apply]; omega⟩
    have h0_not : (0 : Fin n → ℤ) ∉ posBox ∪ negBox := by
      simp only [Finset.mem_union, posBox, negBox, Finset.mem_filter, Finset.mem_image, not_or]
      refine ⟨fun h => lt_irrefl _ h.2, ?_⟩
      rintro ⟨k, ⟨_, hk⟩, hneg⟩
      exact lex_pos_ne_zero hk (neg_eq_zero.mp hneg)
    have hdisj_pn : Disjoint posBox negBox := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [posBox, negBox, Finset.mem_filter, Finset.mem_image] at hk1 hk2
      obtain ⟨l, ⟨_, hl⟩, rfl⟩ := hk2
      exact lex_add_pos hl hk1.2 (add_neg_cancel l)
    rw [hpart_box, Finset.sum_insert h0_not, Finset.sum_union hdisj_pn]
    have hneg_sum : ∑ k ∈ negBox, (volCell n)⁻¹ * mp k =
        ∑ k ∈ posBox, (volCell n)⁻¹ * mp (-k) := by
      dsimp [negBox]
      exact Finset.sum_image (fun a _ b _ h => neg_injective h)
    rw [hneg_sum, ← Finset.sum_add_distrib]
    -- Now expand basisUpTo n N
    let cosSet : Finset (BasisIdx n) :=
      posBox.attach.image fun ⟨k, hk⟩ => BasisIdx.cos k (Finset.mem_filter.mp hk).2
    let sinSet : Finset (BasisIdx n) :=
      posBox.attach.image fun ⟨k, hk⟩ => BasisIdx.sin k (Finset.mem_filter.mp hk).2
    have hbu : basisUpTo n N = insert .zero (cosSet ∪ sinSet) := rfl
    have hz_not : BasisIdx.zero ∉ cosSet ∪ sinSet := by
      simp [cosSet, sinSet]
    have hdisj_cs : Disjoint cosSet sinSet := by
      rw [Finset.disjoint_left]
      intro β h1 h2
      simp only [cosSet, sinSet, Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, heq⟩ := h2
      cases heq
    rw [hbu, Finset.sum_insert hz_not, Finset.sum_union hdisj_cs]
    have hcos_sum : ∑ β ∈ cosSet, term β =
        ∑ k ∈ posBox.attach, term (.cos k.1 (Finset.mem_filter.mp k.2).2) := by
      dsimp [cosSet]
      refine Finset.sum_image ?_
      rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ h
      exact Subtype.ext (by cases h; rfl)
    have hsin_sum : ∑ β ∈ sinSet, term β =
        ∑ k ∈ posBox.attach, term (.sin k.1 (Finset.mem_filter.mp k.2).2) := by
      dsimp [sinSet]
      refine Finset.sum_image ?_
      rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ h
      exact Subtype.ext (by cases h; rfl)
    rw [hcos_sum, hsin_sum, ← Finset.sum_add_distrib]
    change term .zero + _ = _
    rw [show term .zero = (volCell n)⁻¹ * mp 0 from hterm_zero]
    congr 1
    rw [← Finset.sum_attach posBox (fun k => (volCell n)⁻¹ * mp k + (volCell n)⁻¹ * mp (-k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hterm_pair k.1 (Finset.mem_filter.mp k.2).2
  simp_rw [heq_box] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- Countable orthonormal `HilbertBasis` of `Lp ℝ 2 (volume.restrict (torusCell n))`. -/
noncomputable def torusHilbertBasis (n : ℕ) :
    HilbertBasis (BasisIdx n) ℝ (Lp ℝ 2 (volume.restrict (torusCell n))) :=
  HilbertBasis.mkOfOrthogonalEqBot (psiLp_orthonormal n) (by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hzero : ∀ β : BasisIdx n, ∫ x in torusCell n, (f : (Fin n → ℝ) → ℝ) x * psi n β x = 0 := by
      intro β
      have h1 : ⟪psiLp n β, f⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hf (psiLp n β) (Submodule.subset_span ⟨β, rfl⟩)
      rw [real_inner_comm, inner_psiLp_eq] at h1
      exact h1
    have hpars := psi_parseval n (Lp.memLp f) (Lp.memLp f)
    simp_rw [hzero, mul_zero] at hpars
    have hint0 : ∫ x in torusCell n, (f : (Fin n → ℝ) → ℝ) x * (f : (Fin n → ℝ) → ℝ) x = 0 :=
      hpars.unique hasSum_zero
    have hnorm0 : ‖f‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simpa only [RCLike.inner_apply, conj_trivial] using hint0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

lemma torusHilbertBasis_apply (n : ℕ) (β : BasisIdx n) :
    torusHilbertBasis n β = psiLp n β := by
  simp [torusHilbertBasis]

/-! ## 5. Countable `HilbertBasis` on `torusCell n ×ˢ Ioo 0 1` -/

/-- Measurable equivalence `(Fin n → ℝ) × ℝ ≃ᵐ (Fin (n + 1) → ℝ)` mapping `Ioo 0 1` onto `Ioo (-π) π`. -/
noncomputable def cylToCellMap (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
  let e₁ : ℝ ≃ᵐ ℝ :=
    (MeasurableEquiv.mulLeft₀ (2 * Real.pi) (by positivity)).trans
      (MeasurableEquiv.addRight (-Real.pi))
  ((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr e₁).trans
    (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm)

lemma cylToCellMap_measure (n : ℕ) :
    Measure.map (cylToCellMap n) (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (torusCell (n + 1)) := by
  let e₁ : ℝ ≃ᵐ ℝ :=
    (MeasurableEquiv.mulLeft₀ (2 * Real.pi) (by positivity)).trans
      (MeasurableEquiv.addRight (-Real.pi))
  have he₁_apply : ∀ t : ℝ, e₁ t = 2 * Real.pi * t - Real.pi := fun t => by
    simp [e₁, sub_eq_add_neg]
  have he₁_map : Measure.map e₁ (volume : Measure ℝ) = ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume := by
    have h1 : Measure.map (fun t : ℝ => 2 * Real.pi * t) volume =
        ENNReal.ofReal |(2 * Real.pi)⁻¹| • volume :=
      Real.map_volume_mul_left (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have h2 : Measure.map (fun t : ℝ => t + (-Real.pi)) volume = volume :=
      measurePreserving_add_right volume (-Real.pi) |>.map_eq
    have heq : (e₁ : ℝ → ℝ) = (fun t => t + (-Real.pi)) ∘ (fun t => 2 * Real.pi * t) := rfl
    have hm1 : Measurable (fun t : ℝ => t + (-Real.pi)) := measurable_id.add_const (-Real.pi)
    have hm2 : Measurable (fun t : ℝ => 2 * Real.pi * t) := measurable_const.mul measurable_id
    rw [heq, ← Measure.map_map hm1 hm2, h1, Measure.map_smul (hf := hm1.aemeasurable), h2,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))]
  have he₁_image : e₁ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-Real.pi) Real.pi := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioo, he₁_apply]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨(y + Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
      · exact div_pos (by linarith) (by positivity)
      · rw [div_lt_one (by positivity)]; linarith
      · have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hne]; ring
  let e_swap : (Fin n → ℝ) × ℝ ≃ᵐ ℝ × (Fin n → ℝ) := MeasurableEquiv.prodComm
  let e_snoc : ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n + 1) → ℝ) := cylToCellMap n
  have hmap_vol : Measure.map e_snoc (volume : Measure ((Fin n → ℝ) × ℝ)) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) • (volume : Measure (Fin (n + 1) → ℝ)) := by
    have hmp1 : Measure.map ((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr e₁)
        (volume : Measure ((Fin n → ℝ) × ℝ)) =
        ENNReal.ofReal ((2 * Real.pi)⁻¹) • (volume : Measure ((Fin n → ℝ) × ℝ)) := by
      rw [Measure.volume_eq_prod]
      change Measure.map (Prod.map id e₁) (volume.prod volume) = _
      rw [← Measure.map_prod_map _ _ measurable_id e₁.measurable, Measure.map_id, he₁_map,
        Measure.prod_smul_right]
    have hmp2 : MeasurePreserving e_swap (volume : Measure ((Fin n → ℝ) × ℝ))
        (volume : Measure (ℝ × (Fin n → ℝ))) := Measure.measurePreserving_swap
    have hmp3 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
        (volume : Measure (ℝ × (Fin n → ℝ))) (volume : Measure (Fin (n + 1) → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
    have hcomp : (e_snoc : (Fin n → ℝ) × ℝ → (Fin (n + 1) → ℝ)) =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm ∘
          (e_swap ∘ ((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr e₁)) := rfl
    have hm_a : Measurable ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm.measurable
    have hm_b : Measurable e_swap := e_swap.measurable
    have hm_c : Measurable ((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr e₁) :=
      ((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr e₁).measurable
    rw [hcomp, ← Measure.map_map hm_a (hm_b.comp hm_c), ← Measure.map_map hm_b hm_c,
      hmp1, Measure.map_smul (hf := hm_b.aemeasurable), hmp2.map_eq,
      Measure.map_smul (hf := hm_a.aemeasurable), hmp3.map_eq]
  have he_snoc_apply : ∀ (x : Fin n → ℝ) (t : ℝ),
      e_snoc (x, t) = Fin.insertNth (Fin.last n) (e₁ t) x := fun x t => rfl
  have hpre : e_snoc '' (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) =
      Set.pi Set.univ (Fin.snoc (fun _ : Fin n => Set.Ioc (-Real.pi) Real.pi)
        (Set.Ioo (-Real.pi) Real.pi)) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      intro i _
      rw [he_snoc_apply]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.insertNth_apply_same, Fin.snoc_last]
        rw [← he₁_image]
        exact ⟨t, ht, rfl⟩
      · simp only [Fin.snoc_castSucc]
        have hsucc : j.castSucc = (Fin.last n).succAbove j := by simp [Fin.succAbove]
        rw [hsucc, Fin.insertNth_apply_succAbove]
        exact hx j (Set.mem_univ j)
    · intro hy
      let x : Fin n → ℝ := fun j => y j.castSucc
      have hx : x ∈ torusCell n := fun j _ => by
        have h := hy j.castSucc (Set.mem_univ _)
        simpa [Fin.snoc_castSucc] using h
      have hlast : y (Fin.last n) ∈ Set.Ioo (-Real.pi) Real.pi := by
        have h := hy (Fin.last n) (Set.mem_univ _)
        simpa [Fin.snoc_last] using h
      rw [← he₁_image] at hlast
      obtain ⟨t, ht, hteq⟩ := hlast
      refine ⟨(x, t), ⟨hx, ht⟩, ?_⟩
      rw [he_snoc_apply]
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hteq
      · have hsucc : j.castSucc = (Fin.last n).succAbove j := by simp [Fin.succAbove]
        rw [hsucc, Fin.insertNth_apply_succAbove]
        dsimp [x]
        rw [hsucc]
  have hae_eq : (Set.pi Set.univ (Fin.snoc (fun _ : Fin n => Set.Ioc (-Real.pi) Real.pi)
      (Set.Ioo (-Real.pi) Real.pi)) : Set (Fin (n + 1) → ℝ)) =ᵐ[volume] torusCell (n + 1) := by
    unfold torusCell
    have hdiff_sub :
        symmDiff (Set.pi Set.univ (Fin.snoc (fun _ : Fin n => Set.Ioc (-Real.pi) Real.pi)
          (Set.Ioo (-Real.pi) Real.pi)))
          (Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Ioc (-Real.pi) Real.pi)) ⊆
        {y : Fin (n + 1) → ℝ | y (Fin.last n) = Real.pi} := by
      intro y hy
      simp only [Set.mem_symmDiff, Set.mem_pi, Set.mem_univ, forall_const] at hy
      rcases hy with ⟨hA, hnotB⟩ | ⟨hB, hnotA⟩
      · exfalso
        apply hnotB
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Set.Ioo_subset_Ioc_self (by simpa [Fin.snoc_last] using hA (Fin.last n))
        · simpa [Fin.snoc_castSucc] using hA j.castSucc
      · by_contra hne
        apply hnotA
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          have h := hB (Fin.last n)
          exact ⟨h.1, lt_of_le_of_ne h.2 hne⟩
        · simpa [Fin.snoc_castSucc] using hB j.castSucc
    rw [ae_eq_set]
    have hzero : volume {y : Fin (n + 1) → ℝ | y (Fin.last n) = Real.pi} = 0 := by
      have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
      have hset : {y : Fin (n + 1) → ℝ | y (Fin.last n) = Real.pi} =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)) ⁻¹'
            ({Real.pi} ×ˢ Set.univ) := by
        ext y; simp
      rw [hset, hmp.measure_preimage (by measurability), Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hsymm0 : volume (symmDiff
        (Set.pi Set.univ (Fin.snoc (fun _ : Fin n => Set.Ioc (-Real.pi) Real.pi)
          (Set.Ioo (-Real.pi) Real.pi)))
        (Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Ioc (-Real.pi) Real.pi))) = 0 :=
      measure_mono_null hdiff_sub hzero
    exact ⟨measure_mono_null Set.subset_union_left hsymm0,
      measure_mono_null Set.subset_union_right hsymm0⟩
  have hmeas_img : MeasurableSet (e_snoc '' (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    rw [hpre]
    exact MeasurableSet.univ_pi fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
  have hres_eq : Measure.map e_snoc (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) =
      (Measure.map e_snoc volume).restrict (e_snoc '' (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    ext s hs
    rw [Measure.map_apply e_snoc.measurable hs, Measure.restrict_apply (e_snoc.measurable hs),
      Measure.restrict_apply hs, Measure.map_apply e_snoc.measurable (hs.inter hmeas_img)]
    congr 1
    ext p
    simp [Set.mem_inter_iff, Set.mem_preimage, e_snoc.injective.mem_set_image]
  change Measure.map e_snoc _ = _
  rw [hres_eq, hmap_vol, Measure.restrict_smul, hpre, Measure.restrict_congr_set hae_eq]

/-- Pulled-back orthonormal basis functions on `torusCell n ×ˢ Ioo 0 1`. -/
noncomputable def cylPsi (n : ℕ) (β : BasisIdx (n + 1)) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * psi (n + 1) β (cylToCellMap n p)

lemma cylPsi_memLp (n : ℕ) (β : BasisIdx (n + 1)) :
    MemLp (cylPsi n β) 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top (torusCell_volume_lt_top n) ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound ?_ (Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * normConst (n + 1))) ?_
  · exact ((psi_contDiff (n + 1) β).continuous.measurable.comp
      (cylToCellMap n).measurable).const_mul _ |>.aestronglyMeasurable
  · filter_upwards with p
    dsimp [cylPsi]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (psi_bound (n + 1) β (cylToCellMap n p)) (by positivity)

/-- Pulled-back basis vector in `Lp ℝ 2 (volume.restrict (torusCell n ×ˢ Ioo 0 1))`. -/
noncomputable def cylPsiLp (n : ℕ) (β : BasisIdx (n + 1)) :
    Lp ℝ 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)) :=
  (cylPsi_memLp n β).toLp (cylPsi n β)

lemma cylPsiLp_orthonormal (n : ℕ) : Orthonormal ℝ (cylPsiLp n) := by
  let e := cylToCellMap n
  have hmap := cylToCellMap_measure n
  let μ := volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)
  let ν := volume.restrict (torusCell (n + 1))
  have hc_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint_transfer : ∀ g : (Fin (n + 1) → ℝ) → ℝ, Integrable g ν →
      ∫ p, g (e p) ∂μ = (2 * Real.pi)⁻¹ * ∫ y, g y ∂ν := by
    intro g hg
    have hg_map : Integrable g (Measure.map e μ) := by
      rw [hmap]
      exact hg.smul_measure ENNReal.ofReal_ne_top
    have heq := integral_map e.measurable.aemeasurable hg_map.aestronglyMeasurable
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at heq
    simpa [smul_eq_mul] using heq.symm
  rw [orthonormal_iff_ite]
  intro β₁ β₂
  rw [L2.inner_def]
  have h1 : (∫ p, ⟪(cylPsiLp n β₁ : ((Fin n → ℝ) × ℝ) → ℝ) p,
      (cylPsiLp n β₂ : ((Fin n → ℝ) × ℝ) → ℝ) p⟫_ℝ ∂μ) =
      (2 * Real.pi) * ∫ p, psi (n + 1) β₁ (e p) * psi (n + 1) β₂ (e p) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(cylPsi_memLp n β₁).coeFn_toLp, (cylPsi_memLp n β₂).coeFn_toLp] with p hp1 hp2
    change (cylPsiLp n β₂ : ((Fin n → ℝ) × ℝ) → ℝ) p *
        (cylPsiLp n β₁ : ((Fin n → ℝ) × ℝ) → ℝ) p = _
    rw [show (cylPsiLp n β₁ : ((Fin n → ℝ) × ℝ) → ℝ) p = cylPsi n β₁ p from hp1,
      show (cylPsiLp n β₂ : ((Fin n → ℝ) × ℝ) → ℝ) p = cylPsi n β₂ p from hp2]
    dsimp [cylPsi]
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt hc_pos.le
    have hmul : (Real.sqrt (2 * Real.pi) * psi (n + 1) β₂ (e p)) *
        (Real.sqrt (2 * Real.pi) * psi (n + 1) β₁ (e p)) =
        (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
          (psi (n + 1) β₁ (e p) * psi (n + 1) β₂ (e p)) := by ring
    rw [hmul, hsq]
  have hint_prod : Integrable (fun y => psi (n + 1) β₁ y * psi (n + 1) β₂ y) ν :=
    (psi_memLp (n + 1) β₁).integrable_mul (psi_memLp (n + 1) β₂)
  rw [h1, hint_transfer _ hint_prod]
  have hcancel : (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ y, psi (n + 1) β₁ y * psi (n + 1) β₂ y ∂ν) =
      ∫ y in torusCell (n + 1), psi (n + 1) β₁ y * psi (n + 1) β₂ y := by
    dsimp [ν]
    field_simp [hc_pos.ne']
  rw [hcancel, psi_orthonormal_integral]

lemma cylPsiLp_orthogonal_eq_bot (n : ℕ) :
    (Submodule.span ℝ (Set.range (cylPsiLp n)))ᗮ = ⊥ := by
  let e := cylToCellMap n
  have hmap := cylToCellMap_measure n
  let μ := volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)
  let ν := volume.restrict (torusCell (n + 1))
  have hc_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint_transfer : ∀ g : (Fin (n + 1) → ℝ) → ℝ, Integrable g ν →
      ∫ p, g (e p) ∂μ = (2 * Real.pi)⁻¹ * ∫ y, g y ∂ν := by
    intro g hg
    have hg_map : Integrable g (Measure.map e μ) := by
      rw [hmap]
      exact hg.smul_measure ENNReal.ofReal_ne_top
    have heq := integral_map e.measurable.aemeasurable hg_map.aestronglyMeasurable
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at heq
    simpa [smul_eq_mul] using heq.symm
  rw [Submodule.eq_bot_iff]
  intro f hf
  let g : (Fin (n + 1) → ℝ) → ℝ := fun y =>
    (Real.sqrt (2 * Real.pi))⁻¹ * (f : ((Fin n → ℝ) × ℝ) → ℝ) (e.symm y)
  have hmap_symm : Measure.map e.symm ν = ENNReal.ofReal (2 * Real.pi) • μ := by
    have hinv : Measure.map e.symm (Measure.map e μ) = μ := by
      rw [Measure.map_map e.symm.measurable e.measurable]
      simp
    rw [hmap, Measure.map_smul (hf := e.symm.measurable.aemeasurable)] at hinv
    calc Measure.map e.symm ν
        = ENNReal.ofReal (2 * Real.pi) • (ENNReal.ofReal (2 * Real.pi)⁻¹ • Measure.map e.symm ν) := by
            rw [smul_smul, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
              ENNReal.ofReal_one, one_smul]
      _ = ENNReal.ofReal (2 * Real.pi) • μ := by rw [hinv]
  have hf_mem : MemLp (f : ((Fin n → ℝ) × ℝ) → ℝ) 2 μ := Lp.memLp f
  have hg_mem : MemLp g 2 ν := by
    have hmeas : AEStronglyMeasurable (fun y => (f : ((Fin n → ℝ) × ℝ) → ℝ) (e.symm y)) ν := by
      have h1 : AEStronglyMeasurable (f : ((Fin n → ℝ) × ℝ) → ℝ) (Measure.map e.symm ν) := by
        rw [hmap_symm]
        exact hf_mem.aestronglyMeasurable.mono_ac (Measure.smul_absolutelyContinuous)
      exact h1.comp_measurable e.symm.measurable
    have hsq_int : Integrable (fun y => ‖(f : ((Fin n → ℝ) × ℝ) → ℝ) (e.symm y)‖ ^ 2) ν := by
      have hsq_base : Integrable (fun p => ‖(f : ((Fin n → ℝ) × ℝ) → ℝ) p‖ ^ 2) μ := by
        have hm := hf_mem.integrable_mul hf_mem
        exact hm.congr (Eventually.of_forall fun p => by
          change (f : ((Fin n → ℝ) × ℝ) → ℝ) p * (f : ((Fin n → ℝ) × ℝ) → ℝ) p =
            ‖(f : ((Fin n → ℝ) × ℝ) → ℝ) p‖ ^ 2
          rw [Real.norm_eq_abs, sq_abs, sq])
      have hsq_μ : Integrable (fun p => ‖(f : ((Fin n → ℝ) × ℝ) → ℝ) p‖ ^ 2) (Measure.map e.symm ν) := by
        rw [hmap_symm]
        exact hsq_base.smul_measure ENNReal.ofReal_ne_top
      exact (integrable_map_measure hsq_μ.aestronglyMeasurable e.symm.measurable.aemeasurable).mp hsq_μ
    have hbase : MemLp (fun y => (f : ((Fin n → ℝ) × ℝ) → ℝ) (e.symm y)) 2 ν :=
      (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int
    exact hbase.const_mul _
  have hg_zero : ∀ β : BasisIdx (n + 1), ∫ y in torusCell (n + 1), g y * psi (n + 1) β y = 0 := by
    intro β
    have h0 : ⟪cylPsiLp n β, f⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf (cylPsiLp n β) (Submodule.subset_span ⟨β, rfl⟩)
    rw [real_inner_comm, L2.inner_def] at h0
    have h1 : ∫ p, (f : ((Fin n → ℝ) × ℝ) → ℝ) p * (Real.sqrt (2 * Real.pi) * psi (n + 1) β (e p)) ∂μ = 0 := by
      have heq_int : ∫ p, (f : ((Fin n → ℝ) × ℝ) → ℝ) p * (Real.sqrt (2 * Real.pi) * psi (n + 1) β (e p)) ∂μ =
          ∫ p, ⟪(f : ((Fin n → ℝ) × ℝ) → ℝ) p, (cylPsiLp n β : ((Fin n → ℝ) × ℝ) → ℝ) p⟫_ℝ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(cylPsi_memLp n β).coeFn_toLp] with p hp
        change (f : ((Fin n → ℝ) × ℝ) → ℝ) p * cylPsi n β p =
          (cylPsiLp n β : ((Fin n → ℝ) × ℝ) → ℝ) p * (f : ((Fin n → ℝ) × ℝ) → ℝ) p
        rw [show (cylPsiLp n β : ((Fin n → ℝ) × ℝ) → ℝ) p = cylPsi n β p from hp, mul_comm]
      exact heq_int.trans h0
    have h2 : ∫ y, g y * psi (n + 1) β y ∂ν =
        ∫ p, (f : ((Fin n → ℝ) × ℝ) → ℝ) p * (Real.sqrt (2 * Real.pi) * psi (n + 1) β (e p)) ∂μ := by
      have hint_g : Integrable (fun y => g y * psi (n + 1) β y) ν :=
        hg_mem.integrable_mul (psi_memLp (n + 1) β)
      have htr := hint_transfer (fun y => g y * psi (n + 1) β y) hint_g
      have hsimp : ∀ p, g (e p) * psi (n + 1) β (e p) =
          (2 * Real.pi)⁻¹ * ((f : ((Fin n → ℝ) × ℝ) → ℝ) p * (Real.sqrt (2 * Real.pi) * psi (n + 1) β (e p))) := by
        intro p
        dsimp [g]
        simp only [MeasurableEquiv.symm_apply_apply]
        have hsq : (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi) := by
          have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
          field_simp [hne, hc_pos.ne']
          exact (Real.sq_sqrt hc_pos.le).symm
        rw [hsq]; ring
      simp_rw [hsimp, integral_const_mul] at htr
      exact mul_left_cancel₀ (inv_ne_zero hc_pos.ne') htr.symm
    exact h2.trans h1
  have hpars := psi_parseval (n + 1) hg_mem hg_mem
  simp_rw [hg_zero, mul_zero] at hpars
  have hg_sq0 : ∫ y, g y * g y ∂ν = 0 := hpars.unique hasSum_zero
  have hf_sq0 : ∫ p, (f : ((Fin n → ℝ) × ℝ) → ℝ) p * (f : ((Fin n → ℝ) × ℝ) → ℝ) p ∂μ = 0 := by
    have hint_gg : Integrable (fun y => g y * g y) ν := hg_mem.integrable_mul hg_mem
    have htr := hint_transfer (fun y => g y * g y) hint_gg
    rw [hg_sq0, mul_zero] at htr
    have hsimp : ∀ p, g (e p) * g (e p) =
        (2 * Real.pi)⁻¹ * ((f : ((Fin n → ℝ) × ℝ) → ℝ) p * (f : ((Fin n → ℝ) × ℝ) → ℝ) p) := by
      intro p
      dsimp [g]
      simp only [MeasurableEquiv.symm_apply_apply]
      have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hc_pos.le]
      have hstep : ((Real.sqrt (2 * Real.pi))⁻¹ * (f : ((Fin n → ℝ) × ℝ) → ℝ) p) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * (f : ((Fin n → ℝ) × ℝ) → ℝ) p) =
          ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            ((f : ((Fin n → ℝ) × ℝ) → ℝ) p * (f : ((Fin n → ℝ) × ℝ) → ℝ) p) := by ring
      rw [hstep, hsq]
    simp_rw [hsimp, integral_const_mul] at htr
    exact (mul_eq_zero.mp htr).resolve_left (inv_ne_zero hc_pos.ne')
  have hnorm0 : ‖f‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simpa only [RCLike.inner_apply, conj_trivial] using hf_sq0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

/-- Countable orthonormal `HilbertBasis` of
`Lp ℝ 2 (volume.restrict (torusCell n ×ˢ Set.Ioo 0 1))`. -/
noncomputable def cylinder01HilbertBasis (n : ℕ) :
    HilbertBasis (BasisIdx (n + 1)) ℝ
      (Lp ℝ 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot (cylPsiLp_orthonormal n) (cylPsiLp_orthogonal_eq_bot n)

/-! ## 6. Periodic Integration by Parts & Parseval Distributional Helpers -/

/-- Periodic integration by parts on `torusCell n` for smooth `2π`-periodic functions. -/
lemma torusCell_ibp {n : ℕ} (j : Fin n) {f g : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_per : IsPeriodic2Pi n f)
    (hg : ContDiff ℝ ∞ g) (hg_per : IsPeriodic2Pi n g) :
    ∫ x in torusCell n, partialX f j x * g x =
      -(∫ x in torusCell n, f x * partialX g j x) := by
  -- Use `∫_(-π)^π ∂_j (f * g) = 0` via 1D FTC + Fubini!
  suffices h0 : ∫ x in torusCell n, (partialX f j x * g x + f x * partialX g j x) = 0 by
    have hfin : volume (torusCell n) < ⊤ := torusCell_volume_lt_top n
    have hcomp_cont : Continuous (fun x => partialX f j x * g x) := by
      have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by decide)
      have h2 : Continuous (partialX f j) := h1.clm_apply continuous_const
      exact h2.mul hg.continuous
    have hcomp_cont2 : Continuous (fun x => f x * partialX g j x) := by
      have h1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by decide)
      have h2 : Continuous (partialX g j) := h1.clm_apply continuous_const
      exact hf.continuous.mul h2
    have hcompact : IsCompact (closure (torusCell n)) := by
      have hsub : torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
        fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
        (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))
    have hi1 : IntegrableOn (fun x => partialX f j x * g x) (torusCell n) volume :=
      (hcomp_cont.continuousOn.integrableOn_compact hcompact).mono_set subset_closure
    have hi2 : IntegrableOn (fun x => f x * partialX g j x) (torusCell n) volume :=
      (hcomp_cont2.continuousOn.integrableOn_compact hcompact).mono_set subset_closure
    rw [integral_add hi1 hi2] at h0
    linarith
  let h : (Fin n → ℝ) → ℝ := fun x => f x * g x
  have hprod_deriv : ∀ x, partialX h j x = partialX f j x * g x + f x * partialX g j x := fun x => by
    unfold partialX h
    have hfd := ((hf.differentiable (by decide) x).hasFDerivAt.mul
      (hg.differentiable (by decide) x).hasFDerivAt).fderiv
    change fderiv ℝ (f * g) x (Pi.single j (1 : ℝ)) = _
    rw [hfd]
    simp [mul_comm]
    ring
  simp_rw [← hprod_deriv]
  cases n with
  | zero => exact j.elim0
  | succ m =>
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
    have hpre : e ⁻¹' torusCell (m + 1) = Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell m := by
      ext ⟨t, y⟩
      simp only [Set.mem_preimage, Set.mem_prod, torusCell, Set.mem_pi, Set.mem_univ, forall_const,
        e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      constructor
      · intro hx
        refine ⟨by simpa using hx j, fun i => ?_⟩
        simpa [Fin.insertNth_apply_succAbove] using hx (j.succAbove i)
      · rintro ⟨ht, hy⟩ i
        refine j.succAboveCases ?_ (fun k => ?_) i
        · simpa using ht
        · simpa [Fin.insertNth_apply_succAbove] using hy k
    have hmp_res : MeasurePreserving e
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell m))
        (volume.restrict (torusCell (m + 1))) := by
      rw [← hpre]
      exact hmp.restrict_preimage_emb e.measurableEmbedding _
    rw [← hmp_res.integral_comp e.measurableEmbedding (fun x => partialX h j x)]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hcont_dh : Continuous (fun p : ℝ × (Fin m → ℝ) => partialX h j (e p)) := by
      have hh : ContDiff ℝ ∞ h := hf.mul hg
      have h1 : Continuous (partialX h j) :=
        (hh.continuous_fderiv (by decide)).clm_apply continuous_const
      have he_cont : Continuous e := by
        dsimp [e]
        exact continuous_pi fun i => by
          refine j.succAboveCases ?_ (fun k => ?_) i
          · simpa using continuous_fst
          · have hfn : (fun p : ℝ × (Fin m → ℝ) =>
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm p (j.succAbove k)) =
                fun p => p.2 k := by
              funext p; exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℝ) j p.1 p.2 k
            rw [hfn]
            exact (continuous_apply k).comp continuous_snd
      exact h1.comp he_cont
    have hcomp_prod : IsCompact (closure (Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell m)) := by
      have hsub : Set.Ioc (-Real.pi) Real.pi ×ˢ torusCell m ⊆
          Set.Icc (-Real.pi) Real.pi ×ˢ Set.pi Set.univ (fun _ : Fin m => Set.Icc (-Real.pi) Real.pi) :=
        Set.prod_mono Set.Ioc_subset_Icc_self
          (fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i)))
      exact (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)).of_isClosed_subset
        isClosed_closure (closure_minimal hsub
          (isClosed_Icc.prod (isClosed_set_pi fun _ _ => isClosed_Icc)))
    have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => partialX h j (e p))
        ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod (volume.restrict (torusCell m))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hcont_dh.continuousOn.integrableOn_compact hcomp_prod).mono_set subset_closure
    rw [integral_prod_symm _ hint_prod]
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun y => ?_
    change ∫ t in Set.Ioc (-Real.pi) Real.pi, partialX h j (e (t, y)) = 0
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have hderiv_1d : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun s => h (e (s, y))) (partialX h j (e (t, y))) t := by
      intro t _
      have hh_diff : DifferentiableAt ℝ h (e (t, y)) := (hf.mul hg).differentiable (by decide) _
      have hpath : HasDerivAt (fun s : ℝ => e (s, y)) (Pi.single j (1 : ℝ)) t := by
        rw [hasDerivAt_pi]
        intro i
        refine j.succAboveCases ?_ (fun k => ?_) i
        · have heq : (fun s : ℝ => e (s, y) j) = id := by funext s; simp [e]
          rw [heq, Pi.single_eq_same]
          exact hasDerivAt_id t
        · have heq : (fun s : ℝ => e (s, y) (j.succAbove k)) = fun _ => y k := by
            funext s; exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℝ) j s y k
          rw [heq, Pi.single_eq_of_ne (Fin.succAbove_ne j k)]
          exact hasDerivAt_const t (y k)
      exact hh_diff.hasFDerivAt.comp_hasDerivAt t hpath
    have hint_1d : IntervalIntegrable (fun t => partialX h j (e (t, y))) volume (-Real.pi) Real.pi :=
      (hcont_dh.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_1d hint_1d]
    have hshift : e (Real.pi, y) = fun i =>
        e (-Real.pi, y) i + 2 * Real.pi * ((Pi.single (M := fun _ => ℤ) j (1 : ℤ) i : ℤ) : ℝ) := by
      funext i
      refine j.succAboveCases ?_ (fun k => ?_) i
      · simp [e]; ring
      · simp [e, Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne j k)]
    have hper_h : h (e (Real.pi, y)) = h (e (-Real.pi, y)) := by
      dsimp [h]
      rw [hshift, hf_per, hg_per]
    rw [hper_h, sub_self]

/-- Parseval equivalence for distributional spatial gradients: checking the weak derivative
identity on the countable basis `psi n β` implies it for every smooth `2π`-periodic `φ`. -/
lemma distributional_grad_of_basis {n : ℕ} {u D : (Fin n → ℝ) → ℝ} (j : Fin n)
    (hu : MemLp u 2 (volume.restrict (torusCell n)))
    (hD : MemLp D 2 (volume.restrict (torusCell n)))
    (hbasis : ∀ β : BasisIdx n,
      ∫ x in torusCell n, D x * psi n β x =
        -(∫ x in torusCell n, u x * partialX (psi n β) j x)) :
    ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → IsPeriodic2Pi n φ →
      ∫ x in torusCell n, D x * φ x =
        -(∫ x in torusCell n, u x * partialX φ j x) := by
  intro φ hφ hφ_per
  have hfin : volume (torusCell n) < ⊤ := torusCell_volume_lt_top n
  have hcompact : IsCompact (closure (torusCell n)) := by
    have hsub : torusCell n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-Real.pi) Real.pi) :=
      fun x hx i _ => Set.Ioc_subset_Icc_self (hx i (Set.mem_univ i))
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))
  have hφ_mem : MemLp φ 2 (volume.restrict (torusCell n)) := by
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have : IsFiniteMeasure (volume.restrict (torusCell n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    have hmeas_cell : MeasurableSet (torusCell n) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    exact MemLp.of_bound hφ.continuous.aestronglyMeasurable C
      ((ae_restrict_mem hmeas_cell).mono fun x hx =>
        hC x (subset_closure hx))
  have hdφ_cont : Continuous (partialX φ j) :=
    (hφ.continuous_fderiv (by decide)).clm_apply continuous_const
  have hdφ_mem : MemLp (partialX φ j) 2 (volume.restrict (torusCell n)) := by
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hdφ_cont.continuousOn
    have : IsFiniteMeasure (volume.restrict (torusCell n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    have hmeas_cell : MeasurableSet (torusCell n) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    exact MemLp.of_bound hdφ_cont.aestronglyMeasurable C
      ((ae_restrict_mem hmeas_cell).mono fun x hx =>
        hC x (subset_closure hx))
  have hP1 := psi_parseval n hD hφ_mem
  have hP2 := (psi_parseval n hu hdφ_mem).neg
  -- Reindex `hP1` via the involution `flipIdx`!
  have hterm : ∀ β : BasisIdx n,
      (∫ x in torusCell n, D x * psi n β x) * (∫ x in torusCell n, φ x * psi n β x) =
      -((∫ x in torusCell n, u x * psi n (flipIdx β) x) *
        (∫ x in torusCell n, partialX φ j x * psi n (flipIdx β) x)) := by
    intro β
    rw [hbasis β]
    simp_rw [partialX_psi]
    have h1 : (∫ x in torusCell n, u x * (freqCoeff β j * psi n (flipIdx β) x)) =
        freqCoeff β j * ∫ x in torusCell n, u x * psi n (flipIdx β) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h2 : (∫ x in torusCell n, partialX φ j x * psi n (flipIdx β) x) =
        -(∫ x in torusCell n, φ x * partialX (psi n (flipIdx β)) j x) :=
      torusCell_ibp j hφ hφ_per (psi_contDiff n (flipIdx β)) (psi_periodic n (flipIdx β))
    simp_rw [partialX_psi, flipIdx_involutive n β, freqCoeff_flipIdx] at h2
    have h3 : (∫ x in torusCell n, φ x * (-freqCoeff β j * psi n β x)) =
        -freqCoeff β j * ∫ x in torusCell n, φ x * psi n β x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [h3] at h2
    rw [h1, h2]
    ring
  simp_rw [hterm] at hP1
  have hP2' : HasSum (fun β : BasisIdx n =>
      -((∫ x in torusCell n, u x * psi n (flipIdx β) x) *
        (∫ x in torusCell n, partialX φ j x * psi n (flipIdx β) x)))
      (-(∫ x in torusCell n, u x * partialX φ j x)) := by
    let eFlip : BasisIdx n ≃ BasisIdx n :=
      { toFun := flipIdx, invFun := flipIdx,
        left_inv := flipIdx_involutive n, right_inv := flipIdx_involutive n }
    exact (eFlip.hasSum_iff).mpr hP2
  exact hP1.unique hP2'

/-- Time-integrated Parseval identity on `torusCell n ×ˢ Ioo 0 1` in terms of `psi n β`. -/
lemma parseval_time_basis {n : ℕ} {f g : (Fin n → ℝ) × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1))) :
    HasSum (fun β : BasisIdx n =>
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (∫ x in torusCell n, f (x, t) * psi n β x) *
        (∫ x in torusCell n, g (x, t) * psi n β x))
      (∫ p in torusCell n ×ˢ Set.Ioo (0 : ℝ) 1, f p * g p) := by
  classical
  let μx := volume.restrict (torusCell n)
  let μt := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hprod_eq : volume.restrict (torusCell n ×ˢ Set.Ioo (0 : ℝ) 1) = μx.prod μt := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [hprod_eq] at hf hg ⊢
  have hff : Integrable (fun p => f p * f p) (μx.prod μt) := hf.integrable_mul hf
  have hgg : Integrable (fun p => g p * g p) (μx.prod μt) := hg.integrable_mul hg
  have hfg : Integrable (fun p => f p * g p) (μx.prod μt) := hf.integrable_mul hg
  have hslice_mem : ∀ {h : (Fin n → ℝ) × ℝ → ℝ}, MemLp h 2 (μx.prod μt) →
      ∀ᵐ t ∂μt, MemLp (fun x => h (x, t)) 2 μx := by
    intro h hh
    have hhh : Integrable (fun p => h p * h p) (μx.prod μt) := hh.integrable_mul hh
    have h1 : ∀ᵐ t ∂μt, Integrable (fun x => h (x, t) * h (x, t)) μx := hhh.prod_left_ae
    have h2 : ∀ᵐ t ∂μt, AEStronglyMeasurable (fun x => h (x, t)) μx := by
      have hswap : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) => h (p.2, p.1)) (μt.prod μx) :=
        hh.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving
      exact hswap.prodMk_left
    filter_upwards [h1, h2] with t ht1 ht2
    refine (memLp_two_iff_integrable_sq_norm ht2).mpr ?_
    simpa [Real.norm_eq_abs, sq] using ht1
  have hslice_f := hslice_mem hf
  have hslice_g := hslice_mem hg
  let proj : ((Fin n → ℝ) × ℝ → ℝ) → BasisIdx n → ℝ → ℝ :=
    fun h β t => ∫ x, h (x, t) * psi n β x ∂μx
  have hproj_mem : ∀ {h : (Fin n → ℝ) × ℝ → ℝ} (_ : MemLp h 2 (μx.prod μt)) (β : BasisIdx n),
      MemLp (proj h β) 2 μt := by
    intro h hh β
    have : IsFiniteMeasure μt := ⟨by
      dsimp [μt]; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure μx :=
      ⟨by dsimp [μx]; rw [Measure.restrict_apply_univ]; exact torusCell_volume_lt_top n⟩
    have hψ_prod : MemLp (fun p : (Fin n → ℝ) × ℝ => psi n β p.1) 2 (μx.prod μt) :=
      MemLp.of_bound
        ((psi_contDiff n β).continuous.comp continuous_fst).aestronglyMeasurable
        (Real.sqrt 2 * normConst n)
        (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using psi_bound n β p.1)
    have hhm : Integrable (fun p : (Fin n → ℝ) × ℝ => h p * psi n β p.1) (μx.prod μt) :=
      hh.integrable_mul hψ_prod
    have hmeas : AEStronglyMeasurable (proj h β) μt := hhm.integral_prod_right.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    have hhh : Integrable (fun p => h p * h p) (μx.prod μt) := hh.integrable_mul hh
    refine hhh.integral_prod_right.mono' (hmeas.norm.pow 2) ?_
    filter_upwards [hslice_mem hh] with t ht
    have hb := (psiLp_orthonormal n).sum_inner_products_le (s := {β}) (ht.toLp (fun x => h (x, t)))
    simp only [Finset.sum_singleton] at hb
    have hinner : ⟪psiLp n β, ht.toLp (fun x => h (x, t))⟫_ℝ = proj h β t := by
      rw [real_inner_comm, inner_psiLp_eq]
      refine integral_congr_ae ?_
      filter_upwards [ht.coeFn_toLp] with x hx
      rw [hx]
    have hnorm : ‖ht.toLp (fun x => h (x, t))‖ ^ 2 = ∫ x, h (x, t) * h (x, t) ∂μx := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ht.coeFn_toLp] with x hx
      simp [hx, sq]
    rw [hinner, hnorm] at hb
    simpa [Real.norm_eq_abs, sq_abs] using hb
  have hterm_int : ∀ β, Integrable (fun t => proj f β t * proj g β t) μt := fun β =>
    (hproj_mem hf β).integrable_mul (hproj_mem hg β)
  let F : Finset (BasisIdx n) → ℝ → ℝ := fun s t => ∑ β ∈ s, proj f β t * proj g β t
  let G : ℝ → ℝ := fun t => ∫ x, f (x, t) * g (x, t) ∂μx
  let B : ℝ → ℝ := fun t =>
    (∫ x, f (x, t) * f (x, t) ∂μx) + (∫ x, g (x, t) * g (x, t) ∂μx)
  have hB : Integrable B μt := hff.integral_prod_right.add hgg.integral_prod_right
  have hFi : ∀ s, Integrable (F s) μt := fun s =>
    integrable_finsetSum s fun β _ => hterm_int β
  have hbound : ∀ s, ∀ᵐ t ∂μt, ‖F s t‖ ≤ B t := by
    intro s
    filter_upwards [hslice_f, hslice_g] with t hft hgt
    have ha := psi_parseval n hft hft
    have hb := psi_parseval n hgt hgt
    have hsa : ∑ β ∈ s, proj f β t * proj f β t ≤ ∫ x, f (x, t) * f (x, t) ∂μx := by
      rw [← ha.tsum_eq]
      exact ha.summable.sum_le_tsum s fun β _ => mul_self_nonneg _
    have hsb : ∑ β ∈ s, proj g β t * proj g β t ≤ ∫ x, g (x, t) * g (x, t) ∂μx := by
      rw [← hb.tsum_eq]
      exact hb.summable.sum_le_tsum s fun β _ => mul_self_nonneg _
    rw [Real.norm_eq_abs]
    calc |F s t| ≤ ∑ β ∈ s, |proj f β t * proj g β t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ β ∈ s, (proj f β t * proj f β t + proj g β t * proj g β t) := by
          refine Finset.sum_le_sum fun β _ => ?_
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (proj f β t - proj g β t),
            sq_nonneg (proj f β t + proj g β t)]
      _ ≤ B t := by
          rw [Finset.sum_add_distrib]
          exact add_le_add hsa hsb
  have hlim : ∀ᵐ t ∂μt, Tendsto (fun s => F s t) atTop (nhds (G t)) := by
    filter_upwards [hslice_f, hslice_g] with t hft hgt
    exact psi_parseval n hft hgt
  have hconv := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun s => (hFi s).aestronglyMeasurable)
    (Eventually.of_forall hbound) hB hlim
  have hFin : ∀ s, ∫ t, F s t ∂μt = ∑ β ∈ s, ∫ t, proj f β t * proj g β t ∂μt := fun s =>
    integral_finsetSum s fun β _ => hterm_int β
  have hG : ∫ t, G t ∂μt = ∫ p, f p * g p ∂(μx.prod μt) := (integral_prod_symm _ hfg).symm
  simp only [hFin, hG] at hconv
  exact hconv

end FourierBasis

end GradientFlowBlowup5D

