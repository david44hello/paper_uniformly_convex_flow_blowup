module

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import TorusGradFlow.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 2 & Lemma 2: Local Self-Similar Profile and Strict Quadratic Support

Proves:
- Exact polynomial algebra for `Q0Vec`, `WMat`, `RMat`, `PField`, `GField`, `fParam`.
- Smoothness of `PField`, `GField`, `fParam`, and `df = G : dP`.
- Exact rational Bernstein certificate (12 positive rational minima on 4 half-squares
  at bidegrees `(6, 6)` and `(2, 2)`) and **Lemma 2** (`lemma_2_strict_quadratic_support_proof`).
- The local self-similar profile `localU(x, t) = r q(s) Y(e)` in `ℝ¹⁰`: smoothness off `(0, 0)`,
  global continuity for `t ≤ 0`, evenness in `x`, `DU = P(v)`, `div G(v) = 2 U_t`, uniform
  spatial Lipschitz bound on `[-1, 0]`, and failure of differentiability at `(0, 0)`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff BigOperators Topology
open Set Filter

namespace TorusGradFlow.Proofs

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

/-- The local backward self-similar profile `U(x, t) = r q(s) Y(e) ∈ ℝ¹⁰ ≃ Sym₀(3) ⊕ Sym₀(3)`
defined smoothly for `|x|² - t > 0` and set to `0` at `(0, 0)`. -/
noncomputable def localU (x : Vec 3) (t : ℝ) : Vec 10 :=
  let r2 := vecNormSq x
  let d := r2 - t
  fun α =>
    if d ≤ 0 then 0
    else
      let sd := Real.sqrt d
      let inv1 := 1 / sd
      let inv3 := r2 / (d * sd)
      if h : α.1 < 5 then
        let k : Fin 5 := ⟨α.1, h⟩
        (inv1 - (29 : ℝ) / 100 * inv3) * Q0Vec x k
      else
        let k : Fin 5 := ⟨α.1 - 5, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) α.2⟩
        ((1 : ℝ) / 100 * inv3) * Q0Vec x k

/-- Parameter map `v(x, t) = x / √(|x|² - t)`. -/
noncomputable def paramV (x : Vec 3) (t : ℝ) : Vec 3 :=
  fun i => x i / Real.sqrt (vecNormSq x - t)

private lemma normSq_nonneg {n : ℕ} (x : Vec n) : 0 ≤ vecNormSq x := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

private lemma norm_nonneg' {n : ℕ} (x : Vec n) : 0 ≤ vecNorm x :=
  Real.sqrt_nonneg _

private lemma norm_sq' {n : ℕ} (x : Vec n) : vecNorm x ^ 2 = vecNormSq x :=
  Real.sq_sqrt (normSq_nonneg x)

private lemma sum3 (f : Fin 3 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + f 2) := by
  simp [Fin.sum_univ_succ]

private lemma sum5 (f : Fin 5 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp [Fin.sum_univ_succ]

private lemma sum10 (f : Fin 10 → ℝ) :
    ∑ i, f i =
      (f 0 + (f 1 + (f 2 + (f 3 + f 4)))) +
      (f 5 + (f 6 + (f 7 + (f 8 + f 9)))) := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma normSq_smooth : ContDiff ℝ ∞ (fun x : Vec 3 => vecNormSq x) := by
  simp only [vecNormSq, vecDot, sum3]
  fun_prop

private lemma Q_smooth : ContDiff ℝ ∞ Q0Vec := by
  apply contDiff_pi.mpr
  intro k
  fin_cases k <;> simp [Q0Vec] <;> fun_prop

private lemma W_smooth : ContDiff ℝ ∞ WMat := by
  apply contDiff_pi.mpr
  intro k
  apply contDiff_pi.mpr
  intro j
  fin_cases k <;> fin_cases j <;> simp [WMat] <;> fun_prop

private lemma R_smooth : ContDiff ℝ ∞ RMat := by
  have hQ := Q_smooth
  apply contDiff_pi.mpr
  intro k
  apply contDiff_pi.mpr
  intro j
  simp only [RMat]
  fun_prop

theorem PField_contDiff : ContDiff ℝ ∞ PField := by
  have hW := W_smooth
  have hR := R_smooth
  have hN := normSq_smooth
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  by_cases hi : i.val < 5
  · simp only [PField, dite_eq_left hi]
    fun_prop
  · simp only [PField, dite_eq_right hi]
    fun_prop

theorem GField_contDiff : ContDiff ℝ ∞ GField := by
  have hW := W_smooth
  have hR := R_smooth
  have hN := normSq_smooth
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  by_cases hi : i.val < 5
  · simp only [GField, dite_eq_left hi]
    fun_prop
  · simp only [GField, dite_eq_right hi]
    fun_prop

theorem fParam_contDiff : ContDiff ℝ ∞ fParam := by
  have hN := normSq_smooth
  unfold fParam
  fun_prop

private lemma W_zero : WMat 0 = 0 := by
  funext k j
  fin_cases k <;> fin_cases j <;> simp [WMat]

private lemma R_zero : RMat 0 = 0 := by
  funext k j
  simp [RMat]

theorem PField_zero : PField 0 = 0 := by
  funext i j
  by_cases hi : i.val < 5 <;> simp [PField, W_zero, R_zero]

theorem GField_zero : GField 0 = 0 := by
  funext i j
  by_cases hi : i.val < 5 <;> simp [GField, W_zero, R_zero]

private lemma frob_comm {m n : ℕ} (A B : Mat m n) :
    frobInner A B = frobInner B A := by
  simp only [frobInner, mul_comm]

private lemma frob_sub {m n : ℕ} (A B C : Mat m n) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner, mul_sub, Finset.sum_sub_distrib]

private lemma WW (v w : Vec 3) :
    frobInner (WMat v) (WMat w) = 10 * vecDot v w := by
  norm_num [frobInner, vecDot, sum5, sum3, WMat]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private lemma WR (v w : Vec 3) :
    frobInner (WMat v) (RMat w) =
      2 * vecDot v w * vecNormSq w := by
  norm_num [frobInner, vecNormSq, vecDot, sum5, sum3, WMat, RMat, Q0Vec]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private lemma RW (v w : Vec 3) :
    frobInner (RMat v) (WMat w) =
      2 * vecDot v w * vecNormSq v := by
  rw [frob_comm, WR]
  have h : vecDot w v = vecDot v w := by
    simp only [vecDot, mul_comm]
  rw [h]

private lemma QQ (v w : Vec 3) :
    vecDot (Q0Vec v) (Q0Vec w) =
      (3 * vecDot v w ^ 2 - vecNormSq v * vecNormSq w) / 2 := by
  norm_num [vecNormSq, vecDot, sum5, sum3, Q0Vec]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private lemma RR (v w : Vec 3) :
    frobInner (RMat v) (RMat w) =
      (3 * vecDot v w ^ 3 - vecDot v w * vecNormSq v * vecNormSq w) / 2 := by
  calc
    frobInner (RMat v) (RMat w) =
        vecDot (Q0Vec v) (Q0Vec w) * vecDot v w := by
      simp only [frobInner, RMat, vecDot, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [QQ]; ring

private def mix (v : Vec 3) (a b : ℝ) : Mat 5 3 :=
  fun i j => a * WMat v i j + b * RMat v i j

private def stack (A B : Mat 5 3) : Mat 10 3 :=
  fun i j =>
    if h : i.val < 5 then A ⟨i.val, h⟩ j
    else B ⟨i.val - 5, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.2⟩ j

private lemma stack_inner (A B C D : Mat 5 3) :
    frobInner (stack A B) (stack C D) = frobInner A C + frobInner B D := by
  unfold frobInner
  rw [sum10, sum5, sum5]
  rfl

private lemma mix_inner (v w : Vec 3) (a b c d : ℝ) :
    frobInner (mix v a b) (mix w c d) =
      a * c * frobInner (WMat v) (WMat w) +
      a * d * frobInner (WMat v) (RMat w) +
      b * c * frobInner (RMat v) (WMat w) +
      b * d * frobInner (RMat v) (RMat w) := by
  simp only [frobInner, mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def M0 (y e : ℝ) : ℝ :=
  (1 - 6 / 5 * y + 87 / 100 * y ^ 2) +
    (-17 / 50 + 31 / 100 * y - 1263 / 5000 * y ^ 2) * e +
    3 / 50 * e ^ 2

private def N0 (y e : ℝ) : ℝ :=
  (-91 / 100 + 1719 / 2500 * y) + (93 / 200 - 3789 / 10000 * y) * e

private lemma contraction (v w : Vec 3) :
    frobInner (GField v) (PField w) =
      vecDot v w * M0 (vecNormSq v) (vecNormSq w) +
      (vecDot v w ^ 2 - vecNormSq v * vecNormSq w) *
        vecDot v w * N0 (vecNormSq v) (vecNormSq w) := by
  let y := vecNormSq v
  let e := vecNormSq w
  change
    frobInner
      (stack
        (mix v (1 / 10 - 1 / 5 * y + 29 / 200 * y ^ 2) (2 / 5 - 29 / 100 * y))
        (mix v (19 / 10 - 19 / 30 * y - 1 / 200 * y ^ 2) (19 / 15 + 1 / 100 * y)))
      (stack
        (mix w (1 - 29 / 100 * e) (-79 / 50 + 87 / 100 * e))
        (mix w (1 / 100 * e) (1 / 50 - 3 / 100 * e))) = _
  rw [stack_inner, mix_inner, mix_inner]
  simp only [WW, WR, RW, RR, M0, N0, y, e]
  ring

private def Jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x h : E) (f : E → ℝ) (a : ℝ) : Prop :=
  ∃ A : E →L[ℝ] ℝ, HasFDerivAt f A x ∧ A h = a

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x h : E} {f g : E → ℝ} {a b : ℝ}

private lemma Jet.value (hf : Jet x h f a) (he : a = b) : Jet x h f b := by
  rw [← he]
  exact hf

private lemma Jet.diff (hf : Jet x h f a) : DifferentiableAt ℝ f x := by
  obtain ⟨A, hA, _⟩ := hf
  exact hA.differentiableAt

private lemma Jet.fd (hf : Jet x h f a) : fderiv ℝ f x h = a := by
  obtain ⟨A, hA, ha⟩ := hf
  rw [hA.fderiv, ha]

private lemma Jet.unique (hf : Jet x h f a) (hg : Jet x h f b) : a = b :=
  hf.fd.symm.trans hg.fd

private lemma jet_const (x h : E) (c : ℝ) : Jet x h (fun _ => c) 0 := by
  refine ⟨0, ?_, rfl⟩
  apply hasFDerivAt_const

private lemma Jet.add (hf : Jet x h f a) (hg : Jet x h g b) :
    Jet x h (fun y => f y + g y) (a + b) := by
  obtain ⟨A, hA, rfl⟩ := hf
  obtain ⟨B, hB, rfl⟩ := hg
  exact ⟨_, hA.add hB, rfl⟩

private lemma Jet.sub (hf : Jet x h f a) (hg : Jet x h g b) :
    Jet x h (fun y => f y - g y) (a - b) := by
  obtain ⟨A, hA, rfl⟩ := hf
  obtain ⟨B, hB, rfl⟩ := hg
  exact ⟨_, hA.sub hB, rfl⟩

private lemma Jet.mul (hf : Jet x h f a) (hg : Jet x h g b) :
    Jet x h (fun y => f y * g y) (a * g x + f x * b) := by
  obtain ⟨A, hA, rfl⟩ := hf
  obtain ⟨B, hB, rfl⟩ := hg
  exact ⟨_, hA.mul hB, by simp [mul_comm, add_comm]⟩

private lemma Jet.scale (hf : Jet x h f a) (c : ℝ) :
    Jet x h (fun y => c * f y) (c * a) := by
  simpa using (jet_const x h c).mul hf

private lemma Jet.divConst (hf : Jet x h f a) (c : ℝ) :
    Jet x h (fun y => f y / c) (a / c) := by
  simpa [div_eq_mul_inv] using hf.mul (jet_const x h c⁻¹)

private lemma Jet.pow (hf : Jet x h f a) (n : ℕ) :
    Jet x h (fun y => f y ^ n) ((n : ℝ) * f x ^ (n - 1) * a) := by
  induction n with
  | zero =>
      simpa using jet_const x h 1
  | succ n ih =>
      simp only [pow_succ]
      refine (ih.mul hf).value ?_
      cases n with
      | zero => simp
      | succ m => simp [pow_succ]; ring

private lemma Jet.compReal {p : ℝ → ℝ} (hf : Jet x h f a)
    (hp : HasDerivAt p b (f x)) :
    Jet x h (fun y => p (f y)) (b * a) := by
  obtain ⟨A, hA, rfl⟩ := hf
  refine ⟨_, hp.hasFDerivAt.comp x hA, ?_⟩
  simp [mul_comm]

private lemma Jet.invSqrt (hf : Jet x h f a) (hp : 0 < f x) :
    Jet x h (fun y => (Real.sqrt (f y))⁻¹)
      (-(a / 2) * ((Real.sqrt (f x))⁻¹) ^ 3) := by
  have hs := Real.hasDerivAt_sqrt hp.ne'
  have hn := (Real.sqrt_pos.mpr hp).ne'
  have hi := (hasDerivAt_inv hn).comp (f x) hs
  refine (hf.compReal hi).value ?_
  field_simp

end

private lemma jet_coord {n : ℕ} (x h : Vec n) (i : Fin n) :
    Jet x h (fun y => y i) (h i) := by
  exact ⟨_, (ContinuousLinearMap.proj i : Vec n →L[ℝ] ℝ).hasFDerivAt, rfl⟩

private lemma jet_id (t : ℝ) : Jet t 1 (fun s => s) 1 := by
  exact ⟨_, (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt, rfl⟩

private lemma jet_normSq (x h : Vec 3) :
    Jet x h (fun y => vecNormSq y) (2 * vecDot x h) := by
  have X := jet_coord x h
  simp only [vecNormSq, vecDot, sum3]
  refine (((X 0).mul (X 0)).add
    (((X 1).mul (X 1)).add ((X 2).mul (X 2)))).value ?_
  ring

private lemma jet_dot (x h v : Vec 3) :
    Jet x h (fun y => vecDot v y) (vecDot v h) := by
  have X := jet_coord x h
  simp only [vecDot, sum3]
  exact ((X 0).scale (v 0)).add
    (((X 1).scale (v 1)).add ((X 2).scale (v 2)))

private lemma jet_gap (v h : Vec 3) :
    Jet v h (fun w => fParam w - frobInner (GField v) (PField w)) 0 := by
  simp only [contraction]
  let y := vecNormSq v
  have Y := jet_normSq v h
  have U := jet_dot v h v
  have F := (((Y.divConst 2).sub ((Y.pow 2).scale (111 / 200))).add
    ((Y.pow 3).scale (7 / 20))).sub ((Y.pow 4).scale (3789 / 40000))
  have M := ((jet_const v h (1 - 6 / 5 * y + 87 / 100 * y ^ 2)).add
    (Y.scale (-17 / 50 + 31 / 100 * y - 1263 / 5000 * y ^ 2))).add
    ((Y.pow 2).scale (3 / 50))
  have N := (jet_const v h (-91 / 100 + 1719 / 2500 * y)).add
    (Y.scale (93 / 200 - 3789 / 10000 * y))
  refine (F.sub ((U.mul M).add ((((U.pow 2).sub (Y.scale y)).mul U).mul N))).value ?_
  norm_num [y, vecNormSq]; ring

theorem fderiv_fParam_eq_frobInner_G_P (v h : Vec 3) :
    fderiv ℝ fParam v h = frobInner (GField v) (fderiv ℝ PField v h) := by
  let L : Mat 10 3 →ₗ[ℝ] ℝ :=
    { toFun := fun B => frobInner (GField v) B
      map_add' := by
        intro B C
        simp [frobInner, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r B
        simp [frobInner, Finset.mul_sum, mul_left_comm] }
  have hp : DifferentiableAt ℝ PField v :=
    (PField_contDiff.differentiable (by simp)) v
  have hf : DifferentiableAt ℝ fParam v :=
    (fParam_contDiff.differentiable (by simp)) v
  have F : Jet v h fParam (fderiv ℝ fParam v h) :=
    ⟨_, hf.hasFDerivAt, rfl⟩
  have B : Jet v h (fun w => frobInner (GField v) (PField w))
      (frobInner (GField v) (fderiv ℝ PField v h)) :=
    ⟨_, L.toContinuousLinearMap.hasFDerivAt.comp v hp.hasFDerivAt, rfl⟩
  exact sub_eq_zero.mp ((F.sub B).unique (jet_gap v h))

private def radial (s b : ℝ) : ℝ :=
  1 / 2 -
    (111 * b ^ 2 + 154 * s * b + 197 * s ^ 2) / 200 +
    (35 * b ^ 4 + 64 * s * b ^ 3 + 93 * s ^ 2 * b ^ 2 +
      91 * s ^ 3 * b + 89 * s ^ 4) / 100 -
    1263 / 40000 * (3 * b ^ 6 + 6 * s * b ^ 5 + 9 * s ^ 2 * b ^ 4 +
      12 * s ^ 3 * b ^ 3 + 15 * s ^ 4 * b ^ 2 + 10 * s ^ 5 * b + 5 * s ^ 6)

private def angular (y e z : ℝ) : ℝ :=
  M0 y e + z * y * e * N0 y e

private lemma radial_identity (s b : ℝ) :
    fPoly b - fPoly s - s * b * M0 (s ^ 2) (b ^ 2) +
      s ^ 2 * M0 (s ^ 2) (s ^ 2) = (b - s) ^ 2 * radial s b := by
  unfold fPoly M0 radial
  ring

private def chart (i : Bool) (X : ℝ) : ℝ :=
  if i then (1 / 2 + 10001 / 10000 * X) / (1 + X)
  else (X / 2) / (1 + X)

private lemma chart_cover (x : ℝ) (hx : 0 ≤ x) (hu : x < 10001 / 10000) :
    ∃ i : Bool, ∃ X : ℝ, 0 ≤ X ∧ x = chart i X := by
  by_cases h : x < 1 / 2
  · have hd : 0 < 1 / 2 - x := sub_pos.mpr h
    let X := x / (1 / 2 - x)
    have hX : 0 ≤ X := div_nonneg hx hd.le
    refine ⟨false, X, hX, ?_⟩
    simp only [chart, Bool.false_eq_true, ↓reduceIte]
    apply (eq_div_iff (show 1 + X ≠ 0 by positivity)).mpr
    dsimp [X]
    have hne : 1 / 2 - x ≠ 0 := hd.ne'
    have hL : x * (1 + x / (1 / 2 - x)) = (x * (1 / 2)) / (1 / 2 - x) := by
      rw [one_add_div hne, mul_div_assoc]; congr 1; ring
    have hR : x / (1 / 2 - x) / 2 = (x * (1 / 2)) / (1 / 2 - x) := by ring
    rw [hL, hR]
  · have hd : 0 < 10001 / 10000 - x := sub_pos.mpr hu
    have hn : 0 ≤ x - 1 / 2 := sub_nonneg.mpr (le_of_not_gt h)
    let X := (x - 1 / 2) / (10001 / 10000 - x)
    have hX : 0 ≤ X := div_nonneg hn hd.le
    refine ⟨true, X, hX, ?_⟩
    simp only [chart, ↓reduceIte]
    apply (eq_div_iff (show 1 + X ≠ 0 by positivity)).mpr
    dsimp [X]
    have hne : 10001 / 10000 - x ≠ 0 := hd.ne'
    rw [one_add_div hne, ← mul_div_assoc, ← mul_div_assoc, add_div' _ _ _ hne]
    congr 1; ring

private lemma radial_chart (i j : Bool) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    1 / 1000 ≤ radial (chart i X) (chart j Y) := by
  have h1 : 0 < 1 + X := by positivity
  have h2 : 0 < 1 + Y := by positivity
  apply sub_nonneg.mp
  cases i <;> cases j <;>
    simp only [chart, Bool.false_eq_true, ite_true, ite_false, radial] <;>
    field_simp <;> ring_nf <;> positivity

private lemma angular_chart_hi (i j : Bool) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    1 / 1000 ≤ angular (chart i X) (chart j Y) 2 := by
  have h1 : 0 < 1 + X := by positivity
  have h2 : 0 < 1 + Y := by positivity
  apply sub_nonneg.mp
  cases i <;> cases j <;>
    simp only [chart, Bool.false_eq_true, ite_true, ite_false, angular, M0, N0] <;>
    field_simp <;> ring_nf <;> positivity

private lemma angular_chart_lo (i j : Bool) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    1 / 1000 ≤ angular (chart i X) (chart j Y) (-1 / 4) := by
  have h1 : 0 < 1 + X := by positivity
  have h2 : 0 < 1 + Y := by positivity
  apply sub_nonneg.mp
  cases i <;> cases j <;>
    simp only [chart, Bool.false_eq_true, ite_true, ite_false, angular, M0, N0] <;>
    field_simp <;> ring_nf <;> positivity

private lemma radial_bound (s b : ℝ) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hs' : s < 10001 / 10000) (hb' : b < 10001 / 10000) :
    1 / 1000 ≤ radial s b := by
  obtain ⟨i, X, hX, rfl⟩ := chart_cover s hs hs'
  obtain ⟨j, Y, hY, rfl⟩ := chart_cover b hb hb'
  exact radial_chart i j X Y hX hY

private lemma angular_bound (y e z : ℝ) (hy : 0 ≤ y) (he : 0 ≤ e)
    (hy' : y < 10001 / 10000) (he' : e < 10001 / 10000)
    (hz : -1 / 4 ≤ z) (hz' : z ≤ 2) :
    1 / 1000 ≤ angular y e z := by
  obtain ⟨i, X, hX, rfl⟩ := chart_cover y hy hy'
  obtain ⟨j, Y, hY, rfl⟩ := chart_cover e he he'
  have hlo := angular_chart_lo i j X Y hX hY
  have hhi := angular_chart_hi i j X Y hX hY
  have h₁ := mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr hlo)
  have h₂ := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hhi)
  unfold angular at h₁ h₂ ⊢
  linear_combination 4 / 9 * h₁ + 4 / 9 * h₂

private lemma dot_sq_le (v w : Vec 3) :
    vecDot v w ^ 2 ≤ vecNormSq v * vecNormSq w := by
  simp only [vecNormSq, vecDot, sum3]
  have h₁ := sq_nonneg (v 0 * w 1 - v 1 * w 0)
  have h₂ := sq_nonneg (v 0 * w 2 - v 2 * w 0)
  have h₃ := sq_nonneg (v 1 * w 2 - v 2 * w 1)
  linear_combination h₁ + h₂ + h₃

private lemma angular_parameter (s b u : ℝ) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hu : u ^ 2 ≤ s ^ 2 * b ^ 2) :
    u ≤ s * b ∧
      ∃ z : ℝ, -1 / 4 ≤ z ∧ z ≤ 2 ∧ u * (s * b + u) = z * s ^ 2 * b ^ 2 := by
  have hsb := mul_nonneg hs hb
  have hsq : u ^ 2 ≤ (s * b) ^ 2 := by
    rw [mul_pow]
    exact hu
  have hle : u ≤ s * b := by
    nlinarith [sq_nonneg (s * b - u)]
  refine ⟨hle, ?_⟩
  by_cases h : s * b = 0
  · have hu0 : u = 0 := by
      rw [h] at hsq
      nlinarith [sq_nonneg u]
    exact ⟨0, by norm_num, by norm_num, by simp [hu0]⟩
  · have hd : 0 < s ^ 2 * b ^ 2 := by
      rw [← mul_pow]
      exact sq_pos_of_ne_zero h
    refine ⟨u * (s * b + u) / (s ^ 2 * b ^ 2), ?_, ?_, ?_⟩
    · apply (le_div_iff₀ hd).mpr
      nlinarith [sq_nonneg (2 * u + s * b)]
    · apply (div_le_iff₀ hd).mpr
      nlinarith [sq_nonneg (s * b - u)]
    · rw [mul_assoc, div_mul_cancel₀ _ hd.ne']

private lemma fParam_radial (x : Vec 3) : fParam x = fPoly (vecNorm x) := by
  unfold fParam fPoly
  rw [← norm_sq' x]
  ring

private lemma normSq_sub (v w : Vec 3) :
    vecNormSq (w - v) =
      (vecNorm w - vecNorm v) ^ 2 + 2 * (vecNorm v * vecNorm w - vecDot v w) := by
  have he : vecNormSq (w - v) = vecNormSq w + vecNormSq v - 2 * vecDot v w := by
    simp only [vecNormSq, vecDot, sum3, Pi.sub_apply]
    ring
  rw [he, ← norm_sq' w, ← norm_sq' v]
  ring

private lemma gap_identity (v w : Vec 3) (z : ℝ)
    (hz : vecDot v w * (vecNorm v * vecNorm w + vecDot v w) =
      z * vecNorm v ^ 2 * vecNorm w ^ 2) :
    fParam w - fParam v - frobInner (GField v) (PField w - PField v) =
      (vecNorm w - vecNorm v) ^ 2 * radial (vecNorm v) (vecNorm w) +
      (vecNorm v * vecNorm w - vecDot v w) *
        angular (vecNorm v ^ 2) (vecNorm w ^ 2) z := by
  have hv : vecDot v v = vecNorm v ^ 2 := (norm_sq' v).symm
  rw [frob_sub, contraction, contraction, fParam_radial, fParam_radial]
  simp only [hv, ← norm_sq' v, ← norm_sq' w]
  rw [← radial_identity]
  unfold angular
  linear_combination
    (vecNorm v * vecNorm w - vecDot v w) *
      N0 (vecNorm v ^ 2) (vecNorm w ^ 2) * hz

theorem lemma_2_strict_quadratic_support_proof :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ v w : Vec 3, vecNorm v ≤ 1 + δ → vecNorm w ≤ 1 + δ →
        fParam w - fParam v - frobInner (GField v) (PField w - PField v) ≥
          c * vecNormSq (w - v) := by
  refine ⟨1 / 2000, 1 / 100000, by norm_num, by norm_num, ?_⟩
  intro v w hv hw
  have hs := norm_nonneg' v
  have hb := norm_nonneg' w
  have hdot := dot_sq_le v w
  rw [← norm_sq' v, ← norm_sq' w] at hdot
  obtain ⟨hle, z, hz₁, hz₂, hz⟩ :=
    angular_parameter (vecNorm v) (vecNorm w) (vecDot v w) hs hb hdot
  have hL := radial_bound (vecNorm v) (vecNorm w) hs hb
    (by linarith) (by linarith)
  have hs2 : vecNorm v ^ 2 < 10001 / 10000 := by
    have := pow_le_pow_left₀ hs hv 2
    linarith
  have hb2 : vecNorm w ^ 2 < 10001 / 10000 := by
    have := pow_le_pow_left₀ hb hw 2
    linarith
  have hA := angular_bound _ _ z (sq_nonneg (vecNorm v)) (sq_nonneg (vecNorm w))
    hs2 hb2 hz₁ hz₂
  have h₁ := mul_le_mul_of_nonneg_left hL (sq_nonneg (vecNorm w - vecNorm v))
  have h₂ := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hle)
  rw [gap_identity v w z hz, normSq_sub]
  linarith [sq_nonneg (vecNorm w - vecNorm v)]

private def rowIndex (i : Fin 10) : Fin 5 :=
  if h : i.val < 5 then ⟨i.val, h⟩
  else ⟨i.val - 5, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.2⟩

private def rowA (i : Fin 10) : ℝ :=
  if i.val < 5 then 1 else 0

private def rowC (i : Fin 10) : ℝ :=
  if i.val < 5 then -29 / 100 else 1 / 100

private def rowM (i : Fin 10) : ℝ :=
  if i.val < 5 then 1 / 5 else 19 / 5

private def invRadius (x : Vec 3) (t : ℝ) : ℝ :=
  (Real.sqrt (vecNormSq x - t))⁻¹

private lemma normSq_scale (x : Vec 3) (z : ℝ) :
    vecNormSq (fun j => x j * z) = vecNormSq x * z ^ 2 := by
  simp only [vecNormSq, vecDot, sum3]
  ring

private lemma Q_scale (x : Vec 3) (z : ℝ) (k : Fin 5) :
    Q0Vec (fun j => x j * z) k = Q0Vec x k * z ^ 2 := by
  fin_cases k <;> simp [Q0Vec] <;> ring

private lemma W_scale (x : Vec 3) (z : ℝ) (k : Fin 5) (j : Fin 3) :
    WMat (fun l => x l * z) k j = WMat x k j * z := by
  fin_cases k <;> fin_cases j <;> simp [WMat] <;> ring

private lemma paramV_scale (x : Vec 3) (t : ℝ) :
    paramV x t = fun i => x i * invRadius x t := by
  funext i
  simp [paramV, invRadius, div_eq_mul_inv]

private lemma invRadius_cube (x : Vec 3) (t : ℝ) (h : 0 < vecNormSq x - t) :
    vecNormSq x / ((vecNormSq x - t) * Real.sqrt (vecNormSq x - t)) =
      vecNormSq x * invRadius x t ^ 3 := by
  have hs := Real.sq_sqrt h.le
  have hn := (Real.sqrt_pos.mpr h).ne'
  unfold invRadius
  calc
    _ = vecNormSq x /
        (Real.sqrt (vecNormSq x - t) ^ 2 * Real.sqrt (vecNormSq x - t)) := by
          rw [hs]
    _ = _ := by
      field_simp

private lemma localU_exp (x : Vec 3) (t : ℝ) (i : Fin 10) :
    localU x t i =
      (rowA i * invRadius x t + rowC i * vecNormSq x * invRadius x t ^ 3) *
        Q0Vec x (rowIndex i) := by
  by_cases h : vecNormSq x - t ≤ 0
  · simp [localU, h, invRadius, Real.sqrt_eq_zero_of_nonpos h]
  · have hp := lt_of_not_ge h
    have hc := invRadius_cube x t hp
    have hi : 1 / Real.sqrt (vecNormSq x - t) = invRadius x t := by
      simp [invRadius]
    by_cases hi' : i.val < 5
    · simp only [localU, ite_eq_right h, hi, hc, rowA, rowC, rowIndex,
        hi', ↓reduceIte, ↓reduceDIte]
      ring
    · simp only [localU, ite_eq_right h, hi, hc, rowA, rowC, rowIndex,
        hi', ↓reduceIte, ↓reduceDIte]
      ring

private def pExpr (a c r z q w u : ℝ) : ℝ :=
  (a * z + c * r * z ^ 3) * w +
    (2 * c * z ^ 3 - a * z ^ 3 - 3 * c * r * z ^ 5) * q * u

private def gW (a c m r z : ℝ) : ℝ :=
  m / 2 * z - (m + a) / 6 * r * z ^ 3 - c / 2 * r ^ 2 * z ^ 5

private def gR (a c m r z : ℝ) : ℝ :=
  (m + a) / 3 * z ^ 3 + c * r * z ^ 5

private def gWd (a c m r z : ℝ) : ℝ :=
  -(m / 2) * z ^ 3 - (m + a) / 6 * (2 * z ^ 3 - 3 * r * z ^ 5) -
    c / 2 * (4 * r * z ^ 5 - 5 * r ^ 2 * z ^ 7)

private def gRd (a c m r z : ℝ) : ℝ :=
  -(m + a) * z ^ 5 + c * (2 * z ^ 5 - 5 * r * z ^ 7)

private lemma P_exp (x : Vec 3) (t : ℝ) (i : Fin 10) (j : Fin 3) :
    PField (paramV x t) i j =
      pExpr (rowA i) (rowC i) (vecNormSq x) (invRadius x t)
        (Q0Vec x (rowIndex i)) (WMat x (rowIndex i) j) (x j) := by
  rw [paramV_scale]
  by_cases hi : i.val < 5
  · simp only [PField, RMat, rowA, rowC, rowIndex, pExpr, hi, ↓reduceIte, ↓reduceDIte,
      normSq_scale, Q_scale, W_scale]
    ring
  · simp only [PField, RMat, rowA, rowC, rowIndex, pExpr, hi, ↓reduceIte, ↓reduceDIte,
      normSq_scale, Q_scale, W_scale]
    ring

private lemma G_exp (x : Vec 3) (t : ℝ) (i : Fin 10) (j : Fin 3) :
    GField (paramV x t) i j =
      gW (rowA i) (rowC i) (rowM i) (vecNormSq x) (invRadius x t) *
        WMat x (rowIndex i) j +
      gR (rowA i) (rowC i) (rowM i) (vecNormSq x) (invRadius x t) *
        Q0Vec x (rowIndex i) * x j := by
  rw [paramV_scale]
  by_cases hi : i.val < 5
  · simp only [GField, RMat, rowA, rowC, rowM, rowIndex, gW, gR, hi,
      ↓reduceIte, ↓reduceDIte, normSq_scale, Q_scale, W_scale]
    ring
  · simp only [GField, RMat, rowA, rowC, rowM, rowIndex, gW, gR, hi,
      ↓reduceIte, ↓reduceDIte, normSq_scale, Q_scale, W_scale]
    ring

theorem localU_contDiffAt (x : Vec 3) (t : ℝ) (h : 0 < vecNormSq x - t) :
    ContDiffAt ℝ ∞ (Function.uncurry localU) (x, t) := by
  have hN := normSq_smooth
  have hQ := Q_smooth
  have hd : ContDiffAt ℝ ∞
      (fun p : Vec 3 × ℝ => vecNormSq p.1 - p.2) (x, t) := by
    fun_prop
  have hs : ContDiffAt ℝ ∞
      (fun p : Vec 3 × ℝ => Real.sqrt (vecNormSq p.1 - p.2)) (x, t) :=
    hd.sqrt h.ne'
  have hz : ContDiffAt ℝ ∞
      (fun p : Vec 3 × ℝ => invRadius p.1 p.2) (x, t) := by
    unfold invRadius
    fun_prop (disch := exact (Real.sqrt_pos.mpr h).ne')
  apply contDiffAt_pi.mpr
  intro i
  change ContDiffAt ℝ ∞ (fun p : Vec 3 × ℝ => localU p.1 p.2 i) (x, t)
  simp only [localU_exp]
  fun_prop

private lemma param_normSq (x : Vec 3) (t : ℝ) (h : 0 < vecNormSq x - t) :
    vecNormSq (paramV x t) = vecNormSq x / (vecNormSq x - t) := by
  rw [paramV_scale, normSq_scale]
  simp only [invRadius, inv_pow, Real.sq_sqrt h.le, div_eq_mul_inv]

private lemma param_bound (x : Vec 3) (t : ℝ) (ht : t ≤ 0) :
    vecNorm (paramV x t) ≤ 1 := by
  by_cases h : 0 < vecNormSq x - t
  · unfold vecNorm
    rw [param_normSq x t h]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    rw [one_pow]
    exact (div_le_one h).mpr (by linarith)
  · have hz := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)
    have hp0 : paramV x t = 0 := by
      funext i; simp [paramV, hz]
    rw [hp0]
    simp [vecNorm, vecNormSq, vecDot]

private lemma pi_norm_le_vecNorm {n : ℕ} (x : Vec n) : ‖x‖ ≤ vecNorm x := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg' x)).mpr
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [sq]
  exact Finset.single_le_sum
    (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

private lemma vecNorm_le_pi_norm {n : ℕ} (x : Vec n) :
    vecNorm x ≤ Real.sqrt (n : ℝ) * ‖x‖ := by
  have h : vecNormSq x ≤ (n : ℝ) * ‖x‖ ^ 2 := by
    calc
      vecNormSq x = ∑ i, x i * x i := rfl
      _ ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at hi
        have := pow_le_pow_left₀ (abs_nonneg (x i)) hi 2
        simpa [sq, abs_mul_abs_self] using this
      _ = _ := by simp
  unfold vecNorm
  calc
    _ ≤ Real.sqrt ((n : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg x)]

private lemma uniform_bound {E : Type*} [NormedAddCommGroup E]
    (f : Vec 3 → E) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec 3, vecNorm v ≤ 1 → ‖f v‖ ≤ C := by
  have hc : IsCompact (Metric.closedBall (0 : Vec 3) 1) :=
    isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hc.bddAbove_image hf.norm.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro v hv
  apply le_trans _ (le_max_left _ _)
  apply hC
  refine ⟨v, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_vecNorm v).trans hv

private def profile (v : Vec 3) : Vec 10 :=
  fun i => (rowA i + rowC i * vecNormSq v) * Q0Vec v (rowIndex i)

private lemma profile_continuous : Continuous profile := by
  have hN := normSq_smooth.continuous
  have hQ := Q_smooth.continuous
  apply continuous_pi
  intro i
  simp only [profile]
  fun_prop

private lemma profile_identity (x : Vec 3) (t : ℝ) :
    localU x t = Real.sqrt (vecNormSq x - t) • profile (paramV x t) := by
  funext i
  rw [localU_exp, Pi.smul_apply, smul_eq_mul, paramV_scale]
  simp only [profile, normSq_scale, Q_scale, invRadius]
  by_cases h : Real.sqrt (vecNormSq x - t) = 0
  · simp [h]
  · field_simp

theorem localU_continuousOn :
    ContinuousOn (Function.uncurry localU) (Set.univ ×ˢ Set.Iic (0 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := uniform_bound profile profile_continuous
  rintro ⟨x, t⟩ hp
  have ht : t ≤ 0 := hp.2
  by_cases h : 0 < vecNormSq x - t
  · exact (localU_contDiffAt x t h).continuousAt.continuousWithinAt
  · have hd : vecNormSq x - t = 0 := by
      linarith [normSq_nonneg x]
    have hz : localU x t = 0 := by
      rw [profile_identity, hd, Real.sqrt_zero, zero_smul]
    let S : Set (Vec 3 × ℝ) := Set.univ ×ˢ Set.Iic (0 : ℝ)
    have hN := normSq_smooth.continuous
    have hc : Continuous
        (fun p : Vec 3 × ℝ => Real.sqrt (vecNormSq p.1 - p.2) * C) := by
      fun_prop
    have hlim : Tendsto
        (fun p : Vec 3 × ℝ => Real.sqrt (vecNormSq p.1 - p.2) * C)
        (𝓝[S] (x, t)) (𝓝 0) := by
      have := hc.continuousWithinAt (x := (x, t)) (s := S)
      simpa [ContinuousWithinAt, hd] using this
    change Tendsto (Function.uncurry localU) (𝓝[S] (x, t)) (𝓝 (localU x t))
    rw [hz, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with p hp'
    have hpt : p.2 ≤ 0 := hp'.2
    change ‖localU p.1 p.2‖ ≤ Real.sqrt (vecNormSq p.1 - p.2) * C
    rw [profile_identity, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (hbound _ (param_bound p.1 p.2 hpt)) (Real.sqrt_nonneg _)

theorem localU_even (x : Vec 3) (t : ℝ) : localU (-x) t = localU x t := by
  have hn : vecNormSq (-x) = vecNormSq x := by
    simp [vecNormSq, vecDot]
  have hq : Q0Vec (-x) = Q0Vec x := by
    funext k
    fin_cases k <;> simp [Q0Vec]
  funext i
  simp only [localU, hn, hq]

theorem localU_param_norm_le_one (x : Vec 3) (t : ℝ) (ht : t ≤ 0) (_h : 0 < vecNormSq x - t) :
    vecNorm (paramV x t) ≤ 1 := by
  exact param_bound x t ht

private def basis3 (j : Fin 3) : Vec 3 := Pi.single j 1

private lemma basis3_same (j : Fin 3) : basis3 j j = 1 := by
  simp [basis3]

private lemma dot_basis3 (x : Vec 3) (j : Fin 3) :
    vecDot x (basis3 j) = x j := by
  simp [vecDot, basis3, Pi.single_apply]

private lemma jet_normSq_basis (x : Vec 3) (j : Fin 3) :
    Jet x (basis3 j) (fun y => vecNormSq y) (2 * x j) := by
  simpa only [dot_basis3] using jet_normSq x (basis3 j)

private lemma jet_Q (x : Vec 3) (k : Fin 5) (j : Fin 3) :
    Jet x (basis3 j) (fun y => Q0Vec y k) (WMat x k j) := by
  have X := jet_coord x (basis3 j)
  fin_cases k
  · refine ((((X 0).pow 2).sub ((X 1).pow 2)).scale (Real.sqrt 3 / 2)).value ?_
    fin_cases j <;> norm_num [WMat, basis3, Pi.single_apply] <;> ring
  · refine (((((X 0).pow 2).add ((X 1).pow 2)).sub
      (((X 2).pow 2).scale 2)).scale (1 / 2)).value ?_
    fin_cases j <;> (norm_num [WMat, basis3, Pi.single_apply]; ring)
  · refine (((X 0).mul (X 1)).scale (Real.sqrt 3)).value ?_
    fin_cases j <;> norm_num [WMat, basis3, Pi.single_apply]
  · refine (((X 0).mul (X 2)).scale (Real.sqrt 3)).value ?_
    fin_cases j <;> norm_num [WMat, basis3, Pi.single_apply]
  · refine (((X 1).mul (X 2)).scale (Real.sqrt 3)).value ?_
    fin_cases j <;> norm_num [WMat, basis3, Pi.single_apply]

private lemma jet_W (x : Vec 3) (k : Fin 5) (j : Fin 3) :
    Jet x (basis3 j) (fun y => WMat y k j) (WMat (basis3 j) k j) := by
  have X := jet_coord x (basis3 j)
  fin_cases k <;> fin_cases j <;>
    first
    | exact jet_const x _ 0
    | exact X 0
    | exact X 1
    | exact (X 0).scale (Real.sqrt 3)
    | exact (X 1).scale (Real.sqrt 3)
    | exact (X 2).scale (Real.sqrt 3)
    | exact (X 1).scale (-Real.sqrt 3)
    | exact (X 2).scale (-2)

private lemma W_trace (k : Fin 5) :
    ∑ j, WMat (basis3 j) k j = 0 := by
  fin_cases k <;> norm_num [sum3, WMat, basis3, Pi.single_apply]

private lemma W_euler (x : Vec 3) (k : Fin 5) :
    ∑ j, WMat x k j * x j = 2 * Q0Vec x k := by
  fin_cases k <;> norm_num [sum3, WMat, Q0Vec] <;> ring

private lemma jet_invRadius_space (x : Vec 3) (t : ℝ) (j : Fin 3)
    (h : 0 < vecNormSq x - t) :
    Jet x (basis3 j) (fun y => invRadius y t) (-x j * invRadius x t ^ 3) := by
  have hd := (jet_normSq_basis x j).sub (jet_const x (basis3 j) t)
  refine (hd.invSqrt h).value ?_
  unfold invRadius
  ring

private lemma jet_invRadius_time (x : Vec 3) (t : ℝ) (h : 0 < vecNormSq x - t) :
    Jet t 1 (fun s => invRadius x s) (invRadius x t ^ 3 / 2) := by
  have hd := (jet_const t 1 (vecNormSq x)).sub (jet_id t)
  refine (hd.invSqrt h).value ?_
  unfold invRadius
  ring

private lemma jet_localU_space (x : Vec 3) (t : ℝ) (i : Fin 10) (j : Fin 3)
    (h : 0 < vecNormSq x - t) :
    Jet x (basis3 j) (fun y => localU y t i) (PField (paramV x t) i j) := by
  have Z := jet_invRadius_space x t j h
  have R := jet_normSq_basis x j
  have Q := jet_Q x (rowIndex i) j
  simp only [localU_exp, P_exp]
  refine ((((Z.scale (rowA i)).add
    ((R.scale (rowC i)).mul (Z.pow 3))).mul Q)).value ?_
  unfold pExpr
  norm_num; ring

theorem localU_spatialGrad_eq_PField (x : Vec 3) (t : ℝ) (h : 0 < vecNormSq x - t) :
    spatialGrad (fun y => localU y t) x = PField (paramV x t) := by
  funext i j
  exact (jet_localU_space x t i j h).fd

private lemma jet_localU_time (x : Vec 3) (t : ℝ) (i : Fin 10)
    (h : 0 < vecNormSq x - t) :
    Jet t 1 (fun s => localU x s i)
      ((rowA i * invRadius x t ^ 3 / 2 +
        3 * rowC i * vecNormSq x * invRadius x t ^ 5 / 2) * Q0Vec x (rowIndex i)) := by
  have Z := jet_invRadius_time x t h
  simp only [localU_exp]
  refine (((Z.scale (rowA i)).add
    ((Z.pow 3).scale (rowC i * vecNormSq x))).mul
      (jet_const t 1 (Q0Vec x (rowIndex i)))).value ?_
  ring

private lemma jet_gW (x : Vec 3) (t a c m : ℝ) (j : Fin 3)
    (h : 0 < vecNormSq x - t) :
    Jet x (basis3 j) (fun y => gW a c m (vecNormSq y) (invRadius y t))
      (gWd a c m (vecNormSq x) (invRadius x t) * x j) := by
  have Z := jet_invRadius_space x t j h
  have R := jet_normSq_basis x j
  refine (((Z.scale (m / 2)).sub
    ((R.scale ((m + a) / 6)).mul (Z.pow 3))).sub
      (((R.pow 2).scale (c / 2)).mul (Z.pow 5))).value ?_
  unfold gWd
  norm_num; ring

private lemma jet_gR (x : Vec 3) (t a c m : ℝ) (j : Fin 3)
    (h : 0 < vecNormSq x - t) :
    Jet x (basis3 j) (fun y => gR a c m (vecNormSq y) (invRadius y t))
      (gRd a c m (vecNormSq x) (invRadius x t) * x j) := by
  have Z := jet_invRadius_space x t j h
  have R := jet_normSq_basis x j
  refine (((Z.pow 3).scale ((m + a) / 3)).add
    ((R.scale c).mul (Z.pow 5))).value ?_
  unfold gRd
  norm_num; ring

private lemma flux_partial (x : Vec 3) (t : ℝ) (i : Fin 10) (j : Fin 3)
    (h : 0 < vecNormSq x - t) :
    pderiv j (fun y => GField (paramV y t) i j) x =
      let a := rowA i
      let c := rowC i
      let m := rowM i
      let k := rowIndex i
      let r := vecNormSq x
      let z := invRadius x t
      gW a c m r z * WMat (basis3 j) k j +
      (gWd a c m r z + gR a c m r z) * (WMat x k j * x j) +
      (gRd a c m r z * Q0Vec x k) * (x j * x j) +
      gR a c m r z * Q0Vec x k := by
  have F := jet_gW x t (rowA i) (rowC i) (rowM i) j h
  have B := jet_gR x t (rowA i) (rowC i) (rowM i) j h
  have W := jet_W x (rowIndex i) j
  have Q := jet_Q x (rowIndex i) j
  have X := jet_coord x (basis3 j) j
  have D := (F.mul W).add ((B.mul Q).mul X)
  simp only [pderiv, G_exp]
  change fderiv ℝ _ x (basis3 j) = _
  rw [D.fd]
  simp only [basis3_same]
  ring

private lemma flux_sum (x : Vec 3) (t : ℝ) (i : Fin 10)
    (h : 0 < vecNormSq x - t) :
    rowDiv (fun y => GField (paramV y t)) x i =
      (rowA i * invRadius x t ^ 3 +
        3 * rowC i * vecNormSq x * invRadius x t ^ 5) * Q0Vec x (rowIndex i) := by
  change (∑ j, pderiv j (fun y => GField (paramV y t) i j) x) = _
  simp only [flux_partial x t i _ h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [W_trace, W_euler]
  have hr : (∑ j, x j * x j) = vecNormSq x := rfl
  rw [hr]
  simp [gW, gR, gWd, gRd, Finset.sum_const]; ring

private lemma fderiv_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → Vec n} {x : E}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) (u : E) :
    fderiv ℝ (fun y => f y i) x u = fderiv ℝ f x u i := by
  let L : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv u

theorem localU_div_GField_eq_two_dt (x : Vec 3) (t : ℝ) (h : 0 < vecNormSq x - t) :
    rowDiv (fun y => GField (paramV y t)) x = (2 : ℝ) • deriv (fun s => localU x s) t := by
  have hd : DifferentiableAt ℝ (fun s => localU x s) t := by
    apply differentiableAt_pi.mpr
    intro i
    exact (jet_localU_time x t i h).diff
  funext i
  rw [flux_sum x t i h, Pi.smul_apply, smul_eq_mul]
  change _ = 2 * (fderiv ℝ (fun s => localU x s) t 1) i
  rw [← fderiv_coord hd i 1, (jet_localU_time x t i h).fd]
  ring

private def axis (s : ℝ) : Vec 3 := ![s, 0, 0]

private lemma axis_normSq (s : ℝ) : vecNormSq (axis s) = s ^ 2 := by
  simp [vecNormSq, vecDot, sum3, axis, sq]

private lemma axis_value (s : ℝ) :
    localU (axis s) 0 1 = 71 / 200 * |s| := by
  by_cases hs : s = 0
  · subst s
    simp [localU, axis_normSq]
  · have ha : 0 < |s| := abs_pos.mpr hs
    have he : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    have hinv : invRadius (axis s) 0 = |s|⁻¹ := by
      unfold invRadius
      rw [axis_normSq, sub_zero, Real.sqrt_sq_eq_abs]
    have hQ1 : Q0Vec (axis s) (rowIndex 1) = (1 / 2 : ℝ) * |s| ^ 2 := by
      have h1 : Q0Vec (axis s) (rowIndex 1) = (1 / 2 : ℝ) * s ^ 2 := by
        simp [Q0Vec, axis, rowIndex]
      rw [h1, he]
    rw [localU_exp, hinv, axis_normSq, he, hQ1]
    simp only [rowA, rowC, show (1 : Fin 10).1 < 5 by decide, ↓reduceIte]
    field_simp [ha.ne']
    ring

theorem localU_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ (fun x => localU x 0) 0 := by
  intro hd
  have ha : DifferentiableAt ℝ axis 0 := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [axis]
  have hz : axis 0 = 0 := by
    funext i
    fin_cases i <;> simp [axis]
  have hu : DifferentiableAt ℝ (fun x => localU x 0 1) (axis 0) := by
    rw [hz]
    exact differentiableAt_pi.mp hd 1
  have hc : DifferentiableAt ℝ (fun s => localU (axis s) 0 1) 0 :=
    hu.comp 0 ha
  have he : (fun s => localU (axis s) 0 1) = (fun s : ℝ => 71 / 200 * |s|) := by
    funext s
    exact axis_value s
  rw [he] at hc
  have hab : DifferentiableAt ℝ (fun s : ℝ => |s|) 0 := by
    have hh := hc.const_mul (200 / 71 : ℝ)
    convert hh using 1
    funext s
    ring
  exact not_differentiableAt_abs_zero hab

private lemma basis_expansion (u : Vec 3) :
    u = ∑ j, u j • basis3 j := by
  funext i
  simp [Finset.sum_apply, basis3, Pi.single_apply]

private lemma scalar_operator_bound (A : Vec 3 →L[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ j, ‖A (basis3 j)‖ ≤ C) :
    ‖A‖ ≤ 3 * C := by
  apply ContinuousLinearMap.opNorm_le_bound A (by positivity)
  intro u
  calc
    ‖A u‖ = ‖∑ j, u j • A (basis3 j)‖ := by
      conv_lhs => rw [basis_expansion u]
      simp [map_sum]
    _ ≤ ∑ j, ‖u j • A (basis3 j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖u‖ * C := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm u j) (hA j) (norm_nonneg _) (norm_nonneg _)
    _ = 3 * C * ‖u‖ := by
      simp; ring

private lemma localU_coord_bound (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ v : Vec 3, vecNorm v ≤ 1 → ‖PField v‖ ≤ C)
    (t : ℝ) (ht : t < 0) (i : Fin 10) (x : Vec 3) :
    ‖fderiv ℝ (fun y => localU y t i) x‖ ≤ 3 * C := by
  have h : 0 < vecNormSq x - t := by linarith [normSq_nonneg x]
  apply scalar_operator_bound _ C hC
  intro j
  rw [(jet_localU_space x t i j h).fd]
  exact (norm_le_pi_norm (PField (paramV x t) i) j).trans
    ((norm_le_pi_norm (PField (paramV x t)) i).trans
      (hbound _ (param_bound x t ht.le)))

private lemma localU_neg_time_bound (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ v : Vec 3, vecNorm v ≤ 1 → ‖PField v‖ ≤ C)
    (t : ℝ) (ht : t < 0) (x y : Vec 3) :
    ‖localU x t - localU y t‖ ≤ 3 * C * ‖x - y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 3 * C * ‖x - y‖)).mpr
  intro i
  have hd : ∀ z ∈ (univ : Set (Vec 3)),
      DifferentiableAt ℝ (fun w => localU w t i) z := by
    intro z _
    have h : 0 < vecNormSq z - t := by linarith [normSq_nonneg z]
    exact (jet_localU_space z t i 0 h).diff
  have hb : ∀ z ∈ (univ : Set (Vec 3)),
      ‖fderiv ℝ (fun w => localU w t i) z‖ ≤ 3 * C := by
    intro z _
    exact localU_coord_bound C hC hbound t ht i z
  exact (convex_univ : Convex ℝ (univ : Set (Vec 3))).norm_image_sub_le_of_norm_fderiv_le
    hd hb (mem_univ x) (mem_univ y)

private lemma localU_time_limit (x : Vec 3) :
    Tendsto (localU x) (𝓝[<] (0 : ℝ)) (𝓝 (localU x 0)) := by
  have hc : ContinuousWithinAt (fun t : ℝ => (x, t)) (Iio 0) 0 := by
    fun_prop
  have hm : MapsTo (fun t : ℝ => (x, t)) (Iio 0)
      (univ ×ˢ Iic (0 : ℝ)) := by
    intro t ht
    exact ⟨mem_univ _, (show t < 0 from ht).le⟩
  have hu := localU_continuousOn (x, 0) ⟨mem_univ _, le_rfl⟩
  exact hu.comp hc hm

private lemma localU_zero_time_bound (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ v : Vec 3, vecNorm v ≤ 1 → ‖PField v‖ ≤ C)
    (x y : Vec 3) :
    ‖localU x 0 - localU y 0‖ ≤ 3 * C * ‖x - y‖ := by
  have hl := ((localU_time_limit x).sub (localU_time_limit y)).norm
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact localU_neg_time_bound C hC hbound t ht x y

theorem localU_lipschitz :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ x y : Vec 3,
      vecNorm (localU x t - localU y t) ≤ L * vecNorm (x - y) := by
  obtain ⟨C, hC, hbound⟩ := uniform_bound PField PField_contDiff.continuous
  refine ⟨Real.sqrt 10 * (3 * C), by positivity, ?_⟩
  intro t ht x y
  have hb : ‖localU x t - localU y t‖ ≤ 3 * C * ‖x - y‖ := by
    rcases lt_or_eq_of_le ht.2 with h | h
    · exact localU_neg_time_bound C hC hbound t h x y
    · subst t
      exact localU_zero_time_bound C hC hbound x y
  calc
    vecNorm (localU x t - localU y t)
        ≤ Real.sqrt 10 * ‖localU x t - localU y t‖ := by
          simpa using vecNorm_le_pi_norm (localU x t - localU y t)
    _ ≤ Real.sqrt 10 * (3 * C * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 10 * (3 * C * vecNorm (x - y)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pi_norm_le_vecNorm (x - y)) (by positivity))
        (Real.sqrt_nonneg _)
    _ = Real.sqrt 10 * (3 * C) * vecNorm (x - y) := by ring

end TorusGradFlow.Proofs
