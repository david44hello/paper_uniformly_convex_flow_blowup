-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic

/-!
# Local Five-Dimensional Self-Similar Profile and Spherical Harmonics (§§4.1–4.3, 4.5)

Constructs the explicit 43-dimensional local profile $U(x, t)$ on $\mathbb{R}^5 \times [-1, 0]$
and polynomial matrix fields $P(v), G(v) \in \mathbb{R}^{43 \times 5}$ from the exact Gram
matrix $C$ and flux inner-product matrix $B$, verifying:
- smoothness of $U$ away from $(0, 0)$ and polynomiality of $P, G$,
- $DU(x, t) = \rho P(s e)$ and $\operatorname{div}(\rho G(s e)) = 2 U_t$,
- tangential cutoff correction identity (Section 2),
- cross contraction $G(se) : P(bh) = M_1 + (z^2 - 1) N_1 + z(M_2 + (z^2 - 1) N_2)$,
- componentwise even/odd parity of $U$ under $x \mapsto -x$,
- local pointwise bounds for the later $L^2$ estimates, a blowup lower bound and the exact terminal norm away from zero.
-/

@[expose] public section

open scoped ContDiff

namespace GradientFlowBlowup5D

/-- Self-similar exponent $\gamma = 101/100$ as a real number. -/
noncomputable def gammaR : ℝ := (gammaQ : ℝ)

/-- Euclidean squared norm on $\mathbb{R}^5$. -/
def norm5Sq (x : Fin 5 → ℝ) : ℝ := ∑ i : Fin 5, (x i) ^ 2

/-- Euclidean norm $|x|$ on $\mathbb{R}^5$. -/
noncomputable def norm5 (x : Fin 5 → ℝ) : ℝ := Real.sqrt (norm5Sq x)

/-- Scaling factor $\rho(x, t) = (|x|^2 - t)^{-\gamma/2}$ for $|x|^2 - t > 0$. -/
noncomputable def rhoVal (x : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  (norm5Sq x - t) ^ (-gammaR / 2)

/-- Similarity coordinate $v(x, t) = s e = x / \sqrt{|x|^2 - t}$ for $|x|^2 - t > 0$. -/
noncomputable def simVec (x : Fin 5 → ℝ) (t : ℝ) : Fin 5 → ℝ :=
  fun i => x i / Real.sqrt (norm5Sq x - t)

namespace LocalProfileAux

/-! ## 1. Exact Cholesky realization of the Gram matrix $C$ and flux matrix $B$ -/

private noncomputable def cR (i j : Fin 5) : ℝ := (gramC i j : ℝ)
private noncomputable def bR (i : Fin 7) (j : Fin 5) : ℝ := (coeffB i j : ℝ)

/-- The even-block Cholesky diagonal entries are the square roots of the positive rationals d0Q, d2Q and d4Q. -/
private def d0Q : ℚ := gramC 0 0
private def d2Q : ℚ := gramC 2 2 - gramC 0 2 ^ 2 / d0Q
private def s24Q : ℚ := gramC 2 4 - gramC 0 4 * gramC 0 2 / d0Q
private def d4Q : ℚ := gramC 4 4 - gramC 0 4 ^ 2 / d0Q - s24Q ^ 2 / d2Q

private lemma d0Q_pos : (0 : ℚ) < d0Q := by
  unfold d0Q gramC gramU gramW muQ; norm_num

private lemma d2Q_pos : (0 : ℚ) < d2Q := by
  unfold d2Q d0Q gramC gramU gramW muQ; norm_num

private lemma d4Q_pos : (0 : ℚ) < d4Q := by
  unfold d4Q s24Q d2Q d0Q gramC gramU gramW muQ; norm_num

private noncomputable def r00 : ℝ := Real.sqrt (d0Q : ℝ)
private noncomputable def r20 : ℝ := (gramC 0 2 : ℝ) / r00
private noncomputable def r22 : ℝ := Real.sqrt (d2Q : ℝ)
private noncomputable def r40 : ℝ := (gramC 0 4 : ℝ) / r00
private noncomputable def r42 : ℝ := (s24Q : ℝ) / r22
private noncomputable def r44 : ℝ := Real.sqrt (d4Q : ℝ)
private noncomputable def rOdd : ℝ := Real.sqrt ((1 : ℝ) / 16000)

private lemma r00_pos : 0 < r00 := Real.sqrt_pos.mpr (by exact_mod_cast d0Q_pos)
private lemma r22_pos : 0 < r22 := Real.sqrt_pos.mpr (by exact_mod_cast d2Q_pos)
private lemma r44_pos : 0 < r44 := Real.sqrt_pos.mpr (by exact_mod_cast d4Q_pos)
private lemma rOdd_pos : 0 < rOdd := Real.sqrt_pos.mpr (by norm_num)

private lemma r00_sq : r00 ^ 2 = (d0Q : ℝ) :=
  Real.sq_sqrt (le_of_lt (by exact_mod_cast d0Q_pos))
private lemma r22_sq : r22 ^ 2 = (d2Q : ℝ) :=
  Real.sq_sqrt (le_of_lt (by exact_mod_cast d2Q_pos))
private lemma r44_sq : r44 ^ 2 = (d4Q : ℝ) :=
  Real.sq_sqrt (le_of_lt (by exact_mod_cast d4Q_pos))
private lemma rOdd_sq : rOdd ^ 2 = (1 : ℝ) / 16000 :=
  Real.sq_sqrt (by norm_num)

/-- Even-mode coefficient vectors $Q_0, Q_2, Q_4 \in E_1 = \mathbb{R}^3$. -/
private noncomputable def Q1vec : Fin 3 → (Fin 3 → ℝ)
  | 0 => ![r00, 0, 0]
  | 1 => ![r20, r22, 0]
  | 2 => ![r40, r42, r44]

/-- Odd-mode coefficient vectors $Q_1, Q_3 \in E_2 = \mathbb{R}^2$. -/
private noncomputable def Q2vec : Fin 2 → (Fin 2 → ℝ)
  | 0 => ![rOdd, 0]
  | 1 => ![0, rOdd]

/-- Even-mode flux vectors $A_0, A_2, A_4, A_6 \in E_1 = \mathbb{R}^3$ via forward substitution. -/
private noncomputable def A1vec (k : Fin 4) : Fin 3 → ℝ :=
  let i : Fin 7 := ⟨2 * k.1, by omega⟩
  let a0 := bR i 0 / r00
  let a1 := (bR i 2 - a0 * r20) / r22
  let a2 := (bR i 4 - a0 * r40 - a1 * r42) / r44
  ![a0, a1, a2]

/-- Odd-mode flux vectors $A_1, A_3, A_5 \in E_2 = \mathbb{R}^2$. -/
private noncomputable def A2vec (k : Fin 3) : Fin 2 → ℝ :=
  let i : Fin 7 := ⟨2 * k.1 + 1, by omega⟩
  ![bR i 1 / rOdd, bR i 3 / rOdd]

private def dot3 (u v : Fin 3 → ℝ) : ℝ := ∑ α : Fin 3, u α * v α
private def dot2 (u v : Fin 2 → ℝ) : ℝ := ∑ β : Fin 2, u β * v β

private lemma Q1_dot_Q1 (a b : Fin 3) :
    dot3 (Q1vec a) (Q1vec b) = cR ⟨2 * a.1, by omega⟩ ⟨2 * b.1, by omega⟩ := by
  have hd0 : (d0Q : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast d0Q_pos)
  have hd2 : (d2Q : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast d2Q_pos)
  have hr0 : r00 ≠ 0 := ne_of_gt r00_pos
  have hr2 : r22 ≠ 0 := ne_of_gt r22_pos
  have hs0 : r00 * r00 = (d0Q : ℝ) := by simpa [sq] using r00_sq
  have hs2 : r22 * r22 = (d2Q : ℝ) := by simpa [sq] using r22_sq
  have hs4 : r44 * r44 = (d4Q : ℝ) := by simpa [sq] using r44_sq
  have hc_sym : ∀ i j : Fin 5, gramC i j = gramC j i := by
    intro i j; unfold gramC; by_cases h : i = j
    · subst h; ring
    · have h' : j ≠ i := Ne.symm h; simp [h, h']; ring
  fin_cases a <;> fin_cases b <;>
    simp only [dot3, Fin.sum_univ_three, Q1vec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, cR, r20, r40, r42]
  · change r00 * r00 + 0 * 0 + 0 * 0 = (gramC 0 0 : ℝ)
    rw [hs0]; simp [d0Q]
  · change r00 * ((gramC 0 2 : ℝ) / r00) + 0 * r22 + 0 * 0 = (gramC 0 2 : ℝ)
    field_simp [hr0]; ring
  · change r00 * ((gramC 0 4 : ℝ) / r00) + 0 * ((s24Q : ℝ) / r22) + 0 * r44 = (gramC 0 4 : ℝ)
    field_simp [hr0]; ring
  · change (gramC 0 2 : ℝ) / r00 * r00 + r22 * 0 + 0 * 0 = (gramC 2 0 : ℝ)
    rw [hc_sym 2 0]; field_simp [hr0]; ring
  · change (gramC 0 2 : ℝ) / r00 * ((gramC 0 2 : ℝ) / r00) + r22 * r22 + 0 * 0 = (gramC 2 2 : ℝ)
    have : (gramC 0 2 : ℝ) / r00 * ((gramC 0 2 : ℝ) / r00) + r22 * r22 =
        (gramC 0 2 : ℝ) ^ 2 / (d0Q : ℝ) + (d2Q : ℝ) := by
      rw [hs2]; field_simp [hr0, hd0]; rw [r00_sq]; ring
    rw [mul_zero, add_zero, this]
    have hq : (gramC 0 2 ^ 2 / d0Q + d2Q : ℚ) = gramC 2 2 := by unfold d2Q; ring
    exact_mod_cast hq
  · change (gramC 0 2 : ℝ) / r00 * ((gramC 0 4 : ℝ) / r00) + r22 * ((s24Q : ℝ) / r22) + 0 * r44 =
        (gramC 2 4 : ℝ)
    have : (gramC 0 2 : ℝ) / r00 * ((gramC 0 4 : ℝ) / r00) + r22 * ((s24Q : ℝ) / r22) =
        (gramC 0 2 : ℝ) * (gramC 0 4 : ℝ) / (d0Q : ℝ) + (s24Q : ℝ) := by
      field_simp [hr0, hr2, hd0]; rw [r00_sq]; ring
    rw [zero_mul, add_zero, this]
    have hq : (gramC 0 2 * gramC 0 4 / d0Q + s24Q : ℚ) = gramC 2 4 := by
      unfold s24Q; ring
    exact_mod_cast hq
  · change (gramC 0 4 : ℝ) / r00 * r00 + (s24Q : ℝ) / r22 * 0 + r44 * 0 = (gramC 4 0 : ℝ)
    rw [hc_sym 4 0]; field_simp [hr0]; ring
  · change (gramC 0 4 : ℝ) / r00 * ((gramC 0 2 : ℝ) / r00) + (s24Q : ℝ) / r22 * r22 + r44 * 0 =
        (gramC 4 2 : ℝ)
    rw [hc_sym 4 2]
    have : (gramC 0 4 : ℝ) / r00 * ((gramC 0 2 : ℝ) / r00) + (s24Q : ℝ) / r22 * r22 =
        (gramC 0 4 : ℝ) * (gramC 0 2 : ℝ) / (d0Q : ℝ) + (s24Q : ℝ) := by
      field_simp [hr0, hr2, hd0]; rw [r00_sq]; ring
    rw [mul_zero, add_zero, this]
    have hq : (gramC 0 4 * gramC 0 2 / d0Q + s24Q : ℚ) = gramC 2 4 := by
      unfold s24Q; ring
    exact_mod_cast hq
  · change (gramC 0 4 : ℝ) / r00 * ((gramC 0 4 : ℝ) / r00) +
        (s24Q : ℝ) / r22 * ((s24Q : ℝ) / r22) + r44 * r44 = (gramC 4 4 : ℝ)
    have : (gramC 0 4 : ℝ) / r00 * ((gramC 0 4 : ℝ) / r00) +
        (s24Q : ℝ) / r22 * ((s24Q : ℝ) / r22) + r44 * r44 =
        (gramC 0 4 : ℝ) ^ 2 / (d0Q : ℝ) + (s24Q : ℝ) ^ 2 / (d2Q : ℝ) + (d4Q : ℝ) := by
      rw [hs4]; field_simp [hr0, hr2, hd0, hd2]; rw [r00_sq, r22_sq]; ring
    rw [this]
    have hq : (gramC 0 4 ^ 2 / d0Q + s24Q ^ 2 / d2Q + d4Q : ℚ) = gramC 4 4 := by
      unfold d4Q; ring
    exact_mod_cast hq

private lemma Q2_dot_Q2 (a b : Fin 2) :
    dot2 (Q2vec a) (Q2vec b) = cR ⟨2 * a.1 + 1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩ := by
  have hs : rOdd * rOdd = (1 : ℝ) / 16000 := by simpa [sq] using rOdd_sq
  fin_cases a <;> fin_cases b <;>
    simp only [dot2, Fin.sum_univ_two, Q2vec, Matrix.cons_val_zero, Matrix.cons_val_one,
      cR, gramC, gramU, gramW] <;>
    norm_num [hs]

private lemma A1_dot_Q1 (k : Fin 4) (b : Fin 3) :
    dot3 (A1vec k) (Q1vec b) = bR ⟨2 * k.1, by omega⟩ ⟨2 * b.1, by omega⟩ := by
  have hr0 : r00 ≠ 0 := ne_of_gt r00_pos
  have hr2 : r22 ≠ 0 := ne_of_gt r22_pos
  have hr4 : r44 ≠ 0 := ne_of_gt r44_pos
  fin_cases b <;>
    simp only [dot3, Fin.sum_univ_three, A1vec, Q1vec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · change _ = bR ⟨2 * k.1, by omega⟩ 0; field_simp [hr0]; ring
  · change _ = bR ⟨2 * k.1, by omega⟩ 2; field_simp [hr0, hr2]; ring
  · change _ = bR ⟨2 * k.1, by omega⟩ 4; field_simp [hr0, hr2, hr4]; ring

private lemma A2_dot_Q2 (k : Fin 3) (b : Fin 2) :
    dot2 (A2vec k) (Q2vec b) = bR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩ := by
  have hr : rOdd ≠ 0 := ne_of_gt rOdd_pos
  fin_cases b <;>
    simp only [dot2, Fin.sum_univ_two, A2vec, Q2vec, Matrix.cons_val_zero, Matrix.cons_val_one]
  · change _ = bR ⟨2 * k.1 + 1, by omega⟩ 1; field_simp [hr]; ring
  · change _ = bR ⟨2 * k.1 + 1, by omega⟩ 3; field_simp [hr]; ring

/-! ## 2. Explicit 14-dimensional orthonormal basis of $\operatorname{Sym}_0(5)$ and $H_2(x)$ -/

/-- Homogeneous harmonic quadratic polynomial $H_2 : \mathbb{R}^5 \to \mathbb{R}^{14}$
representing $r^2 Y_2(e) = \sqrt{5/4}(x \otimes x - \frac{|x|^2}{5} I_5)$ in an orthonormal basis
of $\operatorname{Sym}_0(5)$. -/
private noncomputable def H2 (x : Fin 5 → ℝ) : Fin 14 → ℝ
  | ⟨0, _⟩  => Real.sqrt (5 / 2) * (x 0 * x 1)
  | ⟨1, _⟩  => Real.sqrt (5 / 2) * (x 0 * x 2)
  | ⟨2, _⟩  => Real.sqrt (5 / 2) * (x 0 * x 3)
  | ⟨3, _⟩  => Real.sqrt (5 / 2) * (x 0 * x 4)
  | ⟨4, _⟩  => Real.sqrt (5 / 2) * (x 1 * x 2)
  | ⟨5, _⟩  => Real.sqrt (5 / 2) * (x 1 * x 3)
  | ⟨6, _⟩  => Real.sqrt (5 / 2) * (x 1 * x 4)
  | ⟨7, _⟩  => Real.sqrt (5 / 2) * (x 2 * x 3)
  | ⟨8, _⟩  => Real.sqrt (5 / 2) * (x 2 * x 4)
  | ⟨9, _⟩  => Real.sqrt (5 / 2) * (x 3 * x 4)
  | ⟨10, _⟩ => Real.sqrt (5 / 8) * (x 0 ^ 2 - x 1 ^ 2)
  | ⟨11, _⟩ => Real.sqrt (5 / 24) * (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2)
  | ⟨12, _⟩ => Real.sqrt (5 / 48) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 3 * x 3 ^ 2)
  | ⟨13, _⟩ => Real.sqrt (5 / 80) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 4 * x 4 ^ 2)

/-- Explicit Jacobian $DH_2(x) \in \mathbb{R}^{14 \times 5}$ (linear in $x$). -/
private noncomputable def DH2 (x : Fin 5 → ℝ) : Mat 14 5
  | ⟨0, _⟩,  j => Real.sqrt (5 / 2) * ((if j = 0 then x 1 else 0) + (if j = 1 then x 0 else 0))
  | ⟨1, _⟩,  j => Real.sqrt (5 / 2) * ((if j = 0 then x 2 else 0) + (if j = 2 then x 0 else 0))
  | ⟨2, _⟩,  j => Real.sqrt (5 / 2) * ((if j = 0 then x 3 else 0) + (if j = 3 then x 0 else 0))
  | ⟨3, _⟩,  j => Real.sqrt (5 / 2) * ((if j = 0 then x 4 else 0) + (if j = 4 then x 0 else 0))
  | ⟨4, _⟩,  j => Real.sqrt (5 / 2) * ((if j = 1 then x 2 else 0) + (if j = 2 then x 1 else 0))
  | ⟨5, _⟩,  j => Real.sqrt (5 / 2) * ((if j = 1 then x 3 else 0) + (if j = 3 then x 1 else 0))
  | ⟨6, _⟩,  j => Real.sqrt (5 / 2) * ((if j = 1 then x 4 else 0) + (if j = 4 then x 1 else 0))
  | ⟨7, _⟩,  j => Real.sqrt (5 / 2) * ((if j = 2 then x 3 else 0) + (if j = 3 then x 2 else 0))
  | ⟨8, _⟩,  j => Real.sqrt (5 / 2) * ((if j = 2 then x 4 else 0) + (if j = 4 then x 2 else 0))
  | ⟨9, _⟩,  j => Real.sqrt (5 / 2) * ((if j = 3 then x 4 else 0) + (if j = 4 then x 3 else 0))
  | ⟨10, _⟩, j => Real.sqrt (5 / 8) * ((if j = 0 then 2 * x 0 else 0) - (if j = 1 then 2 * x 1 else 0))
  | ⟨11, _⟩, j => Real.sqrt (5 / 24) * ((if j = 0 then 2 * x 0 else 0) + (if j = 1 then 2 * x 1 else 0) -
      (if j = 2 then 4 * x 2 else 0))
  | ⟨12, _⟩, j => Real.sqrt (5 / 48) * ((if j = 0 then 2 * x 0 else 0) + (if j = 1 then 2 * x 1 else 0) +
      (if j = 2 then 2 * x 2 else 0) - (if j = 3 then 6 * x 3 else 0))
  | ⟨13, _⟩, j => Real.sqrt (5 / 80) * ((if j = 0 then 2 * x 0 else 0) + (if j = 1 then 2 * x 1 else 0) +
      (if j = 2 then 2 * x 2 else 0) + (if j = 3 then 2 * x 3 else 0) - (if j = 4 then 8 * x 4 else 0))

private lemma H2_contDiff : ContDiff ℝ ∞ H2 := by
  rw [contDiff_pi]
  intro m
  fin_cases m <;> dsimp [H2] <;> fun_prop

private lemma DH2_contDiff : ContDiff ℝ ∞ DH2 := by
  rw [contDiff_pi]; intro m; rw [contDiff_pi]; intro j
  fin_cases m <;> fin_cases j <;> dsimp [DH2] <;> fun_prop

private lemma H2_neg (x : Fin 5 → ℝ) : H2 (-x) = H2 x := by
  funext m; fin_cases m <;> simp [H2]

private lemma H2_smul (c : ℝ) (x : Fin 5 → ℝ) : H2 (c • x) = c ^ 2 • H2 x := by
  funext m; fin_cases m <;> simp [H2, Pi.smul_apply] <;> ring

private lemma DH2_smul (c : ℝ) (x : Fin 5 → ℝ) : DH2 (c • x) = c • DH2 x := by
  funext m j; fin_cases m <;> fin_cases j <;> simp [DH2, Pi.smul_apply] <;> ring

private lemma hasDerivAt_line {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun s : ℝ => x + s • (Pi.single j (1 : ℝ) : Fin n → ℝ))
      (Pi.single j (1 : ℝ)) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin n → ℝ)).const_add x

private lemma hasDerivAt_coord (x : Fin 5 → ℝ) (i j : Fin 5) :
    HasDerivAt (fun s : ℝ => (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) i)
      (if i = j then 1 else 0) 0 := by
  have h : (fun s : ℝ => (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) i) =
      fun s : ℝ => x i + s * (if i = j then 1 else 0) := by
    funext s; by_cases hij : i = j <;> simp [hij]
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (x i)

private lemma hasDerivAt_along_line {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    HasDerivAt (fun s : ℝ => f (x + s • (Pi.single j (1 : ℝ) : Fin n → ℝ))) (partialX f j x) 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f x)
      ((fun s : ℝ => x + s • (Pi.single j (1 : ℝ) : Fin n → ℝ)) 0) := by
    simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 (hasDerivAt_line x j)

private lemma partialX_eq_deriv_line {n : ℕ} {f : (Fin n → ℝ) → ℝ} {j : Fin n} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ => f (x + s • (Pi.single j (1 : ℝ) : Fin n → ℝ))) d 0) :
    partialX f j x = d :=
  (hasDerivAt_along_line hf j).unique hd

private lemma partialX_coord (i j : Fin 5) (x : Fin 5 → ℝ) :
    partialX (fun y : Fin 5 → ℝ => y i) j x = if i = j then 1 else 0 :=
  partialX_eq_deriv_line (differentiableAt_pi.mp differentiableAt_id i) (hasDerivAt_coord x i j)

private lemma partialX_norm5Sq (j : Fin 5) (x : Fin 5 → ℝ) :
    partialX norm5Sq j x = 2 * x j := by
  have hf : DifferentiableAt ℝ norm5Sq x := by
    unfold norm5Sq; fun_prop
  apply partialX_eq_deriv_line hf
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ i : Fin 5, ((x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) i) ^ 2)
      (∑ i : Fin 5, 2 * (x + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) i ^ 1 *
        (if i = j then 1 else 0)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hi : HasDerivAt (fun s : ℝ => ((x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) i) ^ 2)
        (2 * (x + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) i ^ (2 - 1) *
          (if i = j then 1 else 0)) 0 :=
      (hasDerivAt_coord x i j).pow 2
    exact hi
  have hval : ∑ i : Fin 5, 2 * (x + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) i ^ 1 *
      (if i = j then 1 else 0) = 2 * x j := by
    simp
  rw [hval] at hsum
  exact hsum

private lemma hasDerivAt_norm5Sq_line (x : Fin 5 → ℝ) (j : Fin 5) :
    HasDerivAt (fun s : ℝ => norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ))) (2 * x j) 0 := by
  have hf : DifferentiableAt ℝ norm5Sq x := by unfold norm5Sq; fun_prop
  simpa [partialX_norm5Sq] using hasDerivAt_along_line hf j

private lemma contDiffOn_sqrt_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {S : Set E} (hf : ContDiffOn ℝ ∞ f S) (hpos : ∀ x ∈ S, 0 < f x) :
    ContDiffOn ℝ ∞ (fun x => Real.sqrt (f x)) S := by
  have heq : Set.EqOn (fun x => Real.sqrt (f x)) (fun x => (f x) ^ ((1 : ℝ) / 2)) S := by
    intro x _; exact Real.sqrt_eq_rpow (f x)
  exact (hf.rpow_const_of_ne (fun x hx => ne_of_gt (hpos x hx))).congr heq

private lemma differentiableAt_sqrt_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hpos : 0 < f x) :
    DifferentiableAt ℝ (fun y => Real.sqrt (f y)) x := by
  have heq : (fun y => Real.sqrt (f y)) = fun y => (f y) ^ ((1 : ℝ) / 2) := by
    funext y; exact Real.sqrt_eq_rpow (f y)
  rw [heq]
  exact hf.rpow_const (Or.inl (ne_of_gt hpos))

private lemma diffAt_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) x := by
  have h : (fun y => f y / g y) = f * g⁻¹ := by
    funext y; simp [div_eq_mul_inv]
  rw [h]
  exact hf.mul (hg.inv hg0)

private lemma hasDerivAt_sqrt_of_pos {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hpos : 0 < f x) :
    HasDerivAt (fun s => Real.sqrt (f s)) (f' / (2 * Real.sqrt (f x))) x := by
  have heq : (fun s => Real.sqrt (f s)) = fun s => (f s) ^ ((1 : ℝ) / 2) := by
    funext s; exact Real.sqrt_eq_rpow (f s)
  rw [heq]
  have hd := hf.rpow_const (Or.inl (ne_of_gt hpos)) (p := (1 : ℝ) / 2)
  convert hd using 1
  have hpow : (f x) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (f x))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hpos)]; congr 1; ring
  rw [hpow]; ring

private lemma hasDerivAt_pi_fin {n : ℕ} {f : ℝ → (Fin n → ℝ)} {d : Fin n → ℝ} {t : ℝ}
    (h : ∀ a : Fin n, HasDerivAt (fun s => f s a) (d a) t) :
    HasDerivAt f d t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt f (ContinuousLinearMap.pi fun a =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (d a)) t :=
    hasFDerivAt_pi.mpr fun a => (h a).hasFDerivAt
  convert hpi using 1
  ext a
  simp

private lemma partialX_H2 (m : Fin 14) (j : Fin 5) (x : Fin 5 → ℝ) :
    partialX (fun y => H2 y m) j x = DH2 x m j := by
  have hf : DifferentiableAt ℝ (fun y => H2 y m) x :=
    ((contDiff_pi.mp H2_contDiff m).differentiable (by simp)).differentiableAt
  apply partialX_eq_deriv_line hf
  have hc (i : Fin 5) := hasDerivAt_coord x i j
  have hsq (i : Fin 5) :
      HasDerivAt (fun s : ℝ => ((x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) i) ^ 2)
        (if j = i then 2 * x i else 0) 0 := by
    have := (hc i).pow 2
    convert this using 1
    by_cases h : j = i <;> simp [h, eq_comm]
  have hmul (a b : Fin 5) :
      HasDerivAt (fun s : ℝ => (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) a *
        (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) b)
        ((if j = a then x b else 0) + (if j = b then x a else 0)) 0 := by
    have := (hc a).mul (hc b)
    convert this using 1
    by_cases ha : j = a <;> by_cases hb : j = b <;> simp [ha, hb, eq_comm]
  fin_cases m <;> dsimp [H2, DH2]
  · exact (hmul 0 1).const_mul _
  · exact (hmul 0 2).const_mul _
  · exact (hmul 0 3).const_mul _
  · exact (hmul 0 4).const_mul _
  · exact (hmul 1 2).const_mul _
  · exact (hmul 1 3).const_mul _
  · exact (hmul 1 4).const_mul _
  · exact (hmul 2 3).const_mul _
  · exact (hmul 2 4).const_mul _
  · exact (hmul 3 4).const_mul _
  · exact ((hsq 0).sub (hsq 1)).const_mul _
  · convert (((hsq 0).add (hsq 1)).sub ((hsq 2).const_mul 2)).const_mul (Real.sqrt (5 / 24)) using 1
    by_cases h2 : j = 2
    · simp [h2]; ring
    · simp [h2]
  · convert ((((hsq 0).add (hsq 1)).add (hsq 2)).sub ((hsq 3).const_mul 3)).const_mul (Real.sqrt (5 / 48)) using 1
    by_cases h3 : j = 3
    · simp [h3]; ring
    · simp [h3]
  · convert (((((hsq 0).add (hsq 1)).add (hsq 2)).add (hsq 3)).sub ((hsq 4).const_mul 4)).const_mul (Real.sqrt (5 / 80)) using 1
    by_cases h4 : j = 4
    · simp [h4]; ring
    · simp [h4]

private lemma H2_euler (x : Fin 5 → ℝ) (m : Fin 14) :
    ∑ j : Fin 5, DH2 x m j * x j = 2 * H2 x m := by
  fin_cases m <;>
    simp [Fin.sum_univ_five, H2, DH2] <;> ring

private lemma partialX_const_mul {f : (Fin 5 → ℝ) → ℝ} {c : ℝ} {j : Fin 5} {x : Fin 5 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialX (fun y => c * f y) j x = c * partialX f j x := by
  unfold partialX
  rw [fderiv_const_mul hf]
  simp

private lemma partialX_add {f g : (Fin 5 → ℝ) → ℝ} {j : Fin 5} {x : Fin 5 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialX (fun y => f y + g y) j x = partialX f j x + partialX g j x := by
  unfold partialX
  change fderiv ℝ (f + g) x (Pi.single j 1) = _
  rw [fderiv_add hf hg]
  simp

private lemma partialX_sub {f g : (Fin 5 → ℝ) → ℝ} {j : Fin 5} {x : Fin 5 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialX (fun y => f y - g y) j x = partialX f j x - partialX g j x := by
  unfold partialX
  change fderiv ℝ (f - g) x (Pi.single j 1) = _
  rw [fderiv_sub hf hg]
  simp

private lemma partialX_const {c : ℝ} {j : Fin 5} {x : Fin 5 → ℝ} :
    partialX (fun _ : Fin 5 → ℝ => c) j x = 0 := by
  unfold partialX
  simp

private lemma H2_harmonic (x : Fin 5 → ℝ) (m : Fin 14) :
    ∑ j : Fin 5, partialX (fun y => DH2 y m j) j x = 0 := by
  have hd_cmul (c1 c2 : ℝ) (i j : Fin 5) :
      partialX (fun y : Fin 5 → ℝ => c1 * (c2 * y i)) j x = c1 * (c2 * (if i = j then 1 else 0)) := by
    rw [partialX_const_mul ((differentiableAt_pi.mp differentiableAt_id i).const_mul c2),
      partialX_const_mul (differentiableAt_pi.mp differentiableAt_id i), partialX_coord]
  have hd_mul (c : ℝ) (i j : Fin 5) :
      partialX (fun y : Fin 5 → ℝ => c * y i) j x = c * (if i = j then 1 else 0) := by
    rw [partialX_const_mul (differentiableAt_pi.mp differentiableAt_id i), partialX_coord]
  have hd_neg (c1 c2 : ℝ) (i j : Fin 5) :
      partialX (fun y : Fin 5 → ℝ => c1 * -(c2 * y i)) j x = -(c1 * (c2 * (if i = j then 1 else 0))) := by
    have hrew : (fun y : Fin 5 → ℝ => c1 * -(c2 * y i)) = fun y => (-c1) * (c2 * y i) := by
      funext y; ring
    rw [hrew, hd_cmul]; ring
  fin_cases m <;>
    simp only [Fin.sum_univ_five, DH2, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, sub_zero, zero_sub, mul_zero,
      partialX_const, hd_cmul, hd_mul, hd_neg] <;>
    ring

private lemma sum_fin14 {R : Type*} [AddCommMonoid R] (f : Fin 14 → R) :
    ∑ m : Fin 14, f m =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma H2_inner (x y : Fin 5 → ℝ) :
    ∑ m : Fin 14, H2 x m * H2 y m =
      (5 / 4 : ℝ) * ((∑ i : Fin 5, x i * y i) ^ 2 - (1 / 5 : ℝ) * norm5Sq x * norm5Sq y) := by
  have h1 : Real.sqrt (5 / 2) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt (5 / 24) ^ 2 = 5 / 24 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt (5 / 48) ^ 2 = 5 / 48 := Real.sq_sqrt (by norm_num)
  rw [sum_fin14]
  simp only [H2, norm5Sq, Fin.sum_univ_five]
  ring_nf
  simp only [h1, h2, h3, h4]
  ring

private lemma H2_normSq (x : Fin 5 → ℝ) :
    ∑ m : Fin 14, (H2 x m) ^ 2 = (norm5Sq x) ^ 2 := by
  have h := H2_inner x x
  have hsq : ∑ i : Fin 5, x i * x i = norm5Sq x := by
    unfold norm5Sq; congr 1; funext i; ring
  rw [hsq] at h
  have h' : ∑ m : Fin 14, (H2 x m) ^ 2 = ∑ m : Fin 14, H2 x m * H2 x m := by
    congr 1; funext m; ring
  rw [h', h]; ring

private lemma DH2_dot_H2y (x y : Fin 5 → ℝ) :
    ∑ m : Fin 14, ∑ j : Fin 5, DH2 x m j * (H2 y m * y j) =
      2 * (∑ i : Fin 5, x i * y i) * norm5Sq y := by
  have h1 : Real.sqrt (5 / 2) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt (5 / 24) ^ 2 = 5 / 24 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt (5 / 48) ^ 2 = 5 / 48 := Real.sq_sqrt (by norm_num)
  rw [sum_fin14]
  simp only [Fin.sum_univ_five, H2, DH2, norm5Sq,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, zero_add, add_zero, sub_zero]
  ring_nf
  simp only [h1, h2, h3, h4]
  ring

private lemma DH2_frobInner (x y : Fin 5 → ℝ) :
    ∑ m : Fin 14, ∑ j : Fin 5, DH2 x m j * DH2 y m j = 14 * (∑ i : Fin 5, x i * y i) := by
  have h1 : Real.sqrt (5 / 2) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt (5 / 24) ^ 2 = 5 / 24 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt (5 / 48) ^ 2 = 5 / 48 := Real.sq_sqrt (by norm_num)
  rw [sum_fin14]
  simp only [Fin.sum_univ_five, DH2,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero, sub_zero]
  ring_nf
  simp only [h1, h2, h3, h4]
  ring

/-! ## 3. Polynomial coefficient functions $q_l, p_l, a_l, d_l$ and their reduced forms -/

/-- Even-mode $q_1(s) = \sum_{k=0}^2 s^{2k} Q_{2k} \in \mathbb{R}^3$ as a function of $u = s^2$. -/
private noncomputable def q1Hat (u : ℝ) (α : Fin 3) : ℝ :=
  Q1vec 0 α + u * Q1vec 1 α + u ^ 2 * Q1vec 2 α

/-- Reduced $(p_1(s) - q_1(s)) / s^2$ as a function of $u = s^2$. -/
private noncomputable def p1Tilde (u : ℝ) (α : Fin 3) : ℝ :=
  (2 * Q1vec 1 α - gammaR * Q1vec 0 α) +
  u * (4 * Q1vec 2 α - (gammaR + 2) * Q1vec 1 α) +
  u ^ 2 * (-(gammaR + 4) * Q1vec 2 α)

/-- Odd-mode $\hat q_2(u) = q_2(s) / s = Q_1 + u Q_3 \in \mathbb{R}^2$. -/
private noncomputable def q2Hat (u : ℝ) (β : Fin 2) : ℝ :=
  Q2vec 0 β + u * Q2vec 1 β

/-- Reduced $(p_2(s) - 2 q_2(s)) / s^3$ as a function of $u = s^2$. -/
private noncomputable def p2Tilde (u : ℝ) (β : Fin 2) : ℝ :=
  (2 * Q2vec 1 β - (gammaR + 1) * Q2vec 0 β) +
  u * (-(gammaR + 3) * Q2vec 1 β)

/-- Even-mode $a_1(s) = \sum_{k=0}^3 s^{2k} A_{2k} \in \mathbb{R}^3$ as a function of $u = s^2$. -/
private noncomputable def a1Hat (u : ℝ) (α : Fin 3) : ℝ :=
  A1vec 0 α + u * A1vec 1 α + u ^ 2 * A1vec 2 α + u ^ 3 * A1vec 3 α

/-- Even-mode $d_1(s) \in \mathbb{R}^3$ as a function of $u = s^2$. -/
private noncomputable def d1Hat (u : ℝ) (α : Fin 3) : ℝ :=
  4 * A1vec 0 α +
  u * (6 * A1vec 1 α - gammaR * (A1vec 0 α + Q1vec 0 α)) +
  u ^ 2 * (8 * A1vec 2 α - (gammaR + 2) * (A1vec 1 α + Q1vec 1 α)) +
  u ^ 3 * (10 * A1vec 3 α - (gammaR + 4) * (A1vec 2 α + Q1vec 2 α)) +
  u ^ 4 * (-(gammaR + 6) * A1vec 3 α)

/-- Reduced $(a_1(s) - d_1(s)/4) / s^2$ as a function of $u = s^2$. -/
private noncomputable def g1Tilde (u : ℝ) (α : Fin 3) : ℝ :=
  (1 / 4 : ℝ) * (
    (gammaR * (A1vec 0 α + Q1vec 0 α) - 2 * A1vec 1 α) +
    u * ((gammaR + 2) * (A1vec 1 α + Q1vec 1 α) - 4 * A1vec 2 α) +
    u ^ 2 * ((gammaR + 4) * (A1vec 2 α + Q1vec 2 α) - 6 * A1vec 3 α) +
    u ^ 3 * ((gammaR + 6) * A1vec 3 α))

/-- Odd-mode $\hat a_2(u) = a_2(s) / s = A_1 + u A_3 + u^2 A_5 \in \mathbb{R}^2$. -/
private noncomputable def a2Hat (u : ℝ) (β : Fin 2) : ℝ :=
  A2vec 0 β + u * A2vec 1 β + u ^ 2 * A2vec 2 β

/-- Odd-mode $\hat d_2(u) = d_2(s) / s \in \mathbb{R}^2$. -/
private noncomputable def d2Hat (u : ℝ) (β : Fin 2) : ℝ :=
  5 * A2vec 0 β +
  u * (7 * A2vec 1 β - (gammaR + 1) * (A2vec 0 β + Q2vec 0 β)) +
  u ^ 2 * (9 * A2vec 2 β - (gammaR + 3) * (A2vec 1 β + Q2vec 1 β)) +
  u ^ 3 * (-(gammaR + 5) * A2vec 2 β)

/-- Reduced $(a_2(s) - d_2(s)/5) / s^3$ as a function of $u = s^2$. -/
private noncomputable def g2Tilde (u : ℝ) (β : Fin 2) : ℝ :=
  (1 / 5 : ℝ) * (
    ((gammaR + 1) * (A2vec 0 β + Q2vec 0 β) - 2 * A2vec 1 β) +
    u * ((gammaR + 3) * (A2vec 1 β + Q2vec 1 β) - 4 * A2vec 2 β) +
    u ^ 2 * ((gammaR + 5) * A2vec 2 β))

private lemma g1Tilde_spec (u : ℝ) (α : Fin 3) :
    u * g1Tilde u α = a1Hat u α - d1Hat u α / 4 := by
  unfold g1Tilde a1Hat d1Hat; ring

private lemma g2Tilde_spec (u : ℝ) (β : Fin 2) :
    u * g2Tilde u β = a2Hat u β - d2Hat u β / 5 := by
  unfold g2Tilde a2Hat d2Hat; ring

/-! ## 4. Explicit fields $U, P, G, T_{\text{corr}}$ on $\mathbb{R}^{43}$ -/

/-- Pack $(E_1 \otimes \mathbb{R}^5) \oplus (E_2 \otimes \mathbb{R}^{14})$ into `Fin 43`. -/
private def packVec {R : Type*} (f1 : Fin 3 → Fin 5 → R) (f2 : Fin 2 → Fin 14 → R) :
    Fin 43 → R := fun a =>
  if h : a.1 < 15 then
    f1 ⟨a.1 / 5, by omega⟩ ⟨a.1 % 5, by omega⟩
  else
    f2 ⟨(a.1 - 15) / 14, by omega⟩ ⟨(a.1 - 15) % 14, by omega⟩

private lemma sum_fin43_pack {R : Type*} [AddCommMonoid R]
    (f1 : Fin 3 → Fin 5 → R) (f2 : Fin 2 → Fin 14 → R) :
    (∑ a : Fin 43, packVec f1 f2 a) =
      (∑ α : Fin 3, ∑ k : Fin 5, f1 α k) + (∑ β : Fin 2, ∑ m : Fin 14, f2 β m) := by
  -- Use explicit equivalence `Fin 43 ≃ (Fin 3 × Fin 5) ⊕ (Fin 2 × Fin 14)`
  let e : Fin 43 ≃ (Fin 3 × Fin 5) ⊕ (Fin 2 × Fin 14) :=
    { toFun := fun a =>
        if h : a.1 < 15 then Sum.inl (⟨a.1 / 5, by omega⟩, ⟨a.1 % 5, by omega⟩)
        else Sum.inr (⟨(a.1 - 15) / 14, by omega⟩, ⟨(a.1 - 15) % 14, by omega⟩)
      invFun := fun
        | Sum.inl (α, k) => ⟨5 * α.1 + k.1, by omega⟩
        | Sum.inr (β, m) => ⟨15 + 14 * β.1 + m.1, by omega⟩
      left_inv := fun a => by
        by_cases h : a.1 < 15 <;> simp [h] <;> ext <;> dsimp <;> omega
      right_inv := fun
        | Sum.inl (α, k) => by
            have hlt : 5 * α.1 + k.1 < 15 := by omega
            simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
            exact ⟨by ext; dsimp; omega, by ext; dsimp; omega⟩
        | Sum.inr (β, m) => by
            have hge : ¬(15 + 14 * β.1 + m.1 < 15) := by omega
            simp only [hge, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
            exact ⟨by ext; dsimp; omega, by ext; dsimp; omega⟩ }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro k _
    have hlt : 5 * α.1 + k.1 < 15 := by omega
    simp only [e, Equiv.coe_fn_symm_mk, packVec, hlt, ↓reduceDIte]
    congr 1 <;> ext <;> dsimp <;> omega
  · apply Finset.sum_congr rfl; intro β _
    apply Finset.sum_congr rfl; intro m _
    have hge : ¬(15 + 14 * β.1 + m.1 < 15) := by omega
    simp only [e, Equiv.coe_fn_symm_mk, packVec, hge, ↓reduceDIte]
    congr 1 <;> ext <;> dsimp <;> omega

/-- Explicit local profile $U(x, t) \in \mathbb{R}^{43}$ (manifestly smooth on $|x|^2 - t > 0$). -/
private noncomputable def Uloc (x : Fin 5 → ℝ) (t : ℝ) : Fin 43 → ℝ :=
  let w := norm5Sq x - t
  let u := norm5Sq x / w
  packVec
    (fun α k => w ^ (-gammaR / 2) * q1Hat u α * x k)
    (fun β m => w ^ (-(gammaR + 1) / 2) * q2Hat u β * H2 x m)

/-- Explicit polynomial matrix field $P(v) \in \mathbb{R}^{43 \times 5}$. -/
private noncomputable def Ploc (v : Fin 5 → ℝ) : Mat 43 5 :=
  let u := norm5Sq v
  packVec
    (fun α k j => q1Hat u α * (if k = j then 1 else 0) + p1Tilde u α * (v k * v j))
    (fun β m j => q2Hat u β * DH2 v m j + p2Tilde u β * (H2 v m * v j))

/-- Explicit polynomial matrix field $G(v) \in \mathbb{R}^{43 \times 5}$. -/
private noncomputable def Gloc (v : Fin 5 → ℝ) : Mat 43 5 :=
  let u := norm5Sq v
  packVec
    (fun α k j => (d1Hat u α / 4) * (if k = j then 1 else 0) + g1Tilde u α * (v k * v j))
    (fun β m j => (d2Hat u β / 10) * DH2 v m j + g2Tilde u β * (H2 v m * v j))

/-- Explicit tangential cutoff correction field $T_{\text{corr}}(x, t) \in \mathbb{R}^{43 \times 5}$
for $x \ne 0$, $|x|^2 - t > 0$. -/
private noncomputable def Tloc (x : Fin 5 → ℝ) (t : ℝ) : Mat 43 5 :=
  let r2 := norm5Sq x
  let r := Real.sqrt r2
  let w := r2 - t
  let u := r2 / w
  packVec
    (fun α k j =>
      (w ^ (-gammaR / 2) * a1Hat u α / 8) * (r * (if k = j then 1 else 0) - x k * x j / r))
    (fun β m j =>
      (w ^ (-(gammaR + 1) / 2) * r * a2Hat u β / 20) * (DH2 x m j - 2 * H2 x m * x j / r2))

/-! ## 5. Smoothness and parity -/

private lemma contDiff_norm5Sq : ContDiff ℝ ∞ norm5Sq := by
  unfold norm5Sq; fun_prop

private lemma Uloc_smooth :
    ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => Uloc p.1 p.2)
      {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 - p.2} := by
  rw [contDiffOn_pi]
  intro a
  have hw : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => norm5Sq p.1 - p.2) :=
    (contDiff_norm5Sq.comp contDiff_fst).sub contDiff_snd
  have hr2 : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => norm5Sq p.1) :=
    contDiff_norm5Sq.comp contDiff_fst
  have hu : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => norm5Sq p.1 / (norm5Sq p.1 - p.2))
      {p | 0 < norm5Sq p.1 - p.2} :=
    hr2.contDiffOn.div hw.contDiffOn (fun p hp => ne_of_gt hp)
  have hpow1 : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => (norm5Sq p.1 - p.2) ^ (-gammaR / 2))
      {p | 0 < norm5Sq p.1 - p.2} :=
    hw.contDiffOn.rpow_const_of_ne (fun p hp => ne_of_gt hp)
  have hpow2 : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => (norm5Sq p.1 - p.2) ^ (-(gammaR + 1) / 2))
      {p | 0 < norm5Sq p.1 - p.2} :=
    hw.contDiffOn.rpow_const_of_ne (fun p hp => ne_of_gt hp)
  unfold Uloc packVec
  split_ifs with h
  · dsimp only [q1Hat]
    have hq : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ =>
        Q1vec 0 ⟨a.1 / 5, by omega⟩ +
        (norm5Sq p.1 / (norm5Sq p.1 - p.2)) * Q1vec 1 ⟨a.1 / 5, by omega⟩ +
        (norm5Sq p.1 / (norm5Sq p.1 - p.2)) ^ 2 * Q1vec 2 ⟨a.1 / 5, by omega⟩)
        {p | 0 < norm5Sq p.1 - p.2} :=
      ((contDiffOn_const.add (hu.mul contDiffOn_const)).add ((hu.pow 2).mul contDiffOn_const))
    have hx : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => p.1 ⟨a.1 % 5, by omega⟩)
        {p | 0 < norm5Sq p.1 - p.2} := by
      have : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => p.1 ⟨a.1 % 5, by omega⟩) := by fun_prop
      exact this.contDiffOn
    exact (hpow1.mul hq).mul hx
  · dsimp only [q2Hat]
    have hq : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ =>
        Q2vec 0 ⟨(a.1 - 15) / 14, by omega⟩ +
        (norm5Sq p.1 / (norm5Sq p.1 - p.2)) * Q2vec 1 ⟨(a.1 - 15) / 14, by omega⟩)
        {p | 0 < norm5Sq p.1 - p.2} :=
      contDiffOn_const.add (hu.mul contDiffOn_const)
    have hh : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => H2 p.1 ⟨(a.1 - 15) % 14, by omega⟩)
        {p | 0 < norm5Sq p.1 - p.2} :=
      ((contDiff_pi.mp H2_contDiff _).comp contDiff_fst).contDiffOn
    exact (hpow2.mul hq).mul hh

private lemma Ploc_smooth : ContDiff ℝ ∞ Ploc := by
  rw [contDiff_pi]; intro a; rw [contDiff_pi]; intro j
  unfold Ploc packVec
  split_ifs with h
  · dsimp only [q1Hat, p1Tilde]
    have hu := contDiff_norm5Sq
    fun_prop
  · dsimp only [q2Hat, p2Tilde]
    have hu := contDiff_norm5Sq
    have hH2 := contDiff_pi.mp H2_contDiff ⟨(a.1 - 15) % 14, by omega⟩
    have hDH2 := contDiff_pi.mp (contDiff_pi.mp DH2_contDiff ⟨(a.1 - 15) % 14, by omega⟩) j
    fun_prop

private lemma Gloc_smooth : ContDiff ℝ ∞ Gloc := by
  rw [contDiff_pi]; intro a; rw [contDiff_pi]; intro j
  unfold Gloc packVec
  split_ifs with h
  · dsimp only [d1Hat, g1Tilde]
    have hu := contDiff_norm5Sq
    fun_prop
  · dsimp only [d2Hat, g2Tilde]
    have hu := contDiff_norm5Sq
    have hH2 := contDiff_pi.mp H2_contDiff ⟨(a.1 - 15) % 14, by omega⟩
    have hDH2 := contDiff_pi.mp (contDiff_pi.mp DH2_contDiff ⟨(a.1 - 15) % 14, by omega⟩) j
    fun_prop

private lemma Tloc_smooth :
    ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => Tloc p.1 p.2)
      {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 ∧ 0 < norm5Sq p.1 - p.2} := by
  rw [contDiffOn_pi]; intro a; rw [contDiffOn_pi]; intro j
  let S : Set ((Fin 5 → ℝ) × ℝ) := {p | 0 < norm5Sq p.1 ∧ 0 < norm5Sq p.1 - p.2}
  have hr2 : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => norm5Sq p.1) S :=
    (contDiff_norm5Sq.comp contDiff_fst).contDiffOn
  have hw : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => norm5Sq p.1 - p.2) S :=
    ((contDiff_norm5Sq.comp contDiff_fst).sub contDiff_snd).contDiffOn
  have hr : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => Real.sqrt (norm5Sq p.1)) S :=
    contDiffOn_sqrt_of_pos hr2 (fun p hp => hp.1)
  have hu : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => norm5Sq p.1 / (norm5Sq p.1 - p.2)) S :=
    hr2.div hw (fun p hp => ne_of_gt hp.2)
  have hpow1 : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => (norm5Sq p.1 - p.2) ^ (-gammaR / 2)) S :=
    hw.rpow_const_of_ne (fun p hp => ne_of_gt hp.2)
  have hpow2 : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => (norm5Sq p.1 - p.2) ^ (-(gammaR + 1) / 2)) S :=
    hw.rpow_const_of_ne (fun p hp => ne_of_gt hp.2)
  have hcoord : ∀ k : Fin 5, ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => p.1 k) S := by
    intro k
    have : ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => p.1 k) := by fun_prop
    exact this.contDiffOn
  unfold Tloc packVec
  split_ifs with h
  · dsimp only [a1Hat]
    have ha1 : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ =>
        A1vec 0 ⟨a.1 / 5, by omega⟩ +
        (norm5Sq p.1 / (norm5Sq p.1 - p.2)) * A1vec 1 ⟨a.1 / 5, by omega⟩ +
        (norm5Sq p.1 / (norm5Sq p.1 - p.2)) ^ 2 * A1vec 2 ⟨a.1 / 5, by omega⟩ +
        (norm5Sq p.1 / (norm5Sq p.1 - p.2)) ^ 3 * A1vec 3 ⟨a.1 / 5, by omega⟩) S :=
      (((contDiffOn_const.add (hu.mul contDiffOn_const)).add
        ((hu.pow 2).mul contDiffOn_const)).add ((hu.pow 3).mul contDiffOn_const))
    have hfac := ((hpow1.mul ha1).div_const 8)
    have hmat := (hr.mul (contDiffOn_const (c := if (⟨a.1 % 5, by omega⟩ : Fin 5) = j then (1 : ℝ) else 0))).sub
      (((hcoord ⟨a.1 % 5, by omega⟩).mul (hcoord j)).div hr
        (fun p hp => ne_of_gt (Real.sqrt_pos.mpr hp.1)))
    exact hfac.mul hmat
  · dsimp only [a2Hat]
    have ha2 : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ =>
        A2vec 0 ⟨(a.1 - 15) / 14, by omega⟩ +
        (norm5Sq p.1 / (norm5Sq p.1 - p.2)) * A2vec 1 ⟨(a.1 - 15) / 14, by omega⟩ +
        (norm5Sq p.1 / (norm5Sq p.1 - p.2)) ^ 2 * A2vec 2 ⟨(a.1 - 15) / 14, by omega⟩) S :=
      ((contDiffOn_const.add (hu.mul contDiffOn_const)).add ((hu.pow 2).mul contDiffOn_const))
    have hfac := (((hpow2.mul hr).mul ha2).div_const 20)
    have hH2 : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => H2 p.1 ⟨(a.1 - 15) % 14, by omega⟩) S :=
      ((contDiff_pi.mp H2_contDiff _).comp contDiff_fst).contDiffOn
    have hDH2 : ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => DH2 p.1 ⟨(a.1 - 15) % 14, by omega⟩ j) S :=
      ((contDiff_pi.mp (contDiff_pi.mp DH2_contDiff _) j).comp contDiff_fst).contDiffOn
    have hmat := hDH2.sub
      ((((contDiffOn_const (c := (2 : ℝ))).mul hH2).mul (hcoord j)).div hr2
        (fun p hp => ne_of_gt hp.1))
    exact hfac.mul hmat

private lemma norm5Sq_neg (x : Fin 5 → ℝ) : norm5Sq (-x) = norm5Sq x := by
  unfold norm5Sq; congr 1; funext i; simp

private lemma Uloc_parity (x : Fin 5 → ℝ) (t : ℝ) (a : Fin 43) :
    Uloc (-x) t a = if a.1 < 15 then -(Uloc x t a) else Uloc x t a := by
  unfold Uloc packVec
  split_ifs with h
  · simp [norm5Sq_neg]
  · simp [norm5Sq_neg, H2_neg]

/-! ## 6. PDE flux identities (2): $DU = \rho P(se)$ and $\operatorname{div}(\rho G(se)) = 2 U_t$ -/

private lemma norm5Sq_simVec {x : Fin 5 → ℝ} {t : ℝ} (hw : 0 < norm5Sq x - t) :
    norm5Sq (simVec x t) = norm5Sq x / (norm5Sq x - t) := by
  have hsq : Real.sqrt (norm5Sq x - t) ^ 2 = norm5Sq x - t := Real.sq_sqrt (le_of_lt hw)
  unfold simVec
  change ∑ i : Fin 5, (x i / Real.sqrt (norm5Sq x - t)) ^ 2 = norm5Sq x / (norm5Sq x - t)
  simp only [div_pow, hsq, ← Finset.sum_div]
  rfl

/-- Helper for directional derivative of $w^p \cdot (|x|^2 / w)^k = |x|^{2k} w^{p-k}$ along $x_j$. -/
private lemma hasDerivAt_radial_monomial {x : Fin 5 → ℝ} {t : ℝ} (hw : 0 < norm5Sq x - t)
    (j : Fin 5) (p : ℝ) (k : ℕ) :
    HasDerivAt
      (fun s : ℝ =>
        let y := x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)
        (norm5Sq y - t) ^ p * (norm5Sq y / (norm5Sq y - t)) ^ k)
      ((norm5Sq x - t) ^ (p - 1) *
        (2 * (k : ℝ) * (norm5Sq x / (norm5Sq x - t)) ^ (k - 1) +
         2 * (p - (k : ℝ)) * (norm5Sq x / (norm5Sq x - t)) ^ k) * x j) 0 := by
  have hlin := hasDerivAt_norm5Sq_line x j
  have hw' : HasDerivAt
      (fun s : ℝ => norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) - t) (2 * x j) 0 :=
    hlin.sub_const t
  have hw_at0 : 0 < norm5Sq (x + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) - t := by
    simpa using hw
  have hrew : ∀ᶠ s in nhds (0 : ℝ),
      (norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) - t) ^ p *
        (norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) /
          (norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) - t)) ^ k =
      (norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) - t) ^ (p - (k : ℝ)) *
        (norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ))) ^ k := by
    filter_upwards [hw'.continuousAt.eventually (Ioi_mem_nhds hw_at0)] with s hs
    have hpos : 0 < norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) - t := hs
    rw [div_pow, ← Real.rpow_natCast (norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) - t) k,
      mul_div_assoc', mul_comm ((norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) - t) ^ p),
      mul_div_assoc, ← Real.rpow_sub hpos, mul_comm]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hrew)
  have h1 := hw'.rpow_const (Or.inl (ne_of_gt hw_at0)) (p := p - (k : ℝ))
  have h2 := hlin.pow k
  have hmul := h1.mul h2
  convert hmul using 1
  simp only [Pi.pow_apply, zero_smul, add_zero]
  have hw0 : norm5Sq x - t ≠ 0 := ne_of_gt hw
  have hpow_sub : (norm5Sq x - t) ^ (p - (k : ℝ) - 1) =
      (norm5Sq x - t) ^ (p - 1) / (norm5Sq x - t) ^ k := by
    rw [← Real.rpow_natCast (norm5Sq x - t) k, ← Real.rpow_sub hw]; congr 1; ring
  have hpow_sub0 : (norm5Sq x - t) ^ (p - (k : ℝ)) =
      (norm5Sq x - t) ^ (p - 1) * (norm5Sq x - t) / (norm5Sq x - t) ^ k := by
    rw [← Real.rpow_natCast (norm5Sq x - t) k, ← Real.rpow_add_one (ne_of_gt hw),
      ← Real.rpow_sub hw]; congr 1; ring
  cases k with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, mul_one, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    ring
  | succ k' =>
    simp only [Nat.add_sub_cancel]
    rw [hpow_sub, hpow_sub0, div_pow, div_pow]
    have hpow_succ : (norm5Sq x - t) ^ (k' + 1) = (norm5Sq x - t) ^ k' * (norm5Sq x - t) := by
      rw [pow_succ]
    rw [hpow_succ]
    field_simp [hw0]
    ring

private lemma Uloc_spatialGrad {x : Fin 5 → ℝ} {t : ℝ} (hw : 0 < norm5Sq x - t) :
    spatialGradAt (fun y => Uloc y t) x = rhoVal x t • Ploc (simVec x t) := by
  have hsq : Real.sqrt (norm5Sq x - t) ^ 2 = norm5Sq x - t := Real.sq_sqrt (le_of_lt hw)
  have hsqrt_pos : 0 < Real.sqrt (norm5Sq x - t) := Real.sqrt_pos.mpr hw
  have hsqrt_ne : Real.sqrt (norm5Sq x - t) ≠ 0 := ne_of_gt hsqrt_pos
  have hw_ne : norm5Sq x - t ≠ 0 := ne_of_gt hw
  have hsim := norm5Sq_simVec hw
  have hU_diff : ∀ a : Fin 43, DifferentiableAt ℝ (fun y => Uloc y t a) x := by
    intro a
    have hopen : IsOpen {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 - p.2} :=
      isOpen_lt continuous_const ((contDiff_norm5Sq.continuous.comp continuous_fst).sub continuous_snd)
    have hcd := (contDiffOn_pi.mp Uloc_smooth a).contDiffAt
      (hopen.mem_nhds (show (x, t) ∈ {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 - p.2} from hw))
    have hcomp := hcd.comp x (contDiffAt_id.prodMk contDiffAt_const)
    exact hcomp.differentiableAt (by simp)
  funext a j
  simp only [spatialGradAt, Pi.smul_apply, smul_eq_mul, rhoVal]
  apply partialX_eq_deriv_line (hU_diff a)
  unfold Uloc Ploc packVec
  by_cases ha : a.1 < 15 <;> simp only [ha, ↓reduceDIte]
  · -- Mode 1: w^(-γ/2) * (Q0 + u*Q2 + u^2*Q4) * x_k
    set α : Fin 3 := ⟨a.1 / 5, by omega⟩
    set k : Fin 5 := ⟨a.1 % 5, by omega⟩
    have hm0 := hasDerivAt_radial_monomial hw j (-gammaR / 2) 0
    have hm1 := hasDerivAt_radial_monomial hw j (-gammaR / 2) 1
    have hm2 := hasDerivAt_radial_monomial hw j (-gammaR / 2) 2
    have hq : HasDerivAt
        (fun s : ℝ =>
          let y := x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)
          (norm5Sq y - t) ^ (-gammaR / 2) * q1Hat (norm5Sq y / (norm5Sq y - t)) α)
        ((norm5Sq x - t) ^ (-gammaR / 2 - 1) *
          p1Tilde (norm5Sq x / (norm5Sq x - t)) α * x j) 0 := by
      have hrew : (fun s : ℝ =>
          let y := x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)
          (norm5Sq y - t) ^ (-gammaR / 2) * q1Hat (norm5Sq y / (norm5Sq y - t)) α) =
        fun s : ℝ =>
          let y := x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)
          ((norm5Sq y - t) ^ (-gammaR / 2) * (norm5Sq y / (norm5Sq y - t)) ^ 0) * Q1vec 0 α +
          ((norm5Sq y - t) ^ (-gammaR / 2) * (norm5Sq y / (norm5Sq y - t)) ^ 1) * Q1vec 1 α +
          ((norm5Sq y - t) ^ (-gammaR / 2) * (norm5Sq y / (norm5Sq y - t)) ^ 2) * Q1vec 2 α := by
        funext s; unfold q1Hat; ring
      rw [hrew]
      convert ((hm0.mul_const (Q1vec 0 α)).add (hm1.mul_const (Q1vec 1 α))).add
        (hm2.mul_const (Q1vec 2 α)) using 1
      unfold p1Tilde; norm_num; ring
    have hmul := hq.mul (hasDerivAt_coord x k j)
    convert hmul using 1
    simp only [zero_smul, add_zero, hsim, simVec]
    have hpow : (norm5Sq x - t) ^ (-gammaR / 2 - 1) =
        (norm5Sq x - t) ^ (-gammaR / 2) / (norm5Sq x - t) := by
      rw [Real.rpow_sub hw, Real.rpow_one]
    have hsq' : Real.sqrt (norm5Sq x - t) * Real.sqrt (norm5Sq x - t) = norm5Sq x - t := by
      simpa [sq] using hsq
    rw [hpow, ← mul_div_mul_comm, hsq']
    ring
  · -- Mode 2: w^(-(γ+1)/2) * (Q1 + u*Q3) * H2_m(x)
    set β : Fin 2 := ⟨(a.1 - 15) / 14, by omega⟩
    set m : Fin 14 := ⟨(a.1 - 15) % 14, by omega⟩
    have hm0 := hasDerivAt_radial_monomial hw j (-(gammaR + 1) / 2) 0
    have hm1 := hasDerivAt_radial_monomial hw j (-(gammaR + 1) / 2) 1
    have hq : HasDerivAt
        (fun s : ℝ =>
          let y := x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)
          (norm5Sq y - t) ^ (-(gammaR + 1) / 2) * q2Hat (norm5Sq y / (norm5Sq y - t)) β)
        ((norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
          p2Tilde (norm5Sq x / (norm5Sq x - t)) β * x j) 0 := by
      have hrew : (fun s : ℝ =>
          let y := x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)
          (norm5Sq y - t) ^ (-(gammaR + 1) / 2) * q2Hat (norm5Sq y / (norm5Sq y - t)) β) =
        fun s : ℝ =>
          let y := x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)
          ((norm5Sq y - t) ^ (-(gammaR + 1) / 2) * (norm5Sq y / (norm5Sq y - t)) ^ 0) * Q2vec 0 β +
          ((norm5Sq y - t) ^ (-(gammaR + 1) / 2) * (norm5Sq y / (norm5Sq y - t)) ^ 1) * Q2vec 1 β := by
        funext s; unfold q2Hat; ring
      rw [hrew]
      convert (hm0.mul_const (Q2vec 0 β)).add (hm1.mul_const (Q2vec 1 β)) using 1
      unfold p2Tilde; norm_num; ring
    have hH2d : HasDerivAt (fun s : ℝ => H2 (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) m)
        (DH2 x m j) 0 := by
      have hf : DifferentiableAt ℝ (fun y => H2 y m) x :=
        ((contDiff_pi.mp H2_contDiff m).differentiable (by simp)).differentiableAt
      simpa [partialX_H2] using hasDerivAt_along_line hf j
    have hmul := hq.mul hH2d
    convert hmul using 1
    simp only [zero_smul, add_zero, hsim]
    have hsim_smul : simVec x t = (Real.sqrt (norm5Sq x - t))⁻¹ • x := by
      funext i; simp [simVec, div_eq_inv_mul]
    rw [hsim_smul, DH2_smul, H2_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpow1 : (norm5Sq x - t) ^ (-(gammaR + 1) / 2) =
        (norm5Sq x - t) ^ (-gammaR / 2) * (Real.sqrt (norm5Sq x - t))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hw), ← Real.rpow_add hw]
      congr 1; ring
    have hpow2 : (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) =
        (norm5Sq x - t) ^ (-gammaR / 2) * (Real.sqrt (norm5Sq x - t))⁻¹ ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hw), ← Real.rpow_natCast _ 3,
        ← Real.rpow_mul (le_of_lt hw), ← Real.rpow_add hw]
      congr 1; push_cast; ring
    rw [hpow1, hpow2]
    ring

/-- Time derivative of $U_{\text{loc}}(x, t)$ for $|x|^2 - t > 0$. -/
private lemma hasDerivAt_Uloc_t {x : Fin 5 → ℝ} {t : ℝ} (hw : 0 < norm5Sq x - t) :
    HasDerivAt (fun τ => Uloc x τ)
      (packVec
        (fun α k =>
          (norm5Sq x - t) ^ (-gammaR / 2 - 1) *
            ((gammaR / 2) * Q1vec 0 α +
             ((gammaR + 2) / 2) * (norm5Sq x / (norm5Sq x - t)) * Q1vec 1 α +
             ((gammaR + 4) / 2) * (norm5Sq x / (norm5Sq x - t)) ^ 2 * Q1vec 2 α) * x k)
        (fun β m =>
          (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
            (((gammaR + 1) / 2) * Q2vec 0 β +
             ((gammaR + 3) / 2) * (norm5Sq x / (norm5Sq x - t)) * Q2vec 1 β) * H2 x m))
      t := by
  apply hasDerivAt_pi_fin
  intro a
  have hwt : HasDerivAt (fun τ : ℝ => norm5Sq x - τ) (-1) t :=
    (hasDerivAt_id t).const_sub (norm5Sq x)
  have hmon (p : ℝ) (k : ℕ) :
      HasDerivAt (fun τ : ℝ => (norm5Sq x - τ) ^ p * (norm5Sq x / (norm5Sq x - τ)) ^ k)
        ((-(p - (k : ℝ))) * (norm5Sq x - t) ^ (p - 1) * (norm5Sq x / (norm5Sq x - t)) ^ k) t := by
    have hrew : ∀ᶠ τ in nhds t,
        (norm5Sq x - τ) ^ p * (norm5Sq x / (norm5Sq x - τ)) ^ k =
        (norm5Sq x - τ) ^ (p - (k : ℝ)) * (norm5Sq x) ^ k := by
      filter_upwards [hwt.continuousAt.eventually (Ioi_mem_nhds hw)] with τ hτ
      rw [div_pow, ← Real.rpow_natCast (norm5Sq x - τ) k, mul_div_assoc',
        mul_comm ((norm5Sq x - τ) ^ p), mul_div_assoc, ← Real.rpow_sub hτ, mul_comm]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
    have hd := (hwt.rpow_const (Or.inl (ne_of_gt hw)) (p := p - (k : ℝ))).mul_const ((norm5Sq x) ^ k)
    convert hd using 1
    have hpow : (norm5Sq x - t) ^ (p - (k : ℝ) - 1) =
        (norm5Sq x - t) ^ (p - 1) / (norm5Sq x - t) ^ k := by
      rw [← Real.rpow_natCast (norm5Sq x - t) k, ← Real.rpow_sub hw]; congr 1; ring
    rw [hpow, div_pow]; field_simp [ne_of_gt hw]
  unfold Uloc packVec
  by_cases ha : a.1 < 15 <;> simp only [ha, ↓reduceDIte]
  · set α : Fin 3 := ⟨a.1 / 5, by omega⟩
    set k : Fin 5 := ⟨a.1 % 5, by omega⟩
    have hrew : (fun τ : ℝ => (norm5Sq x - τ) ^ (-gammaR / 2) *
        q1Hat (norm5Sq x / (norm5Sq x - τ)) α * x k) =
      fun τ : ℝ =>
        ((norm5Sq x - τ) ^ (-gammaR / 2) * (norm5Sq x / (norm5Sq x - τ)) ^ 0) * (Q1vec 0 α * x k) +
        ((norm5Sq x - τ) ^ (-gammaR / 2) * (norm5Sq x / (norm5Sq x - τ)) ^ 1) * (Q1vec 1 α * x k) +
        ((norm5Sq x - τ) ^ (-gammaR / 2) * (norm5Sq x / (norm5Sq x - τ)) ^ 2) * (Q1vec 2 α * x k) := by
      funext τ; unfold q1Hat; ring
    rw [hrew]
    convert (((hmon (-gammaR / 2) 0).mul_const _).add ((hmon (-gammaR / 2) 1).mul_const _)).add
      ((hmon (-gammaR / 2) 2).mul_const _) using 1
    norm_num; ring
  · set β : Fin 2 := ⟨(a.1 - 15) / 14, by omega⟩
    set m : Fin 14 := ⟨(a.1 - 15) % 14, by omega⟩
    have hrew : (fun τ : ℝ => (norm5Sq x - τ) ^ (-(gammaR + 1) / 2) *
        q2Hat (norm5Sq x / (norm5Sq x - τ)) β * H2 x m) =
      fun τ : ℝ =>
        ((norm5Sq x - τ) ^ (-(gammaR + 1) / 2) * (norm5Sq x / (norm5Sq x - τ)) ^ 0) * (Q2vec 0 β * H2 x m) +
        ((norm5Sq x - τ) ^ (-(gammaR + 1) / 2) * (norm5Sq x / (norm5Sq x - τ)) ^ 1) * (Q2vec 1 β * H2 x m) := by
      funext τ; unfold q2Hat; ring
    rw [hrew]
    convert ((hmon (-(gammaR + 1) / 2) 0).mul_const _).add
      ((hmon (-(gammaR + 1) / 2) 1).mul_const _) using 1
    norm_num; ring

private lemma rho_Gloc_div {x : Fin 5 → ℝ} {t : ℝ} (hw : 0 < norm5Sq x - t) :
    spatialDivAt (fun y => rhoVal y t • Gloc (simVec y t)) x =
      (2 : ℝ) • deriv (fun τ => Uloc x τ) t := by
  rw [(hasDerivAt_Uloc_t hw).deriv]
  have hw_ne : norm5Sq x - t ≠ 0 := ne_of_gt hw
  have hsqrt_ne : Real.sqrt (norm5Sq x - t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hw)
  have hsq : Real.sqrt (norm5Sq x - t) ^ 2 = norm5Sq x - t := Real.sq_sqrt (le_of_lt hw)
  have hopen : IsOpen {y : Fin 5 → ℝ | 0 < norm5Sq y - t} :=
    isOpen_lt continuous_const (contDiff_norm5Sq.continuous.sub continuous_const)
  funext a
  simp only [spatialDivAt, Pi.smul_apply, smul_eq_mul]
  -- Rewrite rhoVal y t • Gloc (simVec y t) near x
  have hrew_near : ∀ (a : Fin 43) (j : Fin 5),
      ∀ᶠ y in nhds x,
        (rhoVal y t • Gloc (simVec y t)) a j =
        if ha : a.1 < 15 then
          let α : Fin 3 := ⟨a.1 / 5, by omega⟩
          let k : Fin 5 := ⟨a.1 % 5, by omega⟩
          let u := norm5Sq y / (norm5Sq y - t)
          (norm5Sq y - t) ^ (-gammaR / 2) * (d1Hat u α / 4) * (if k = j then 1 else 0) +
          (norm5Sq y - t) ^ (-gammaR / 2 - 1) * g1Tilde u α * (y k * y j)
        else
          let β : Fin 2 := ⟨(a.1 - 15) / 14, by omega⟩
          let m : Fin 14 := ⟨(a.1 - 15) % 14, by omega⟩
          let u := norm5Sq y / (norm5Sq y - t)
          (norm5Sq y - t) ^ (-(gammaR + 1) / 2) * (d2Hat u β / 10) * DH2 y m j +
          (norm5Sq y - t) ^ (-(gammaR + 1) / 2 - 1) * g2Tilde u β * (H2 y m * y j) := by
    intro a j
    filter_upwards [hopen.mem_nhds hw] with y hy
    have hysq : Real.sqrt (norm5Sq y - t) ^ 2 = norm5Sq y - t := Real.sq_sqrt (le_of_lt hy)
    have hysim : norm5Sq (simVec y t) = norm5Sq y / (norm5Sq y - t) := norm5Sq_simVec hy
    have hysmul : simVec y t = (Real.sqrt (norm5Sq y - t))⁻¹ • y := by
      funext i; simp [simVec, div_eq_inv_mul]
    simp only [Pi.smul_apply, smul_eq_mul, rhoVal, Gloc, packVec]
    by_cases ha : a.1 < 15 <;> simp only [ha, ↓reduceDIte]
    · simp only [hysim, simVec]
      have hp1 : (norm5Sq y - t) ^ (-gammaR / 2 - 1) =
          (norm5Sq y - t) ^ (-gammaR / 2) / (norm5Sq y - t) := by
        rw [Real.rpow_sub hy, Real.rpow_one]
      have hsq' : Real.sqrt (norm5Sq y - t) * Real.sqrt (norm5Sq y - t) = norm5Sq y - t := by
        simpa [sq] using hysq
      rw [hp1, ← mul_div_mul_comm, hsq']
      ring
    · simp only [hysim]
      rw [hysmul, DH2_smul, H2_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hp1 : (norm5Sq y - t) ^ (-(gammaR + 1) / 2) =
          (norm5Sq y - t) ^ (-gammaR / 2) * (Real.sqrt (norm5Sq y - t))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hy), ← Real.rpow_add hy]; congr 1; ring
      have hp2 : (norm5Sq y - t) ^ (-(gammaR + 1) / 2 - 1) =
          (norm5Sq y - t) ^ (-gammaR / 2) * (Real.sqrt (norm5Sq y - t))⁻¹ ^ 3 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hy), ← Real.rpow_natCast _ 3,
          ← Real.rpow_mul (le_of_lt hy), ← Real.rpow_add hy]; congr 1; push_cast; ring
      rw [hp1, hp2]; ring
  have hcongr : ∀ j : Fin 5,
      partialX (fun y => (rhoVal y t • Gloc (simVec y t)) a j) j x =
      partialX (fun y =>
        if ha : a.1 < 15 then
          let α : Fin 3 := ⟨a.1 / 5, by omega⟩
          let k : Fin 5 := ⟨a.1 % 5, by omega⟩
          let u := norm5Sq y / (norm5Sq y - t)
          (norm5Sq y - t) ^ (-gammaR / 2) * (d1Hat u α / 4) * (if k = j then 1 else 0) +
          (norm5Sq y - t) ^ (-gammaR / 2 - 1) * g1Tilde u α * (y k * y j)
        else
          let β : Fin 2 := ⟨(a.1 - 15) / 14, by omega⟩
          let m : Fin 14 := ⟨(a.1 - 15) % 14, by omega⟩
          let u := norm5Sq y / (norm5Sq y - t)
          (norm5Sq y - t) ^ (-(gammaR + 1) / 2) * (d2Hat u β / 10) * DH2 y m j +
          (norm5Sq y - t) ^ (-(gammaR + 1) / 2 - 1) * g2Tilde u β * (H2 y m * y j)) j x := by
    intro j
    unfold partialX
    exact congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ => L (Pi.single j (1 : ℝ)))
      (Filter.EventuallyEq.fderiv_eq (hrew_near a j))
  change (∑ j : Fin 5, partialX (fun y => (rhoVal y t • Gloc (simVec y t)) a j) j x) = _
  simp_rw [hcongr]
  -- Helper for derivative of a polynomial ∑ c_k * w^p * u^k along x_j
  have hpoly4 : ∀ (p c0 c1 c2 c3 c4 : ℝ) (j : Fin 5),
      HasDerivAt
        (fun s : ℝ =>
          let y := x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)
          let w := norm5Sq y - t
          let u := norm5Sq y / w
          w ^ p * (c0 + u * c1 + u ^ 2 * c2 + u ^ 3 * c3 + u ^ 4 * c4))
        ((norm5Sq x - t) ^ (p - 1) *
          (2 * (p * c0 + c1) +
           2 * ((p - 1) * c1 + 2 * c2) * (norm5Sq x / (norm5Sq x - t)) +
           2 * ((p - 2) * c2 + 3 * c3) * (norm5Sq x / (norm5Sq x - t)) ^ 2 +
           2 * ((p - 3) * c3 + 4 * c4) * (norm5Sq x / (norm5Sq x - t)) ^ 3 +
           2 * ((p - 4) * c4) * (norm5Sq x / (norm5Sq x - t)) ^ 4) * x j) 0 := by
    intro p c0 c1 c2 c3 c4 j
    have h0 := (hasDerivAt_radial_monomial hw j p 0).mul_const c0
    have h1 := (hasDerivAt_radial_monomial hw j p 1).mul_const c1
    have h2 := (hasDerivAt_radial_monomial hw j p 2).mul_const c2
    have h3 := (hasDerivAt_radial_monomial hw j p 3).mul_const c3
    have h4 := (hasDerivAt_radial_monomial hw j p 4).mul_const c4
    have hrew : (fun s : ℝ =>
        let y := x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)
        let w := norm5Sq y - t
        let u := norm5Sq y / w
        w ^ p * (c0 + u * c1 + u ^ 2 * c2 + u ^ 3 * c3 + u ^ 4 * c4)) =
      fun s : ℝ =>
        let y := x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)
        let w := norm5Sq y - t
        let u := norm5Sq y / w
        (w ^ p * u ^ 0) * c0 + (w ^ p * u ^ 1) * c1 + (w ^ p * u ^ 2) * c2 +
        (w ^ p * u ^ 3) * c3 + (w ^ p * u ^ 4) * c4 := by
      funext s; ring
    rw [hrew]
    convert (((h0.add h1).add h2).add h3).add h4 using 1
    norm_num; ring
  have hrad_diff : ∀ (p c0 c1 c2 c3 c4 : ℝ),
      DifferentiableAt ℝ
        (fun y : Fin 5 → ℝ =>
          let w := norm5Sq y - t
          let u := norm5Sq y / w
          w ^ p * (c0 + u * c1 + u ^ 2 * c2 + u ^ 3 * c3 + u ^ 4 * c4)) x := by
    intro p c0 c1 c2 c3 c4
    have hw_d : DifferentiableAt ℝ (fun y => norm5Sq y - t) x :=
      (contDiff_norm5Sq.differentiable (by simp) x).sub (differentiableAt_const t)
    have hr2_d : DifferentiableAt ℝ norm5Sq x := contDiff_norm5Sq.differentiable (by simp) x
    have hu_d : DifferentiableAt ℝ (fun y => norm5Sq y / (norm5Sq y - t)) x :=
      diffAt_div hr2_d hw_d hw_ne
    have hp_d : DifferentiableAt ℝ (fun y => (norm5Sq y - t) ^ p) x :=
      hw_d.rpow_const (Or.inl hw_ne)
    exact hp_d.mul (((((differentiableAt_const c0).add (hu_d.mul_const c1)).add
      ((hu_d.pow 2).mul_const c2)).add ((hu_d.pow 3).mul_const c3)).add
      ((hu_d.pow 4).mul_const c4))
  unfold packVec
  split_ifs with ha
  · -- Mode 1 divergence
    set α : Fin 3 := ⟨a.1 / 5, by omega⟩
    set k : Fin 5 := ⟨a.1 % 5, by omega⟩
    set u0 := norm5Sq x / (norm5Sq x - t)
    set c0 := A1vec 0 α
    set c1 := (6 * A1vec 1 α - gammaR * (A1vec 0 α + Q1vec 0 α)) / 4
    set c2 := (8 * A1vec 2 α - (gammaR + 2) * (A1vec 1 α + Q1vec 1 α)) / 4
    set c3 := (10 * A1vec 3 α - (gammaR + 4) * (A1vec 2 α + Q1vec 2 α)) / 4
    set c4 := (-(gammaR + 6) * A1vec 3 α) / 4
    set e0 := (gammaR * (A1vec 0 α + Q1vec 0 α) - 2 * A1vec 1 α) / 4
    set e1 := ((gammaR + 2) * (A1vec 1 α + Q1vec 1 α) - 4 * A1vec 2 α) / 4
    set e2 := ((gammaR + 4) * (A1vec 2 α + Q1vec 2 α) - 6 * A1vec 3 α) / 4
    set e3 := ((gammaR + 6) * A1vec 3 α) / 4
    have hd_eq : ∀ u : ℝ, d1Hat u α / 4 = c0 + u * c1 + u ^ 2 * c2 + u ^ 3 * c3 + u ^ 4 * c4 := by
      intro u; unfold d1Hat; dsimp only [c0, c1, c2, c3, c4]; ring
    have hg_eq : ∀ u : ℝ, g1Tilde u α = e0 + u * e1 + u ^ 2 * e2 + u ^ 3 * e3 + u ^ 4 * 0 := by
      intro u; unfold g1Tilde; dsimp only [e0, e1, e2, e3]; ring
    have hterm : ∀ j : Fin 5,
        partialX (fun y =>
          (norm5Sq y - t) ^ (-gammaR / 2) * (d1Hat (norm5Sq y / (norm5Sq y - t)) α / 4) *
            (if k = j then 1 else 0) +
          (norm5Sq y - t) ^ (-gammaR / 2 - 1) * g1Tilde (norm5Sq y / (norm5Sq y - t)) α *
            (y k * y j)) j x =
        ((norm5Sq x - t) ^ (-gammaR / 2 - 1) *
          (2 * ((-gammaR / 2) * c0 + c1) +
           2 * ((-gammaR / 2 - 1) * c1 + 2 * c2) * u0 +
           2 * ((-gammaR / 2 - 2) * c2 + 3 * c3) * u0 ^ 2 +
           2 * ((-gammaR / 2 - 3) * c3 + 4 * c4) * u0 ^ 3 +
           2 * ((-gammaR / 2 - 4) * c4) * u0 ^ 4) * x j) * (if k = j then 1 else 0) +
        (((norm5Sq x - t) ^ (-gammaR / 2 - 1 - 1) *
          (2 * ((-gammaR / 2 - 1) * e0 + e1) +
           2 * ((-gammaR / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
           2 * ((-gammaR / 2 - 1 - 2) * e2 + 3 * e3) * u0 ^ 2 +
           2 * ((-gammaR / 2 - 1 - 3) * e3 + 4 * 0) * u0 ^ 3 +
           2 * ((-gammaR / 2 - 1 - 4) * 0) * u0 ^ 4) * x j) * (x k * x j) +
         (norm5Sq x - t) ^ (-gammaR / 2 - 1) * (e0 + u0 * e1 + u0 ^ 2 * e2 + u0 ^ 3 * e3 + u0 ^ 4 * 0) *
           ((if k = j then 1 else 0) * x j + x k * 1)) := by
      intro j
      simp_rw [hd_eq, hg_eq]
      have hdiff : DifferentiableAt ℝ (fun y : Fin 5 → ℝ =>
          (norm5Sq y - t) ^ (-gammaR / 2) *
            (c0 + (norm5Sq y / (norm5Sq y - t)) * c1 + (norm5Sq y / (norm5Sq y - t)) ^ 2 * c2 +
             (norm5Sq y / (norm5Sq y - t)) ^ 3 * c3 + (norm5Sq y / (norm5Sq y - t)) ^ 4 * c4) *
            (if k = j then 1 else 0) +
          (norm5Sq y - t) ^ (-gammaR / 2 - 1) *
            (e0 + (norm5Sq y / (norm5Sq y - t)) * e1 + (norm5Sq y / (norm5Sq y - t)) ^ 2 * e2 +
             (norm5Sq y / (norm5Sq y - t)) ^ 3 * e3 + (norm5Sq y / (norm5Sq y - t)) ^ 4 * 0) *
            (y k * y j)) x :=
        ((hrad_diff (-gammaR / 2) c0 c1 c2 c3 c4).mul_const _).add
          ((hrad_diff (-gammaR / 2 - 1) e0 e1 e2 e3 0).mul
            ((differentiableAt_pi.mp differentiableAt_id k).mul
              (differentiableAt_pi.mp differentiableAt_id j)))
      apply partialX_eq_deriv_line hdiff
      have hA := (hpoly4 (-gammaR / 2) c0 c1 c2 c3 c4 j).mul_const (if k = j then 1 else 0)
      have hB1 := hpoly4 (-gammaR / 2 - 1) e0 e1 e2 e3 0 j
      have hB2 := (hasDerivAt_coord x k j).mul (hasDerivAt_coord x j j)
      have hB := hB1.mul hB2
      convert hA.add hB using 1
      simp [u0]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum1 :
        ∑ j : Fin 5, ((norm5Sq x - t) ^ (-gammaR / 2 - 1) *
          (2 * ((-gammaR / 2) * c0 + c1) +
           2 * ((-gammaR / 2 - 1) * c1 + 2 * c2) * u0 +
           2 * ((-gammaR / 2 - 2) * c2 + 3 * c3) * u0 ^ 2 +
           2 * ((-gammaR / 2 - 3) * c3 + 4 * c4) * u0 ^ 3 +
           2 * ((-gammaR / 2 - 4) * c4) * u0 ^ 4) * x j) * (if k = j then 1 else 0) =
        (norm5Sq x - t) ^ (-gammaR / 2 - 1) *
          (2 * ((-gammaR / 2) * c0 + c1) +
           2 * ((-gammaR / 2 - 1) * c1 + 2 * c2) * u0 +
           2 * ((-gammaR / 2 - 2) * c2 + 3 * c3) * u0 ^ 2 +
           2 * ((-gammaR / 2 - 3) * c3 + 4 * c4) * u0 ^ 3 +
           2 * ((-gammaR / 2 - 4) * c4) * u0 ^ 4) * x k := by
      simp [eq_comm]
    have hsum2 :
        ∑ j : Fin 5, ((norm5Sq x - t) ^ (-gammaR / 2 - 1 - 1) *
          (2 * ((-gammaR / 2 - 1) * e0 + e1) +
           2 * ((-gammaR / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
           2 * ((-gammaR / 2 - 1 - 2) * e2 + 3 * e3) * u0 ^ 2 +
           2 * ((-gammaR / 2 - 1 - 3) * e3 + 4 * 0) * u0 ^ 3 +
           2 * ((-gammaR / 2 - 1 - 4) * 0) * u0 ^ 4) * x j) * (x k * x j) =
        (norm5Sq x - t) ^ (-gammaR / 2 - 1) * u0 *
          (2 * ((-gammaR / 2 - 1) * e0 + e1) +
           2 * ((-gammaR / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
           2 * ((-gammaR / 2 - 1 - 2) * e2 + 3 * e3) * u0 ^ 2 +
           2 * ((-gammaR / 2 - 1 - 3) * e3) * u0 ^ 3) * x k := by
      have hp : (norm5Sq x - t) ^ (-gammaR / 2 - 1 - 1) * norm5Sq x =
          (norm5Sq x - t) ^ (-gammaR / 2 - 1) * u0 := by
        rw [Real.rpow_sub hw, Real.rpow_one]; dsimp only [u0]; ring
      calc
        ∑ j : Fin 5, ((norm5Sq x - t) ^ (-gammaR / 2 - 1 - 1) *
          (2 * ((-gammaR / 2 - 1) * e0 + e1) +
           2 * ((-gammaR / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
           2 * ((-gammaR / 2 - 1 - 2) * e2 + 3 * e3) * u0 ^ 2 +
           2 * ((-gammaR / 2 - 1 - 3) * e3 + 4 * 0) * u0 ^ 3 +
           2 * ((-gammaR / 2 - 1 - 4) * 0) * u0 ^ 4) * x j) * (x k * x j)
        _ = (norm5Sq x - t) ^ (-gammaR / 2 - 1 - 1) *
              (2 * ((-gammaR / 2 - 1) * e0 + e1) +
               2 * ((-gammaR / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
               2 * ((-gammaR / 2 - 1 - 2) * e2 + 3 * e3) * u0 ^ 2 +
               2 * ((-gammaR / 2 - 1 - 3) * e3) * u0 ^ 3) * x k *
              (∑ j : Fin 5, (x j) ^ 2) := by
          rw [Finset.mul_sum]; congr 1; funext j; ring
        _ = (norm5Sq x - t) ^ (-gammaR / 2 - 1) * u0 *
              (2 * ((-gammaR / 2 - 1) * e0 + e1) +
               2 * ((-gammaR / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
               2 * ((-gammaR / 2 - 1 - 2) * e2 + 3 * e3) * u0 ^ 2 +
               2 * ((-gammaR / 2 - 1 - 3) * e3) * u0 ^ 3) * x k := by
          change _ * norm5Sq x = _
          linear_combination
            (2 * ((-gammaR / 2 - 1) * e0 + e1) +
             2 * ((-gammaR / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
             2 * ((-gammaR / 2 - 1 - 2) * e2 + 3 * e3) * u0 ^ 2 +
             2 * ((-gammaR / 2 - 1 - 3) * e3) * u0 ^ 3) * x k * hp
    have hsum3 :
        ∑ j : Fin 5, (norm5Sq x - t) ^ (-gammaR / 2 - 1) *
          (e0 + u0 * e1 + u0 ^ 2 * e2 + u0 ^ 3 * e3 + u0 ^ 4 * 0) *
          ((if k = j then 1 else 0) * x j + x k * 1) =
        (norm5Sq x - t) ^ (-gammaR / 2 - 1) *
          (e0 + u0 * e1 + u0 ^ 2 * e2 + u0 ^ 3 * e3) * (6 * x k) := by
      have h6 : ∑ j : Fin 5, ((if k = j then (1 : ℝ) else 0) * x j + x k * 1) = 6 * x k := by
        rw [Finset.sum_add_distrib]; simp [eq_comm]; ring
      rw [← Finset.mul_sum, h6]; ring
    rw [hsum1, hsum2, hsum3]
    dsimp only [c0, c1, c2, c3, c4, e0, e1, e2, e3, u0]
    ring
  · -- Mode 2 divergence
    set β : Fin 2 := ⟨(a.1 - 15) / 14, by omega⟩
    set m : Fin 14 := ⟨(a.1 - 15) % 14, by omega⟩
    set u0 := norm5Sq x / (norm5Sq x - t)
    set c0 := A2vec 0 β / 2
    set c1 := (7 * A2vec 1 β - (gammaR + 1) * (A2vec 0 β + Q2vec 0 β)) / 10
    set c2 := (9 * A2vec 2 β - (gammaR + 3) * (A2vec 1 β + Q2vec 1 β)) / 10
    set c3 := (-(gammaR + 5) * A2vec 2 β) / 10
    set e0 := ((gammaR + 1) * (A2vec 0 β + Q2vec 0 β) - 2 * A2vec 1 β) / 5
    set e1 := ((gammaR + 3) * (A2vec 1 β + Q2vec 1 β) - 4 * A2vec 2 β) / 5
    set e2 := ((gammaR + 5) * A2vec 2 β) / 5
    have hd_eq : ∀ u : ℝ, d2Hat u β / 10 = c0 + u * c1 + u ^ 2 * c2 + u ^ 3 * c3 + u ^ 4 * 0 := by
      intro u; unfold d2Hat; dsimp only [c0, c1, c2, c3]; ring
    have hg_eq : ∀ u : ℝ, g2Tilde u β = e0 + u * e1 + u ^ 2 * e2 + u ^ 3 * 0 + u ^ 4 * 0 := by
      intro u; unfold g2Tilde; dsimp only [e0, e1, e2]; ring
    have hterm : ∀ j : Fin 5,
        partialX (fun y =>
          (norm5Sq y - t) ^ (-(gammaR + 1) / 2) * (d2Hat (norm5Sq y / (norm5Sq y - t)) β / 10) *
            DH2 y m j +
          (norm5Sq y - t) ^ (-(gammaR + 1) / 2 - 1) * g2Tilde (norm5Sq y / (norm5Sq y - t)) β *
            (H2 y m * y j)) j x =
        ((norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
          (2 * ((-(gammaR + 1) / 2) * c0 + c1) +
           2 * ((-(gammaR + 1) / 2 - 1) * c1 + 2 * c2) * u0 +
           2 * ((-(gammaR + 1) / 2 - 2) * c2 + 3 * c3) * u0 ^ 2 +
           2 * ((-(gammaR + 1) / 2 - 3) * c3 + 4 * 0) * u0 ^ 3 +
           2 * ((-(gammaR + 1) / 2 - 4) * 0) * u0 ^ 4) * x j) * DH2 x m j +
        (norm5Sq x - t) ^ (-(gammaR + 1) / 2) * (c0 + u0 * c1 + u0 ^ 2 * c2 + u0 ^ 3 * c3 + u0 ^ 4 * 0) *
          partialX (fun y => DH2 y m j) j x +
        (((norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1 - 1) *
          (2 * ((-(gammaR + 1) / 2 - 1) * e0 + e1) +
           2 * ((-(gammaR + 1) / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
           2 * ((-(gammaR + 1) / 2 - 1 - 2) * e2 + 3 * 0) * u0 ^ 2 +
           2 * ((-(gammaR + 1) / 2 - 1 - 3) * 0 + 4 * 0) * u0 ^ 3 +
           2 * ((-(gammaR + 1) / 2 - 1 - 4) * 0) * u0 ^ 4) * x j) * (H2 x m * x j) +
         (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) * (e0 + u0 * e1 + u0 ^ 2 * e2 + u0 ^ 3 * 0 + u0 ^ 4 * 0) *
           (DH2 x m j * x j + H2 x m * 1)) := by
      intro j
      simp_rw [hd_eq, hg_eq]
      have hH2_diff : DifferentiableAt ℝ (fun y => H2 y m) x :=
        ((contDiff_pi.mp H2_contDiff m).differentiable (by simp)).differentiableAt
      have hDH2_diff : DifferentiableAt ℝ (fun y => DH2 y m j) x :=
        ((contDiff_pi.mp (contDiff_pi.mp DH2_contDiff m) j).differentiable (by simp)).differentiableAt
      have hdiff : DifferentiableAt ℝ (fun y : Fin 5 → ℝ =>
          (norm5Sq y - t) ^ (-(gammaR + 1) / 2) *
            (c0 + (norm5Sq y / (norm5Sq y - t)) * c1 + (norm5Sq y / (norm5Sq y - t)) ^ 2 * c2 +
             (norm5Sq y / (norm5Sq y - t)) ^ 3 * c3 + (norm5Sq y / (norm5Sq y - t)) ^ 4 * 0) *
            DH2 y m j +
          (norm5Sq y - t) ^ (-(gammaR + 1) / 2 - 1) *
            (e0 + (norm5Sq y / (norm5Sq y - t)) * e1 + (norm5Sq y / (norm5Sq y - t)) ^ 2 * e2 +
             (norm5Sq y / (norm5Sq y - t)) ^ 3 * 0 + (norm5Sq y / (norm5Sq y - t)) ^ 4 * 0) *
            (H2 y m * y j)) x :=
        ((hrad_diff (-(gammaR + 1) / 2) c0 c1 c2 c3 0).mul hDH2_diff).add
          ((hrad_diff (-(gammaR + 1) / 2 - 1) e0 e1 e2 0 0).mul
            (hH2_diff.mul (differentiableAt_pi.mp differentiableAt_id j)))
      apply partialX_eq_deriv_line hdiff
      have hDH2_line : HasDerivAt (fun s : ℝ => DH2 (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) m j)
          (partialX (fun y => DH2 y m j) j x) 0 :=
        hasDerivAt_along_line hDH2_diff j
      have hH2_line : HasDerivAt (fun s : ℝ => H2 (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) m)
          (DH2 x m j) 0 := by
        simpa [partialX_H2] using hasDerivAt_along_line hH2_diff j
      have hA := (hpoly4 (-(gammaR + 1) / 2) c0 c1 c2 c3 0 j).mul hDH2_line
      have hB := (hpoly4 (-(gammaR + 1) / 2 - 1) e0 e1 e2 0 0 j).mul
        (hH2_line.mul (hasDerivAt_coord x j j))
      convert hA.add hB using 1
      simp [u0]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum1 :
        ∑ j : Fin 5, ((norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
          (2 * ((-(gammaR + 1) / 2) * c0 + c1) +
           2 * ((-(gammaR + 1) / 2 - 1) * c1 + 2 * c2) * u0 +
           2 * ((-(gammaR + 1) / 2 - 2) * c2 + 3 * c3) * u0 ^ 2 +
           2 * ((-(gammaR + 1) / 2 - 3) * c3 + 4 * 0) * u0 ^ 3 +
           2 * ((-(gammaR + 1) / 2 - 4) * 0) * u0 ^ 4) * x j) * DH2 x m j =
        (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
          (2 * ((-(gammaR + 1) / 2) * c0 + c1) +
           2 * ((-(gammaR + 1) / 2 - 1) * c1 + 2 * c2) * u0 +
           2 * ((-(gammaR + 1) / 2 - 2) * c2 + 3 * c3) * u0 ^ 2 +
           2 * ((-(gammaR + 1) / 2 - 3) * c3) * u0 ^ 3) * (2 * H2 x m) := by
      have heul := H2_euler x m
      calc
        _ = (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
            (2 * ((-(gammaR + 1) / 2) * c0 + c1) +
             2 * ((-(gammaR + 1) / 2 - 1) * c1 + 2 * c2) * u0 +
             2 * ((-(gammaR + 1) / 2 - 2) * c2 + 3 * c3) * u0 ^ 2 +
             2 * ((-(gammaR + 1) / 2 - 3) * c3) * u0 ^ 3) *
            (∑ j : Fin 5, DH2 x m j * x j) := by
          rw [Finset.mul_sum]; congr 1; funext j; ring
        _ = _ := by rw [heul]
    have hsum2 :
        ∑ j : Fin 5, (norm5Sq x - t) ^ (-(gammaR + 1) / 2) *
          (c0 + u0 * c1 + u0 ^ 2 * c2 + u0 ^ 3 * c3 + u0 ^ 4 * 0) *
          partialX (fun y => DH2 y m j) j x = 0 := by
      rw [← Finset.mul_sum, H2_harmonic x m, mul_zero]
    have hsum3 :
        ∑ j : Fin 5, ((norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1 - 1) *
          (2 * ((-(gammaR + 1) / 2 - 1) * e0 + e1) +
           2 * ((-(gammaR + 1) / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
           2 * ((-(gammaR + 1) / 2 - 1 - 2) * e2 + 3 * 0) * u0 ^ 2 +
           2 * ((-(gammaR + 1) / 2 - 1 - 3) * 0 + 4 * 0) * u0 ^ 3 +
           2 * ((-(gammaR + 1) / 2 - 1 - 4) * 0) * u0 ^ 4) * x j) * (H2 x m * x j) =
        (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) * u0 *
          (2 * ((-(gammaR + 1) / 2 - 1) * e0 + e1) +
           2 * ((-(gammaR + 1) / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
           2 * ((-(gammaR + 1) / 2 - 1 - 2) * e2) * u0 ^ 2) * H2 x m := by
      have hp : (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1 - 1) * norm5Sq x =
          (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) * u0 := by
        rw [Real.rpow_sub hw, Real.rpow_one]; dsimp only [u0]; ring
      calc
        _ = (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1 - 1) *
            (2 * ((-(gammaR + 1) / 2 - 1) * e0 + e1) +
             2 * ((-(gammaR + 1) / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
             2 * ((-(gammaR + 1) / 2 - 1 - 2) * e2) * u0 ^ 2) * H2 x m *
            (∑ j : Fin 5, (x j) ^ 2) := by
          rw [Finset.mul_sum]; congr 1; funext j; ring
        _ = _ := by
          change _ * norm5Sq x = _
          linear_combination
            (2 * ((-(gammaR + 1) / 2 - 1) * e0 + e1) +
             2 * ((-(gammaR + 1) / 2 - 1 - 1) * e1 + 2 * e2) * u0 +
             2 * ((-(gammaR + 1) / 2 - 1 - 2) * e2) * u0 ^ 2) * H2 x m * hp
    have hsum4 :
        ∑ j : Fin 5, (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
          (e0 + u0 * e1 + u0 ^ 2 * e2 + u0 ^ 3 * 0 + u0 ^ 4 * 0) *
          (DH2 x m j * x j + H2 x m * 1) =
        (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
          (e0 + u0 * e1 + u0 ^ 2 * e2) * (7 * H2 x m) := by
      have h7 : ∑ j : Fin 5, (DH2 x m j * x j + H2 x m * 1) = 7 * H2 x m := by
        rw [Finset.sum_add_distrib, H2_euler x m]; simp; ring
      rw [← Finset.mul_sum, h7]; ring
    rw [hsum1, hsum2, hsum3, hsum4, add_zero]
    dsimp only [c0, c1, c2, c3, e0, e1, e2, u0]
    ring

/-! ## 7. Tangential cutoff correction identity (Section 2) -/

private lemma partialX_norm5 {x : Fin 5 → ℝ} (hr2 : 0 < norm5Sq x) (j : Fin 5) :
    partialX norm5 j x = x j / norm5 x := by
  have hd : DifferentiableAt ℝ norm5 x :=
    differentiableAt_sqrt_of_pos (contDiff_norm5Sq.differentiable (by simp) x) hr2
  apply partialX_eq_deriv_line hd
  have hhd := hasDerivAt_sqrt_of_pos (hasDerivAt_norm5Sq_line x j) (by simpa using hr2)
  have hval : 2 * x j / (2 * Real.sqrt (norm5Sq (x + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)))) =
      x j / norm5 x := by
    have h0 : x + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin 5 → ℝ) = x := by simp
    rw [h0]
    unfold norm5
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hr2)]
  rw [hval] at hhd
  exact hhd

private lemma Tloc_radial_zero {x : Fin 5 → ℝ} {t : ℝ} (hr2 : 0 < norm5Sq x) (a : Fin 43) :
    ∑ j : Fin 5, Tloc x t a j * x j = 0 := by
  have hr_ne : Real.sqrt (norm5Sq x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr2)
  have hsq : Real.sqrt (norm5Sq x) ^ 2 = norm5Sq x := Real.sq_sqrt (le_of_lt hr2)
  have hr2_ne : norm5Sq x ≠ 0 := ne_of_gt hr2
  unfold Tloc packVec
  by_cases ha : a.1 < 15 <;> simp only [ha, ↓reduceDIte]
  · calc
      ∑ j : Fin 5, (norm5Sq x - t) ^ (-gammaR / 2) * a1Hat (norm5Sq x / (norm5Sq x - t)) _ / 8 *
          (Real.sqrt (norm5Sq x) * (if (⟨a.1 % 5, by omega⟩ : Fin 5) = j then 1 else 0) -
           x ⟨a.1 % 5, by omega⟩ * x j / Real.sqrt (norm5Sq x)) * x j
      _ = ((norm5Sq x - t) ^ (-gammaR / 2) * a1Hat (norm5Sq x / (norm5Sq x - t)) _ / 8) *
          (∑ j : Fin 5, (Real.sqrt (norm5Sq x) *
            (if (⟨a.1 % 5, by omega⟩ : Fin 5) = j then 1 else 0) * x j -
            x ⟨a.1 % 5, by omega⟩ / Real.sqrt (norm5Sq x) * (x j) ^ 2)) := by
        rw [Finset.mul_sum]; congr 1; funext j; ring
      _ = _ * (Real.sqrt (norm5Sq x) * x ⟨a.1 % 5, by omega⟩ -
            x ⟨a.1 % 5, by omega⟩ / Real.sqrt (norm5Sq x) * norm5Sq x) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 2
        have h1 : ∑ j : Fin 5, Real.sqrt (norm5Sq x) *
            (if (⟨a.1 % 5, by omega⟩ : Fin 5) = j then (1 : ℝ) else 0) * x j =
            Real.sqrt (norm5Sq x) * x ⟨a.1 % 5, by omega⟩ := by
          simp [eq_comm]
        exact h1
      _ = 0 := by
        have : Real.sqrt (norm5Sq x) * x ⟨a.1 % 5, by omega⟩ -
            x ⟨a.1 % 5, by omega⟩ / Real.sqrt (norm5Sq x) * norm5Sq x = 0 := by
          field_simp [hr_ne]; rw [hsq]; ring
        rw [this, mul_zero]
  · calc
      ∑ j : Fin 5, (norm5Sq x - t) ^ (-(gammaR + 1) / 2) * Real.sqrt (norm5Sq x) *
          a2Hat (norm5Sq x / (norm5Sq x - t)) _ / 20 *
          (DH2 x _ j - 2 * H2 x _ * x j / norm5Sq x) * x j
      _ = ((norm5Sq x - t) ^ (-(gammaR + 1) / 2) * Real.sqrt (norm5Sq x) *
          a2Hat (norm5Sq x / (norm5Sq x - t)) _ / 20) *
          (∑ j : Fin 5, (DH2 x _ j * x j - 2 * H2 x _ / norm5Sq x * (x j) ^ 2)) := by
        rw [Finset.mul_sum]; congr 1; funext j; ring
      _ = _ * (2 * H2 x _ - 2 * H2 x _ / norm5Sq x * norm5Sq x) := by
        rw [Finset.sum_sub_distrib, H2_euler, ← Finset.mul_sum]; rfl
      _ = 0 := by
        have : 2 * H2 x ⟨(a.1 - 15) % 14, by omega⟩ -
            2 * H2 x ⟨(a.1 - 15) % 14, by omega⟩ / norm5Sq x * norm5Sq x = 0 := by
          field_simp [hr2_ne]; ring
        rw [this, mul_zero]

private lemma Tloc_div_plus_radial_G {x : Fin 5 → ℝ} {t : ℝ}
    (hr2 : 0 < norm5Sq x) (hw : 0 < norm5Sq x - t) (a : Fin 43) :
    spatialDivAt (fun y => Tloc y t) x a +
      (1 / (2 * norm5 x)) * ∑ j : Fin 5, (rhoVal x t * Gloc (simVec x t) a j) * x j = 0 := by
  have hr_pos : 0 < Real.sqrt (norm5Sq x) := Real.sqrt_pos.mpr hr2
  have hr_ne : Real.sqrt (norm5Sq x) ≠ 0 := ne_of_gt hr_pos
  have hr2_ne : norm5Sq x ≠ 0 := ne_of_gt hr2
  have hsq : Real.sqrt (norm5Sq x) ^ 2 = norm5Sq x := Real.sq_sqrt (le_of_lt hr2)
  have hw_ne : norm5Sq x - t ≠ 0 := ne_of_gt hw
  have hsim := norm5Sq_simVec hw
  have hsqrtw_ne : Real.sqrt (norm5Sq x - t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hw)
  have hsqw : Real.sqrt (norm5Sq x - t) ^ 2 = norm5Sq x - t := Real.sq_sqrt (le_of_lt hw)
  -- For any radial function f(y) = F(|y|^2) and matrix field M(y) with ∑_j M_j(x) x_j = 0,
  -- div(f M)(x) = f(x) div(M)(x) because ∇f(x) is parallel to x!
  have hrad_div : ∀ (F : ℝ → ℝ) (hF : DifferentiableAt ℝ F (norm5Sq x))
      (M : (Fin 5 → ℝ) → Fin 5 → ℝ) (hM : ∀ j, DifferentiableAt ℝ (fun y => M y j) x)
      (hM0 : ∑ j : Fin 5, M x j * x j = 0),
      ∑ j : Fin 5, partialX (fun y => F (norm5Sq y) * M y j) j x =
        F (norm5Sq x) * ∑ j : Fin 5, partialX (fun y => M y j) j x := by
    intro F hF M hM hM0
    have hFn : DifferentiableAt ℝ (fun y => F (norm5Sq y)) x :=
      hF.comp x (contDiff_norm5Sq.differentiable (by simp) x)
    have hpt : ∀ j : Fin 5,
        partialX (fun y => F (norm5Sq y) * M y j) j x =
          (deriv F (norm5Sq x) * 2) * (M x j * x j) +
          F (norm5Sq x) * partialX (fun y => M y j) j x := by
      intro j
      apply partialX_eq_deriv_line (hFn.mul (hM j))
      have h1 := hasDerivAt_norm5Sq_line x j
      have hF' : HasDerivAt F (deriv F (norm5Sq x))
          ((fun s : ℝ => norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ))) 0) := by
        simpa using hF.hasDerivAt
      have h2 := hF'.comp 0 h1
      have h3 := hasDerivAt_along_line (hM j) j
      have hmul := h2.mul h3
      have hval : deriv F (norm5Sq x) * (2 * x j) *
            M (x + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) j +
          (F ∘ fun s : ℝ => norm5Sq (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ))) 0 *
            partialX (fun y => M y j) j x =
          deriv F (norm5Sq x) * 2 * (M x j * x j) +
          F (norm5Sq x) * partialX (fun y => M y j) j x := by
        simp [Function.comp_apply]; ring
      rw [hval] at hmul
      exact hmul
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM0, mul_zero, zero_add]
  -- Compute ∑_j G(simVec x t) a j * x j and div(Tloc)
  simp only [spatialDivAt]
  unfold Tloc Gloc packVec
  by_cases ha : a.1 < 15 <;> simp only [ha, ↓reduceDIte]
  · set α : Fin 3 := ⟨a.1 / 5, by omega⟩
    set k : Fin 5 := ⟨a.1 % 5, by omega⟩
    let F1 : ℝ → ℝ := fun r2 => (r2 - t) ^ (-gammaR / 2) * a1Hat (r2 / (r2 - t)) α / 8
    have hF1 : DifferentiableAt ℝ F1 (norm5Sq x) := by
      unfold F1 a1Hat
      have hsub : DifferentiableAt ℝ (fun r2 => r2 - t) (norm5Sq x) :=
        differentiableAt_id.sub (differentiableAt_const t)
      have hdiv : DifferentiableAt ℝ (fun r2 => r2 / (r2 - t)) (norm5Sq x) :=
        differentiableAt_id.div hsub hw_ne
      have hpow : DifferentiableAt ℝ (fun r2 => (r2 - t) ^ (-gammaR / 2)) (norm5Sq x) :=
        hsub.rpow_const (Or.inl hw_ne)
      exact (hpow.mul (((((differentiableAt_const _).add (hdiv.mul_const _)).add
        ((hdiv.pow 2).mul_const _)).add ((hdiv.pow 3).mul_const _)))).div_const 8
    let M1 : (Fin 5 → ℝ) → Fin 5 → ℝ := fun y j =>
      Real.sqrt (norm5Sq y) * (if k = j then 1 else 0) - y k * y j / Real.sqrt (norm5Sq y)
    have hM1_diff : ∀ j, DifferentiableAt ℝ (fun y => M1 y j) x := by
      intro j
      have hr_d : DifferentiableAt ℝ (fun y => Real.sqrt (norm5Sq y)) x :=
        differentiableAt_sqrt_of_pos (contDiff_norm5Sq.differentiable (by simp) x) hr2
      have hprod : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => y k * y j) x :=
        (differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℝ)) k).mul
          (differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℝ)) j)
      exact (hr_d.mul_const _).sub (diffAt_div hprod hr_d hr_ne)
    have hM1_rad : ∑ j : Fin 5, M1 x j * x j = 0 := by
      dsimp only [M1]
      calc
        ∑ j : Fin 5, (Real.sqrt (norm5Sq x) * (if k = j then 1 else 0) -
            x k * x j / Real.sqrt (norm5Sq x)) * x j
        _ = ∑ j : Fin 5, (Real.sqrt (norm5Sq x) * (if k = j then 1 else 0) * x j -
            x k / Real.sqrt (norm5Sq x) * (x j) ^ 2) := by
          congr 1; funext j; ring
        _ = Real.sqrt (norm5Sq x) * x k - x k / Real.sqrt (norm5Sq x) * norm5Sq x := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 1; simp [eq_comm]
        _ = 0 := by field_simp [hr_ne]; rw [hsq]; ring
    have hdivM1 : ∑ j : Fin 5, partialX (fun y => M1 y j) j x = -4 * x k / Real.sqrt (norm5Sq x) := by
      have hterm : ∀ j : Fin 5,
          partialX (fun y => M1 y j) j x =
            (x j / Real.sqrt (norm5Sq x)) * (if k = j then 1 else 0) -
            (((if k = j then 1 else 0) * x j + x k) / Real.sqrt (norm5Sq x) -
             x k * (x j) ^ 2 / (Real.sqrt (norm5Sq x) * norm5Sq x)) := by
        intro j
        apply partialX_eq_deriv_line (hM1_diff j)
        have hrd := hasDerivAt_sqrt_of_pos (hasDerivAt_norm5Sq_line x j) (by simpa using hr2)
        have h1 := hrd.mul_const (if k = j then (1 : ℝ) else 0)
        have h2 := ((hasDerivAt_coord x k j).mul (hasDerivAt_coord x j j)).div hrd (by simpa using hr_ne)
        convert h1.sub h2 using 1
        simp only [Pi.mul_apply, zero_smul, add_zero, ↓reduceIte]
        field_simp [hr_ne, hr2_ne]
        rw [hsq]; ring
      simp_rw [hterm]
      calc
        ∑ j : Fin 5, ((x j / Real.sqrt (norm5Sq x)) * (if k = j then 1 else 0) -
            (((if k = j then 1 else 0) * x j + x k) / Real.sqrt (norm5Sq x) -
             x k * (x j) ^ 2 / (Real.sqrt (norm5Sq x) * norm5Sq x)))
        _ = ∑ j : Fin 5, (-x k / Real.sqrt (norm5Sq x) +
              x k / (Real.sqrt (norm5Sq x) * norm5Sq x) * (x j) ^ 2) := by
          congr 1; funext j; ring
        _ = 5 * (-x k / Real.sqrt (norm5Sq x)) +
              x k / (Real.sqrt (norm5Sq x) * norm5Sq x) * norm5Sq x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; change _ + _ * norm5Sq x = _; simp
        _ = -4 * x k / Real.sqrt (norm5Sq x) := by
          field_simp [hr_ne, hr2_ne]; ring
    have hdivT : ∑ j : Fin 5, partialX (fun y => F1 (norm5Sq y) * M1 y j) j x =
        F1 (norm5Sq x) * (-4 * x k / Real.sqrt (norm5Sq x)) := by
      rw [hrad_div F1 hF1 M1 hM1_diff hM1_rad, hdivM1]
    have hGsum : ∑ j : Fin 5, (rhoVal x t *
        (d1Hat (norm5Sq (simVec x t)) α / 4 * (if k = j then 1 else 0) +
         g1Tilde (norm5Sq (simVec x t)) α * (simVec x t k * simVec x t j))) * x j =
        (norm5Sq x - t) ^ (-gammaR / 2) * a1Hat (norm5Sq x / (norm5Sq x - t)) α * x k := by
      have hgs := g1Tilde_spec (norm5Sq x / (norm5Sq x - t)) α
      simp only [hsim, rhoVal, simVec]
      calc
        ∑ j : Fin 5, ((norm5Sq x - t) ^ (-gammaR / 2) *
            (d1Hat (norm5Sq x / (norm5Sq x - t)) α / 4 * (if k = j then 1 else 0) +
             g1Tilde (norm5Sq x / (norm5Sq x - t)) α *
               (x k / Real.sqrt (norm5Sq x - t) * (x j / Real.sqrt (norm5Sq x - t))))) * x j
        _ = (norm5Sq x - t) ^ (-gammaR / 2) *
            (d1Hat (norm5Sq x / (norm5Sq x - t)) α / 4 *
              (∑ j : Fin 5, (if k = j then (1 : ℝ) else 0) * x j) +
             g1Tilde (norm5Sq x / (norm5Sq x - t)) α * x k / (norm5Sq x - t) *
              (∑ j : Fin 5, (x j) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; funext j
          have : Real.sqrt (norm5Sq x - t) * Real.sqrt (norm5Sq x - t) = norm5Sq x - t := by
            simpa [sq] using hsqw
          field_simp [hsqrtw_ne, hw_ne]; rw [hsqw]; ring
        _ = (norm5Sq x - t) ^ (-gammaR / 2) *
            (d1Hat (norm5Sq x / (norm5Sq x - t)) α / 4 +
             (norm5Sq x / (norm5Sq x - t)) * g1Tilde (norm5Sq x / (norm5Sq x - t)) α) * x k := by
          have hk : ∑ j : Fin 5, (if k = j then (1 : ℝ) else 0) * x j = x k := by simp [eq_comm]
          rw [hk]; change _ * (_ + _ * norm5Sq x) = _; ring
        _ = (norm5Sq x - t) ^ (-gammaR / 2) * a1Hat (norm5Sq x / (norm5Sq x - t)) α * x k := by
          rw [hgs]; ring
    change (∑ j : Fin 5, partialX (fun y => F1 (norm5Sq y) * M1 y j) j x) + _ = 0
    rw [hdivT, hGsum]
    dsimp only [F1, norm5]
    field_simp [hr_ne]; ring
  · set β : Fin 2 := ⟨(a.1 - 15) / 14, by omega⟩
    set m : Fin 14 := ⟨(a.1 - 15) % 14, by omega⟩
    let F2 : ℝ → ℝ := fun r2 =>
      (r2 - t) ^ (-(gammaR + 1) / 2) * Real.sqrt r2 * a2Hat (r2 / (r2 - t)) β / 20
    have hF2 : DifferentiableAt ℝ F2 (norm5Sq x) := by
      unfold F2 a2Hat
      have hsub : DifferentiableAt ℝ (fun r2 => r2 - t) (norm5Sq x) :=
        differentiableAt_id.sub (differentiableAt_const t)
      have hdiv : DifferentiableAt ℝ (fun r2 => r2 / (r2 - t)) (norm5Sq x) :=
        differentiableAt_id.div hsub hw_ne
      have hpow : DifferentiableAt ℝ (fun r2 => (r2 - t) ^ (-(gammaR + 1) / 2)) (norm5Sq x) :=
        hsub.rpow_const (Or.inl hw_ne)
      have hsr : DifferentiableAt ℝ Real.sqrt (norm5Sq x) :=
        differentiableAt_sqrt_of_pos differentiableAt_id hr2
      exact ((hpow.mul hsr).mul ((((differentiableAt_const _).add (hdiv.mul_const _)).add
        ((hdiv.pow 2).mul_const _)))).div_const 20
    let M2 : (Fin 5 → ℝ) → Fin 5 → ℝ := fun y j => DH2 y m j - 2 * H2 y m * y j / norm5Sq y
    have hM2_diff : ∀ j, DifferentiableAt ℝ (fun y => M2 y j) x := by
      intro j
      have hDH2_d : DifferentiableAt ℝ (fun y => DH2 y m j) x :=
        ((contDiff_pi.mp (contDiff_pi.mp DH2_contDiff m) j).differentiable (by simp)).differentiableAt
      have hH2_d : DifferentiableAt ℝ (fun y => H2 y m) x :=
        ((contDiff_pi.mp H2_contDiff m).differentiable (by simp)).differentiableAt
      have hnum_d : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => 2 * H2 y m * y j) x :=
        (hH2_d.const_mul 2).mul (differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℝ)) j)
      exact hDH2_d.sub
        (diffAt_div hnum_d (contDiff_norm5Sq.differentiable (by simp) x) hr2_ne)
    have hM2_rad : ∑ j : Fin 5, M2 x j * x j = 0 := by
      dsimp only [M2]
      calc
        ∑ j : Fin 5, (DH2 x m j - 2 * H2 x m * x j / norm5Sq x) * x j
        _ = ∑ j : Fin 5, (DH2 x m j * x j - 2 * H2 x m / norm5Sq x * (x j) ^ 2) := by
          congr 1; funext j; ring
        _ = 2 * H2 x m - 2 * H2 x m / norm5Sq x * norm5Sq x := by
          rw [Finset.sum_sub_distrib, H2_euler, ← Finset.mul_sum]; rfl
        _ = 0 := by field_simp [hr2_ne]; ring
    have hdivM2 : ∑ j : Fin 5, partialX (fun y => M2 y j) j x = -10 * H2 x m / norm5Sq x := by
      have hterm : ∀ j : Fin 5,
          partialX (fun y => M2 y j) j x =
            partialX (fun y => DH2 y m j) j x -
            ((2 * DH2 x m j * x j + 2 * H2 x m) / norm5Sq x -
             4 * H2 x m * (x j) ^ 2 / (norm5Sq x) ^ 2) := by
        intro j
        apply partialX_eq_deriv_line (hM2_diff j)
        have hDH2_l : HasDerivAt (fun s : ℝ => DH2 (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) m j)
            (partialX (fun y => DH2 y m j) j x) 0 :=
          hasDerivAt_along_line
            (((contDiff_pi.mp (contDiff_pi.mp DH2_contDiff m) j).differentiable (by simp)).differentiableAt) j
        have hH2_l : HasDerivAt (fun s : ℝ => H2 (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) m) (DH2 x m j) 0 := by
          simpa [partialX_H2] using
            hasDerivAt_along_line (((contDiff_pi.mp H2_contDiff m).differentiable (by simp)).differentiableAt) j
        have hr2_l := hasDerivAt_norm5Sq_line x j
        have hnum := (hH2_l.const_mul 2).mul (hasDerivAt_coord x j j)
        convert hDH2_l.sub (hnum.div hr2_l (by simpa using hr2_ne)) using 1
        simp only [Pi.mul_apply, zero_smul, add_zero, ↓reduceIte]
        field_simp [hr2_ne]; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, H2_harmonic x m, zero_sub]
      calc
        -(∑ j : Fin 5, ((2 * DH2 x m j * x j + 2 * H2 x m) / norm5Sq x -
            4 * H2 x m * (x j) ^ 2 / (norm5Sq x) ^ 2))
        _ = -((2 / norm5Sq x) * (∑ j : Fin 5, DH2 x m j * x j) +
              (∑ _j : Fin 5, 2 * H2 x m / norm5Sq x) -
              (4 * H2 x m / (norm5Sq x) ^ 2) * (∑ j : Fin 5, (x j) ^ 2)) := by
          congr 1
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          congr 1
          · congr 1; funext j; ring
          · congr 1; funext j; ring
        _ = -((2 / norm5Sq x) * (2 * H2 x m) + 5 * (2 * H2 x m / norm5Sq x) -
              4 * H2 x m / (norm5Sq x) ^ 2 * norm5Sq x) := by
          rw [H2_euler]; change -(_ + _ - _ * norm5Sq x) = _; simp
        _ = -10 * H2 x m / norm5Sq x := by
          field_simp [hr2_ne]; ring
    have hdivT : ∑ j : Fin 5, partialX (fun y => F2 (norm5Sq y) * M2 y j) j x =
        F2 (norm5Sq x) * (-10 * H2 x m / norm5Sq x) := by
      rw [hrad_div F2 hF2 M2 hM2_diff hM2_rad, hdivM2]
    have hGsum : ∑ j : Fin 5, (rhoVal x t *
        (d2Hat (norm5Sq (simVec x t)) β / 10 * DH2 (simVec x t) m j +
         g2Tilde (norm5Sq (simVec x t)) β * (H2 (simVec x t) m * simVec x t j))) * x j =
        (norm5Sq x - t) ^ (-(gammaR + 1) / 2) * a2Hat (norm5Sq x / (norm5Sq x - t)) β * H2 x m := by
      have hgs := g2Tilde_spec (norm5Sq x / (norm5Sq x - t)) β
      have hsim_smul : simVec x t = (Real.sqrt (norm5Sq x - t))⁻¹ • x := by
        funext i; simp [simVec, div_eq_inv_mul]
      simp only [hsim, rhoVal]
      rw [hsim_smul, DH2_smul, H2_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hp1 : (norm5Sq x - t) ^ (-(gammaR + 1) / 2) =
          (norm5Sq x - t) ^ (-gammaR / 2) * (Real.sqrt (norm5Sq x - t))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hw), ← Real.rpow_add hw]; congr 1; ring
      calc
        ∑ j : Fin 5, ((norm5Sq x - t) ^ (-gammaR / 2) *
            (d2Hat (norm5Sq x / (norm5Sq x - t)) β / 10 * ((Real.sqrt (norm5Sq x - t))⁻¹ * DH2 x m j) +
             g2Tilde (norm5Sq x / (norm5Sq x - t)) β *
               (((Real.sqrt (norm5Sq x - t))⁻¹ ^ 2 * H2 x m) *
                ((Real.sqrt (norm5Sq x - t))⁻¹ * x j)))) * x j
        _ = (norm5Sq x - t) ^ (-gammaR / 2) * (Real.sqrt (norm5Sq x - t))⁻¹ *
            (d2Hat (norm5Sq x / (norm5Sq x - t)) β / 10 * (∑ j : Fin 5, DH2 x m j * x j) +
             g2Tilde (norm5Sq x / (norm5Sq x - t)) β * H2 x m / (norm5Sq x - t) *
               (∑ j : Fin 5, (x j) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; funext j
          field_simp [hsqrtw_ne, hw_ne]; rw [hsqw]; ring
        _ = (norm5Sq x - t) ^ (-(gammaR + 1) / 2) *
            (d2Hat (norm5Sq x / (norm5Sq x - t)) β / 5 +
             (norm5Sq x / (norm5Sq x - t)) * g2Tilde (norm5Sq x / (norm5Sq x - t)) β) * H2 x m := by
          rw [H2_euler, hp1]; change _ * (_ + _ * norm5Sq x) = _; ring
        _ = (norm5Sq x - t) ^ (-(gammaR + 1) / 2) * a2Hat (norm5Sq x / (norm5Sq x - t)) β * H2 x m := by
          rw [hgs]; ring
    change (∑ j : Fin 5, partialX (fun y => F2 (norm5Sq y) * M2 y j) j x) + _ = 0
    rw [hdivT, hGsum]
    dsimp only [F2, norm5]
    field_simp [hr_ne, hr2_ne]; rw [hsq]; ring

private lemma Tloc_cutoff_identity
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {x : Fin 5 → ℝ} {t : ℝ} (hr2 : 0 < norm5Sq x) (hw : 0 < norm5Sq x - t) :
    spatialDivAt (fun y =>
      (χ (norm5 y) * rhoVal y t / 2) • Gloc (simVec y t) +
      (deriv χ (norm5 y)) • Tloc y t) x =
    χ (norm5 x) • deriv (fun τ => Uloc x τ) t := by
  have hχ_diff : DifferentiableAt ℝ χ (norm5 x) := (hχ.differentiable (by simp)).differentiableAt
  have hχ'_diff : DifferentiableAt ℝ (deriv χ) (norm5 x) :=
    ((contDiff_infty_iff_deriv.mp hχ).2.differentiable (by simp)).differentiableAt
  have hnorm_diff : DifferentiableAt ℝ norm5 x :=
    differentiableAt_sqrt_of_pos (contDiff_norm5Sq.differentiable (by simp) x) hr2
  have hG_diff : ∀ a j, DifferentiableAt ℝ (fun y => rhoVal y t * Gloc (simVec y t) a j) x := by
    intro a j
    have hr_d : DifferentiableAt ℝ (fun y => rhoVal y t) x :=
      ((contDiff_norm5Sq.differentiable (by simp) x).sub (differentiableAt_const t)).rpow_const
        (Or.inl (ne_of_gt hw))
    have hsim_d : DifferentiableAt ℝ (fun y => simVec y t) x := by
      rw [differentiableAt_pi]; intro i
      have hw_d : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => norm5Sq y - t) x :=
        (contDiff_norm5Sq.differentiable (by simp) x).sub (differentiableAt_const t)
      have hsq_d : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => Real.sqrt (norm5Sq y - t)) x :=
        differentiableAt_sqrt_of_pos (f := fun y : Fin 5 → ℝ => norm5Sq y - t) hw_d hw
      exact diffAt_div (differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℝ)) i) hsq_d
        (ne_of_gt (Real.sqrt_pos.mpr hw))
    exact hr_d.mul (((contDiff_pi.mp (contDiff_pi.mp Gloc_smooth a) j).differentiable
      (by simp) _).comp x hsim_d)
  have hT_diff : ∀ a j, DifferentiableAt ℝ (fun y => Tloc y t a j) x := by
    intro a j
    have hopenS : IsOpen {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 ∧ 0 < norm5Sq p.1 - p.2} :=
      (isOpen_lt continuous_const (contDiff_norm5Sq.continuous.comp continuous_fst)).inter
        (isOpen_lt continuous_const ((contDiff_norm5Sq.continuous.comp continuous_fst).sub continuous_snd))
    have hcd := (contDiffOn_pi.mp (contDiffOn_pi.mp Tloc_smooth a) j).contDiffAt
      (hopenS.mem_nhds (show (x, t) ∈ {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 ∧ 0 < norm5Sq p.1 - p.2}
        from ⟨hr2, hw⟩))
    exact (hcd.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hdivG := congr_fun (rho_Gloc_div hw)
  funext a
  simp only [spatialDivAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin 5,
      partialX (fun y =>
        χ (norm5 y) * rhoVal y t / 2 * Gloc (simVec y t) a j +
        deriv χ (norm5 y) * Tloc y t a j) j x =
      (χ (norm5 x) / 2) * partialX (fun y => rhoVal y t * Gloc (simVec y t) a j) j x +
      (deriv χ (norm5 x) / (2 * norm5 x)) * (rhoVal x t * Gloc (simVec x t) a j * x j) +
      (deriv (deriv χ) (norm5 x) / norm5 x) * (Tloc x t a j * x j) +
      deriv χ (norm5 x) * partialX (fun y => Tloc y t a j) j x := by
    intro j
    have hχn : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => χ (norm5 y)) x :=
      hχ_diff.comp x hnorm_diff
    have h1 : DifferentiableAt ℝ (fun y => (χ (norm5 y) / 2) * (rhoVal y t * Gloc (simVec y t) a j)) x := by
      have hhalf : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => χ (norm5 y) / 2) x := by
        simpa [div_eq_mul_inv] using hχn.mul_const ((2 : ℝ)⁻¹)
      exact hhalf.mul (hG_diff a j)
    have h2 : DifferentiableAt ℝ (fun y => deriv χ (norm5 y) * Tloc y t a j) x :=
      (hχ'_diff.comp x hnorm_diff).mul (hT_diff a j)
    have hrew : (fun y => χ (norm5 y) * rhoVal y t / 2 * Gloc (simVec y t) a j +
        deriv χ (norm5 y) * Tloc y t a j) =
      fun y => (χ (norm5 y) / 2) * (rhoVal y t * Gloc (simVec y t) a j) +
        deriv χ (norm5 y) * Tloc y t a j := by
      funext y; ring
    rw [hrew]
    apply partialX_eq_deriv_line (h1.add h2)
    have hnl : HasDerivAt (fun s : ℝ => norm5 (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)))
        (x j / norm5 x) 0 := by
      simpa [partialX_norm5 hr2] using hasDerivAt_along_line hnorm_diff j
    have hχ_at0 : HasDerivAt χ (deriv χ (norm5 x))
        ((fun s : ℝ => norm5 (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ))) 0) := by
      simpa using hχ_diff.hasDerivAt
    have hχ'_at0 : HasDerivAt (deriv χ) (deriv (deriv χ) (norm5 x))
        ((fun s : ℝ => norm5 (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ))) 0) := by
      simpa using hχ'_diff.hasDerivAt
    have hχl : HasDerivAt (fun s : ℝ => χ (norm5 (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ))) / 2)
        (deriv χ (norm5 x) * (x j / norm5 x) / 2) 0 :=
      (hχ_at0.comp 0 hnl).div_const 2
    have hχ'l : HasDerivAt (fun s : ℝ => deriv χ (norm5 (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ))))
        (deriv (deriv χ) (norm5 x) * (x j / norm5 x)) 0 := by
      exact hχ'_at0.comp 0 hnl
    have hGl : HasDerivAt (fun s : ℝ => rhoVal (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) t *
        Gloc (simVec (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) t) a j)
        (partialX (fun y => rhoVal y t * Gloc (simVec y t) a j) j x) 0 :=
      hasDerivAt_along_line (hG_diff a j) j
    have hTl : HasDerivAt (fun s : ℝ => Tloc (x + s • (Pi.single j (1 : ℝ) : Fin 5 → ℝ)) t a j)
        (partialX (fun y => Tloc y t a j) j x) 0 :=
      hasDerivAt_along_line (hT_diff a j) j
    convert (hχl.mul hGl).add (hχ'l.mul hTl) using 1
    simp only [zero_smul, add_zero]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Tloc_radial_zero hr2 a, mul_zero, add_zero]
  have hGdiv_a : ∑ j : Fin 5, partialX (fun y => rhoVal y t * Gloc (simVec y t) a j) j x =
      2 * deriv (fun τ => Uloc x τ) t a := by
    simpa [spatialDivAt, Pi.smul_apply, smul_eq_mul] using hdivG a
  have hcancel := Tloc_div_plus_radial_G hr2 hw a
  simp only [spatialDivAt] at hcancel
  rw [hGdiv_a]
  have hcomb : deriv χ (norm5 x) / (2 * norm5 x) *
        ∑ j : Fin 5, rhoVal x t * Gloc (simVec x t) a j * x j +
      deriv χ (norm5 x) * ∑ j : Fin 5, partialX (fun y => Tloc y t a j) j x =
      deriv χ (norm5 x) * (∑ j : Fin 5, partialX (fun y => Tloc y t a j) j x +
        1 / (2 * norm5 x) * ∑ j : Fin 5, rhoVal x t * Gloc (simVec x t) a j * x j) := by
    ring
  rw [add_assoc, hcomb, hcancel, mul_zero, add_zero]
  ring

/-! ## 8. Cross contraction identity (4): $G(se) : P(bh)$ -/

private lemma cross_M1_N1 (s b : ℝ) :
    (∑ α : Fin 3, (a1Hat (s ^ 2) α * (q1Hat (b ^ 2) α + b ^ 2 * p1Tilde (b ^ 2) α) +
      d1Hat (s ^ 2) α * q1Hat (b ^ 2) α)) = M1_val s b ∧
    (∑ α : Fin 3, (s ^ 2 * g1Tilde (s ^ 2) α) * (b ^ 2 * p1Tilde (b ^ 2) α)) = N1_val s b := by
  have hswap : ∀ f : Fin 4 → Fin 3 → Fin 3 → ℝ,
      (∑ α : Fin 3, ∑ k : Fin 4, ∑ l : Fin 3, f k l α) =
      ∑ k : Fin 4, ∑ l : Fin 3, ∑ α : Fin 3, f k l α := by
    intro f; rw [Finset.sum_comm]; congr 1; funext k; rw [Finset.sum_comm]
  have hM1 : M1_val s b =
      ∑ α : Fin 3, ∑ k : Fin 4, ∑ l : Fin 3,
        s ^ (2 * k.1) * b ^ (2 * l.1) *
          ((5 + ((2 * k.1 : ℕ) : ℝ) + ((2 * l.1 : ℕ) : ℝ)) *
            (A1vec k α * Q1vec l α) -
           (gammaR + ((2 * k.1 : ℕ) : ℝ)) *
            (A1vec k α * Q1vec l α +
              (if hk : k.1 < 3 then Q1vec ⟨k.1, hk⟩ α * Q1vec l α else 0)) * s ^ 2 -
           (gammaR + ((2 * l.1 : ℕ) : ℝ)) *
            (A1vec k α * Q1vec l α) * b ^ 2) := by
    rw [hswap]
    have hinner : ∀ (k : Fin 4) (l : Fin 3),
        (∑ α : Fin 3, s ^ (2 * k.1) * b ^ (2 * l.1) *
          ((5 + ((2 * k.1 : ℕ) : ℝ) + ((2 * l.1 : ℕ) : ℝ)) * (A1vec k α * Q1vec l α) -
           (gammaR + ((2 * k.1 : ℕ) : ℝ)) *
            (A1vec k α * Q1vec l α +
              (if hk : k.1 < 3 then Q1vec ⟨k.1, hk⟩ α * Q1vec l α else 0)) * s ^ 2 -
           (gammaR + ((2 * l.1 : ℕ) : ℝ)) * (A1vec k α * Q1vec l α) * b ^ 2)) =
        s ^ (2 * k.1) * b ^ (2 * l.1) *
          ((5 + ((2 * k.1 : ℕ) : ℝ) + ((2 * l.1 : ℕ) : ℝ)) *
            bR ⟨2 * k.1, by omega⟩ ⟨2 * l.1, by omega⟩ -
           (gammaR + ((2 * k.1 : ℕ) : ℝ)) *
            (bR ⟨2 * k.1, by omega⟩ ⟨2 * l.1, by omega⟩ +
              (if hk : k.1 < 3 then cR ⟨2 * k.1, by omega⟩ ⟨2 * l.1, by omega⟩ else 0)) * s ^ 2 -
           (gammaR + ((2 * l.1 : ℕ) : ℝ)) *
            bR ⟨2 * k.1, by omega⟩ ⟨2 * l.1, by omega⟩ * b ^ 2) := by
      intro k l
      have h1 : ∑ α : Fin 3, A1vec k α * Q1vec l α = bR ⟨2 * k.1, by omega⟩ ⟨2 * l.1, by omega⟩ :=
        A1_dot_Q1 k l
      by_cases hk : k.1 < 3
      · have h2 : ∑ α : Fin 3, Q1vec ⟨k.1, hk⟩ α * Q1vec l α =
            cR ⟨2 * k.1, by omega⟩ ⟨2 * l.1, by omega⟩ := Q1_dot_Q1 ⟨k.1, hk⟩ l
        simp only [hk, ↓reduceDIte]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, h1, h2]
      · simp only [hk, ↓reduceDIte, add_zero]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, h1]
    simp_rw [hinner]
    unfold M1_val M_mode idxI1 idxJ1 gramCExt gammaR bR cR
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.sum_univ_four, Fin.sum_univ_three]
    norm_num; ring
  have hN1 : N1_val s b =
      ∑ α : Fin 3, (1 / 4 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 3,
        s ^ (2 * k.1) * b ^ (2 * l.1) *
          (((1 : ℝ) - 1 - ((2 * k.1 : ℕ) : ℝ)) * (A1vec k α * Q1vec l α) +
           (gammaR + ((2 * k.1 : ℕ) : ℝ)) *
            (A1vec k α * Q1vec l α +
              (if hk : k.1 < 3 then Q1vec ⟨k.1, hk⟩ α * Q1vec l α else 0)) * s ^ 2) *
          ((((2 * l.1 : ℕ) : ℝ) + 1 - 1) - (gammaR + ((2 * l.1 : ℕ) : ℝ)) * b ^ 2) := by
    rw [← Finset.mul_sum, hswap]
    have hinner : ∀ (k : Fin 4) (l : Fin 3),
        (∑ α : Fin 3, s ^ (2 * k.1) * b ^ (2 * l.1) *
          (((1 : ℝ) - 1 - ((2 * k.1 : ℕ) : ℝ)) * (A1vec k α * Q1vec l α) +
           (gammaR + ((2 * k.1 : ℕ) : ℝ)) *
            (A1vec k α * Q1vec l α +
              (if hk : k.1 < 3 then Q1vec ⟨k.1, hk⟩ α * Q1vec l α else 0)) * s ^ 2) *
          ((((2 * l.1 : ℕ) : ℝ) + 1 - 1) - (gammaR + ((2 * l.1 : ℕ) : ℝ)) * b ^ 2)) =
        s ^ (2 * k.1) * b ^ (2 * l.1) *
          (((1 : ℝ) - 1 - ((2 * k.1 : ℕ) : ℝ)) * bR ⟨2 * k.1, by omega⟩ ⟨2 * l.1, by omega⟩ +
           (gammaR + ((2 * k.1 : ℕ) : ℝ)) *
            (bR ⟨2 * k.1, by omega⟩ ⟨2 * l.1, by omega⟩ +
              (if hk : k.1 < 3 then cR ⟨2 * k.1, by omega⟩ ⟨2 * l.1, by omega⟩ else 0)) * s ^ 2) *
          ((((2 * l.1 : ℕ) : ℝ) + 1 - 1) - (gammaR + ((2 * l.1 : ℕ) : ℝ)) * b ^ 2) := by
      intro k l
      have h1 : ∑ α : Fin 3, A1vec k α * Q1vec l α = bR ⟨2 * k.1, by omega⟩ ⟨2 * l.1, by omega⟩ :=
        A1_dot_Q1 k l
      by_cases hk : k.1 < 3
      · have h2 : ∑ α : Fin 3, Q1vec ⟨k.1, hk⟩ α * Q1vec l α =
            cR ⟨2 * k.1, by omega⟩ ⟨2 * l.1, by omega⟩ := Q1_dot_Q1 ⟨k.1, hk⟩ l
        simp only [hk, ↓reduceDIte]
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2]
      · simp only [hk, ↓reduceDIte, add_zero]
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, h1]
    simp_rw [hinner]
    unfold N1_val N_mode idxI1 idxJ1 gramCExt gammaR bR cR
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.sum_univ_four, Fin.sum_univ_three]
    norm_num; ring
  constructor
  · rw [hM1]
    apply Finset.sum_congr rfl; intro α _
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, a1Hat, q1Hat, p1Tilde, d1Hat]
    norm_num; ring
  · rw [hN1]
    apply Finset.sum_congr rfl; intro α _
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, g1Tilde, p1Tilde]
    norm_num; ring

private lemma cross_M2_N2 (s b : ℝ) :
    (∑ β : Fin 2, (s * a2Hat (s ^ 2) β * (b * (2 * q2Hat (b ^ 2) β + b ^ 2 * p2Tilde (b ^ 2) β)) +
      (s * d2Hat (s ^ 2) β) * (b * q2Hat (b ^ 2) β))) = M2_val s b ∧
    (∑ β : Fin 2, (5 / 4 : ℝ) * (s ^ 3 * g2Tilde (s ^ 2) β) * (b ^ 3 * p2Tilde (b ^ 2) β)) =
      N2_val s b := by
  have hswap : ∀ f : Fin 3 → Fin 2 → Fin 2 → ℝ,
      (∑ β : Fin 2, ∑ k : Fin 3, ∑ l : Fin 2, f k l β) =
      ∑ k : Fin 3, ∑ l : Fin 2, ∑ β : Fin 2, f k l β := by
    intro f; rw [Finset.sum_comm]; congr 1; funext k; rw [Finset.sum_comm]
  have hM2 : M2_val s b =
      ∑ β : Fin 2, ∑ k : Fin 3, ∑ l : Fin 2,
        s ^ (2 * k.1 + 1) * b ^ (2 * l.1 + 1) *
          ((5 + ((2 * k.1 + 1 : ℕ) : ℝ) + ((2 * l.1 + 1 : ℕ) : ℝ)) *
            (A2vec k β * Q2vec l β) -
           (gammaR + ((2 * k.1 + 1 : ℕ) : ℝ)) *
            (A2vec k β * Q2vec l β +
              (if hk : k.1 < 2 then Q2vec ⟨k.1, hk⟩ β * Q2vec l β else 0)) * s ^ 2 -
           (gammaR + ((2 * l.1 + 1 : ℕ) : ℝ)) *
            (A2vec k β * Q2vec l β) * b ^ 2) := by
    rw [hswap]
    have hinner : ∀ (k : Fin 3) (l : Fin 2),
        (∑ β : Fin 2, s ^ (2 * k.1 + 1) * b ^ (2 * l.1 + 1) *
          ((5 + ((2 * k.1 + 1 : ℕ) : ℝ) + ((2 * l.1 + 1 : ℕ) : ℝ)) * (A2vec k β * Q2vec l β) -
           (gammaR + ((2 * k.1 + 1 : ℕ) : ℝ)) *
            (A2vec k β * Q2vec l β +
              (if hk : k.1 < 2 then Q2vec ⟨k.1, hk⟩ β * Q2vec l β else 0)) * s ^ 2 -
           (gammaR + ((2 * l.1 + 1 : ℕ) : ℝ)) * (A2vec k β * Q2vec l β) * b ^ 2)) =
        s ^ (2 * k.1 + 1) * b ^ (2 * l.1 + 1) *
          ((5 + ((2 * k.1 + 1 : ℕ) : ℝ) + ((2 * l.1 + 1 : ℕ) : ℝ)) *
            bR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * l.1 + 1, by omega⟩ -
           (gammaR + ((2 * k.1 + 1 : ℕ) : ℝ)) *
            (bR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * l.1 + 1, by omega⟩ +
              (if hk : k.1 < 2 then cR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * l.1 + 1, by omega⟩ else 0)) * s ^ 2 -
           (gammaR + ((2 * l.1 + 1 : ℕ) : ℝ)) *
            bR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * l.1 + 1, by omega⟩ * b ^ 2) := by
      intro k l
      have h1 : ∑ β : Fin 2, A2vec k β * Q2vec l β =
          bR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * l.1 + 1, by omega⟩ := A2_dot_Q2 k l
      by_cases hk : k.1 < 2
      · have h2 : ∑ β : Fin 2, Q2vec ⟨k.1, hk⟩ β * Q2vec l β =
            cR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * l.1 + 1, by omega⟩ := Q2_dot_Q2 ⟨k.1, hk⟩ l
        simp only [hk, ↓reduceDIte]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, h1, h2]
      · simp only [hk, ↓reduceDIte, add_zero]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, h1]
    simp_rw [hinner]
    unfold M2_val M_mode idxI2 idxJ2 gramCExt gammaR bR cR
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num; ring
  have hN2 : N2_val s b =
      ∑ β : Fin 2, (1 / 4 : ℝ) * ∑ k : Fin 3, ∑ l : Fin 2,
        s ^ (2 * k.1 + 1) * b ^ (2 * l.1 + 1) *
          (((2 : ℝ) - 1 - ((2 * k.1 + 1 : ℕ) : ℝ)) * (A2vec k β * Q2vec l β) +
           (gammaR + ((2 * k.1 + 1 : ℕ) : ℝ)) *
            (A2vec k β * Q2vec l β +
              (if hk : k.1 < 2 then Q2vec ⟨k.1, hk⟩ β * Q2vec l β else 0)) * s ^ 2) *
          ((((2 * l.1 + 1 : ℕ) : ℝ) + 1 - 2) - (gammaR + ((2 * l.1 + 1 : ℕ) : ℝ)) * b ^ 2) := by
    rw [← Finset.mul_sum, hswap]
    have hinner : ∀ (k : Fin 3) (l : Fin 2),
        (∑ β : Fin 2, s ^ (2 * k.1 + 1) * b ^ (2 * l.1 + 1) *
          (((2 : ℝ) - 1 - ((2 * k.1 + 1 : ℕ) : ℝ)) * (A2vec k β * Q2vec l β) +
           (gammaR + ((2 * k.1 + 1 : ℕ) : ℝ)) *
            (A2vec k β * Q2vec l β +
              (if hk : k.1 < 2 then Q2vec ⟨k.1, hk⟩ β * Q2vec l β else 0)) * s ^ 2) *
          ((((2 * l.1 + 1 : ℕ) : ℝ) + 1 - 2) - (gammaR + ((2 * l.1 + 1 : ℕ) : ℝ)) * b ^ 2)) =
        s ^ (2 * k.1 + 1) * b ^ (2 * l.1 + 1) *
          (((2 : ℝ) - 1 - ((2 * k.1 + 1 : ℕ) : ℝ)) *
            bR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * l.1 + 1, by omega⟩ +
           (gammaR + ((2 * k.1 + 1 : ℕ) : ℝ)) *
            (bR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * l.1 + 1, by omega⟩ +
              (if hk : k.1 < 2 then cR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * l.1 + 1, by omega⟩ else 0)) * s ^ 2) *
          ((((2 * l.1 + 1 : ℕ) : ℝ) + 1 - 2) - (gammaR + ((2 * l.1 + 1 : ℕ) : ℝ)) * b ^ 2) := by
      intro k l
      have h1 : ∑ β : Fin 2, A2vec k β * Q2vec l β =
          bR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * l.1 + 1, by omega⟩ := A2_dot_Q2 k l
      by_cases hk : k.1 < 2
      · have h2 : ∑ β : Fin 2, Q2vec ⟨k.1, hk⟩ β * Q2vec l β =
            cR ⟨2 * k.1 + 1, by omega⟩ ⟨2 * l.1 + 1, by omega⟩ := Q2_dot_Q2 ⟨k.1, hk⟩ l
        simp only [hk, ↓reduceDIte]
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2]
      · simp only [hk, ↓reduceDIte, add_zero]
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, h1]
    simp_rw [hinner]
    unfold N2_val N_mode idxI2 idxJ2 gramCExt gammaR bR cR
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num; ring
  constructor
  · rw [hM2]
    apply Finset.sum_congr rfl; intro β _
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, a2Hat, q2Hat, p2Tilde, d2Hat]
    norm_num; ring
  · rw [hN2]
    apply Finset.sum_congr rfl; intro β _
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, g2Tilde, p2Tilde]
    norm_num; ring

private lemma Gloc_Ploc_cross (s b : ℝ) (e h : Fin 5 → ℝ)
    (he : norm5Sq e = 1) (hh : norm5Sq h = 1) :
    let z := ∑ i : Fin 5, e i * h i
    frobInner (Gloc (s • e)) (Ploc (b • h)) =
      M1_val s b + (z ^ 2 - 1) * N1_val s b +
      z * (M2_val s b + (z ^ 2 - 1) * N2_val s b) := by
  intro z
  have hse : norm5Sq (s • e) = s ^ 2 := by
    unfold norm5Sq; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change s ^ 2 * norm5Sq e = _; rw [he, mul_one]
  have hbh : norm5Sq (b • h) = b ^ 2 := by
    unfold norm5Sq; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change b ^ 2 * norm5Sq h = _; rw [hh, mul_one]
  unfold frobInner
  have hpack : ∀ a : Fin 43,
      ∑ j : Fin 5, Gloc (s • e) a j * Ploc (b • h) a j =
      packVec
        (fun α k => ∑ j : Fin 5,
          (d1Hat (s ^ 2) α / 4 * (if k = j then 1 else 0) +
           g1Tilde (s ^ 2) α * ((s * e k) * (s * e j))) *
          (q1Hat (b ^ 2) α * (if k = j then 1 else 0) +
           p1Tilde (b ^ 2) α * ((b * h k) * (b * h j))))
        (fun β m => ∑ j : Fin 5,
          (d2Hat (s ^ 2) β / 10 * (s * DH2 e m j) +
           g2Tilde (s ^ 2) β * ((s ^ 2 * H2 e m) * (s * e j))) *
          (q2Hat (b ^ 2) β * (b * DH2 h m j) +
           p2Tilde (b ^ 2) β * ((b ^ 2 * H2 h m) * (b * h j)))) a := by
    intro a; unfold Gloc Ploc packVec
    split_ifs with ha
    · simp [hse, hbh]
    · simp [hse, hbh, DH2_smul, H2_smul]
  simp_rw [hpack]
  rw [sum_fin43_pack]
  -- Evaluate Mode 1 block
  have hmode1 :
      (∑ α : Fin 3, ∑ k : Fin 5, ∑ j : Fin 5,
        (d1Hat (s ^ 2) α / 4 * (if k = j then 1 else 0) +
         g1Tilde (s ^ 2) α * ((s * e k) * (s * e j))) *
        (q1Hat (b ^ 2) α * (if k = j then 1 else 0) +
         p1Tilde (b ^ 2) α * ((b * h k) * (b * h j)))) =
      M1_val s b + (z ^ 2 - 1) * N1_val s b := by
    have hinner1 : ∀ α : Fin 3,
        (∑ k : Fin 5, ∑ j : Fin 5,
          (d1Hat (s ^ 2) α / 4 * (if k = j then 1 else 0) +
           g1Tilde (s ^ 2) α * ((s * e k) * (s * e j))) *
          (q1Hat (b ^ 2) α * (if k = j then 1 else 0) +
           p1Tilde (b ^ 2) α * ((b * h k) * (b * h j)))) =
        (a1Hat (s ^ 2) α * (q1Hat (b ^ 2) α + b ^ 2 * p1Tilde (b ^ 2) α) +
         d1Hat (s ^ 2) α * q1Hat (b ^ 2) α) +
        (z ^ 2 - 1) * ((s ^ 2 * g1Tilde (s ^ 2) α) * (b ^ 2 * p1Tilde (b ^ 2) α)) := by
      intro α
      have hg := g1Tilde_spec (s ^ 2) α
      have h1 : ∑ k : Fin 5, ∑ j : Fin 5,
          (if k = j then (1 : ℝ) else 0) * (if k = j then 1 else 0) = 5 := by
        simp
      have h2 : ∑ k : Fin 5, ∑ j : Fin 5, (if k = j then (1 : ℝ) else 0) * (h k * h j) = 1 := by
        simpa [norm5Sq, sq] using hh
      have h3 : ∑ k : Fin 5, ∑ j : Fin 5, (e k * e j) * (if k = j then (1 : ℝ) else 0) = 1 := by
        simpa [norm5Sq, sq] using he
      have h4 : ∑ k : Fin 5, ∑ j : Fin 5, (e k * e j) * (h k * h j) = z ^ 2 := by
        calc
          ∑ k : Fin 5, ∑ j : Fin 5, (e k * e j) * (h k * h j)
          _ = ∑ k : Fin 5, (e k * h k) * (∑ j : Fin 5, e j * h j) := by
            congr 1; funext k; rw [Finset.mul_sum]; congr 1; funext j; ring
          _ = z ^ 2 := by rw [← Finset.sum_mul]; dsimp only [z]; ring
      have hexp :
          (∑ k : Fin 5, ∑ j : Fin 5,
            (d1Hat (s ^ 2) α / 4 * (if k = j then 1 else 0) +
             g1Tilde (s ^ 2) α * ((s * e k) * (s * e j))) *
            (q1Hat (b ^ 2) α * (if k = j then 1 else 0) +
             p1Tilde (b ^ 2) α * ((b * h k) * (b * h j)))) =
          (d1Hat (s ^ 2) α / 4 * q1Hat (b ^ 2) α) *
            (∑ k : Fin 5, ∑ j : Fin 5, (if k = j then (1 : ℝ) else 0) * (if k = j then 1 else 0)) +
          (d1Hat (s ^ 2) α / 4 * p1Tilde (b ^ 2) α * b ^ 2) *
            (∑ k : Fin 5, ∑ j : Fin 5, (if k = j then (1 : ℝ) else 0) * (h k * h j)) +
          (g1Tilde (s ^ 2) α * s ^ 2 * q1Hat (b ^ 2) α) *
            (∑ k : Fin 5, ∑ j : Fin 5, (e k * e j) * (if k = j then (1 : ℝ) else 0)) +
          (g1Tilde (s ^ 2) α * s ^ 2 * p1Tilde (b ^ 2) α * b ^ 2) *
            (∑ k : Fin 5, ∑ j : Fin 5, (e k * e j) * (h k * h j)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; funext k; congr 1; funext j; ring
      rw [hexp, h1, h2, h3, h4]
      linear_combination (q1Hat (b ^ 2) α + b ^ 2 * p1Tilde (b ^ 2) α) * hg
    simp_rw [hinner1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, (cross_M1_N1 s b).1, (cross_M1_N1 s b).2]
  -- Evaluate Mode 2 block
  have hmode2 :
      (∑ β : Fin 2, ∑ m : Fin 14, ∑ j : Fin 5,
        (d2Hat (s ^ 2) β / 10 * (s * DH2 e m j) +
         g2Tilde (s ^ 2) β * ((s ^ 2 * H2 e m) * (s * e j))) *
        (q2Hat (b ^ 2) β * (b * DH2 h m j) +
         p2Tilde (b ^ 2) β * ((b ^ 2 * H2 h m) * (b * h j)))) =
      z * (M2_val s b + (z ^ 2 - 1) * N2_val s b) := by
    have h1 : ∑ m : Fin 14, ∑ j : Fin 5, DH2 e m j * DH2 h m j = 14 * z := DH2_frobInner e h
    have h2 : ∑ m : Fin 14, ∑ j : Fin 5, DH2 e m j * (H2 h m * h j) = 2 * z := by
      rw [DH2_dot_H2y, hh, mul_one]
    have h3 : ∑ m : Fin 14, ∑ j : Fin 5, (H2 e m * e j) * DH2 h m j = 2 * z := by
      have := DH2_dot_H2y h e
      rw [he, mul_one] at this
      have hcomm : ∑ i : Fin 5, h i * e i = z := by
        dsimp only [z]; congr 1; funext i; ring
      rw [hcomm] at this
      convert this using 1
      congr 1; funext m; congr 1; funext j; ring
    have h4 : ∑ m : Fin 14, ∑ j : Fin 5, (H2 e m * e j) * (H2 h m * h j) =
        z * (5 * z ^ 2 - 1) / 4 := by
      calc
        ∑ m : Fin 14, ∑ j : Fin 5, (H2 e m * e j) * (H2 h m * h j)
        _ = (∑ m : Fin 14, H2 e m * H2 h m) * (∑ j : Fin 5, e j * h j) := by
          rw [Finset.sum_mul]; congr 1; funext m; rw [Finset.mul_sum]; congr 1; funext j; ring
        _ = (5 / 4 : ℝ) * (z ^ 2 - (1 / 5 : ℝ) * 1 * 1) * z := by
          rw [H2_inner, he, hh]
        _ = z * (5 * z ^ 2 - 1) / 4 := by ring
    have hinner2 : ∀ β : Fin 2,
        (∑ m : Fin 14, ∑ j : Fin 5,
          (d2Hat (s ^ 2) β / 10 * (s * DH2 e m j) +
           g2Tilde (s ^ 2) β * ((s ^ 2 * H2 e m) * (s * e j))) *
          (q2Hat (b ^ 2) β * (b * DH2 h m j) +
           p2Tilde (b ^ 2) β * ((b ^ 2 * H2 h m) * (b * h j)))) =
        z * ((s * a2Hat (s ^ 2) β * (b * (2 * q2Hat (b ^ 2) β + b ^ 2 * p2Tilde (b ^ 2) β)) +
              (s * d2Hat (s ^ 2) β) * (b * q2Hat (b ^ 2) β)) +
             (z ^ 2 - 1) * ((5 / 4 : ℝ) * (s ^ 3 * g2Tilde (s ^ 2) β) * (b ^ 3 * p2Tilde (b ^ 2) β))) := by
      intro β
      have hg := g2Tilde_spec (s ^ 2) β
      have hexp :
          (∑ m : Fin 14, ∑ j : Fin 5,
            (d2Hat (s ^ 2) β / 10 * (s * DH2 e m j) +
             g2Tilde (s ^ 2) β * ((s ^ 2 * H2 e m) * (s * e j))) *
            (q2Hat (b ^ 2) β * (b * DH2 h m j) +
             p2Tilde (b ^ 2) β * ((b ^ 2 * H2 h m) * (b * h j)))) =
          (d2Hat (s ^ 2) β / 10 * s * q2Hat (b ^ 2) β * b) *
            (∑ m : Fin 14, ∑ j : Fin 5, DH2 e m j * DH2 h m j) +
          (d2Hat (s ^ 2) β / 10 * s * p2Tilde (b ^ 2) β * b ^ 3) *
            (∑ m : Fin 14, ∑ j : Fin 5, DH2 e m j * (H2 h m * h j)) +
          (g2Tilde (s ^ 2) β * s ^ 3 * q2Hat (b ^ 2) β * b) *
            (∑ m : Fin 14, ∑ j : Fin 5, (H2 e m * e j) * DH2 h m j) +
          (g2Tilde (s ^ 2) β * s ^ 3 * p2Tilde (b ^ 2) β * b ^ 3) *
            (∑ m : Fin 14, ∑ j : Fin 5, (H2 e m * e j) * (H2 h m * h j)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; funext m; congr 1; funext j; ring
      rw [hexp, h1, h2, h3, h4]
      linear_combination (z * s * b * (2 * q2Hat (b ^ 2) β + b ^ 2 * p2Tilde (b ^ 2) β)) * hg
    simp_rw [hinner2]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      (cross_M2_N2 s b).1, (cross_M2_N2 s b).2]
  rw [hmode1, hmode2]

/-! ## 9. Exact norm formula, pointwise bounds (6), and terminal/blowup bounds (7) -/

private lemma Uloc_vecNormSq {x : Fin 5 → ℝ} {t : ℝ} (hw : 0 < norm5Sq x - t) :
    let u := norm5Sq x / (norm5Sq x - t)
    vecNormSq (Uloc x t) =
      norm5Sq x * (norm5Sq x - t) ^ (-gammaR) *
        ((∑ α : Fin 3, (q1Hat u α) ^ 2) + u * (∑ β : Fin 2, (q2Hat u β) ^ 2)) := by
  intro u
  have hw_ne : norm5Sq x - t ≠ 0 := ne_of_gt hw
  have hpow1 : (norm5Sq x - t) ^ (-gammaR / 2) * (norm5Sq x - t) ^ (-gammaR / 2) =
      (norm5Sq x - t) ^ (-gammaR) := by
    rw [← Real.rpow_add hw]; congr 1; ring
  have hpow2 : (norm5Sq x - t) ^ (-(gammaR + 1) / 2) * (norm5Sq x - t) ^ (-(gammaR + 1) / 2) =
      (norm5Sq x - t) ^ (-gammaR) / (norm5Sq x - t) := by
    rw [← Real.rpow_add hw, ← Real.rpow_sub_one hw_ne]; congr 1; ring
  unfold vecNormSq vecInner Uloc
  have hpack : ∀ a : Fin 43,
      packVec
        (fun α k => (norm5Sq x - t) ^ (-gammaR / 2) * q1Hat u α * x k)
        (fun β m => (norm5Sq x - t) ^ (-(gammaR + 1) / 2) * q2Hat u β * H2 x m) a *
      packVec
        (fun α k => (norm5Sq x - t) ^ (-gammaR / 2) * q1Hat u α * x k)
        (fun β m => (norm5Sq x - t) ^ (-(gammaR + 1) / 2) * q2Hat u β * H2 x m) a =
      packVec
        (fun α k => ((norm5Sq x - t) ^ (-gammaR / 2) * q1Hat u α * x k) ^ 2)
        (fun β m => ((norm5Sq x - t) ^ (-(gammaR + 1) / 2) * q2Hat u β * H2 x m) ^ 2) a := by
    intro a; unfold packVec; split_ifs <;> ring
  change (∑ a : Fin 43,
      packVec
        (fun α k => (norm5Sq x - t) ^ (-gammaR / 2) * q1Hat u α * x k)
        (fun β m => (norm5Sq x - t) ^ (-(gammaR + 1) / 2) * q2Hat u β * H2 x m) a *
      packVec
        (fun α k => (norm5Sq x - t) ^ (-gammaR / 2) * q1Hat u α * x k)
        (fun β m => (norm5Sq x - t) ^ (-(gammaR + 1) / 2) * q2Hat u β * H2 x m) a) = _
  simp_rw [hpack]
  rw [sum_fin43_pack]
  have hs1 : (∑ α : Fin 3, ∑ k : Fin 5, ((norm5Sq x - t) ^ (-gammaR / 2) * q1Hat u α * x k) ^ 2) =
      norm5Sq x * (norm5Sq x - t) ^ (-gammaR) * (∑ α : Fin 3, (q1Hat u α) ^ 2) := by
    calc
      _ = ∑ α : Fin 3, ((norm5Sq x - t) ^ (-gammaR) * (q1Hat u α) ^ 2) * (∑ k : Fin 5, (x k) ^ 2) := by
        congr 1; funext α; rw [Finset.mul_sum]; congr 1; funext k
        rw [mul_pow, mul_pow, sq ((norm5Sq x - t) ^ (-gammaR / 2)), hpow1]
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; change _ * norm5Sq x = _; ring
  have hs2 : (∑ β : Fin 2, ∑ m : Fin 14, ((norm5Sq x - t) ^ (-(gammaR + 1) / 2) * q2Hat u β * H2 x m) ^ 2) =
      norm5Sq x * (norm5Sq x - t) ^ (-gammaR) * (u * ∑ β : Fin 2, (q2Hat u β) ^ 2) := by
    calc
      _ = ∑ β : Fin 2, ((norm5Sq x - t) ^ (-gammaR) / (norm5Sq x - t) * (q2Hat u β) ^ 2) *
            (∑ m : Fin 14, (H2 x m) ^ 2) := by
        congr 1; funext β; rw [Finset.mul_sum]; congr 1; funext m
        rw [mul_pow, mul_pow, sq ((norm5Sq x - t) ^ (-(gammaR + 1) / 2)), hpow2]
      _ = _ := by
        rw [H2_normSq, ← Finset.sum_mul, ← Finset.mul_sum]
        dsimp only [u]; field_simp [hw_ne]
  rw [hs1, hs2]; ring

private lemma norm5Sq_nonneg (x : Fin 5 → ℝ) : 0 ≤ norm5Sq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm5Sq_pos_of_ne_zero {x : Fin 5 → ℝ} (hx : x ≠ 0) : 0 < norm5Sq x := by
  by_contra h
  push Not at h
  apply hx; funext i
  have hle : (x i) ^ 2 ≤ norm5Sq x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  change x i = 0
  nlinarith [sq_nonneg (x i)]

private lemma Uloc_pointwise_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ x t, norm5Sq x ≤ 1 → -1 ≤ t → t ≤ 0 → 0 < norm5Sq x - t →
      vecNorm (Uloc x t) ≤ C * (norm5Sq x - t) ^ ((1 - gammaR) / 2) ∧
      (0 < norm5Sq x →
        vecNorm (Uloc x t) ≤ C * (norm5 x) ^ (1 - gammaR) ∧
        Real.sqrt (frobNormSq (spatialGradAt (fun y => Uloc y t) x)) ≤ C * (norm5 x) ^ (-gammaR) ∧
        vecNorm (deriv (fun τ => Uloc x τ) t) ≤ C * (norm5 x) ^ (-1 - gammaR)) := by
  -- Continuous upper bounds on compact unit ball / [0, 1]
  have hQ_cont : Continuous (fun u : ℝ =>
      (∑ α : Fin 3, (q1Hat u α) ^ 2) + u * (∑ β : Fin 2, (q2Hat u β) ^ 2)) := by
    unfold q1Hat q2Hat; fun_prop
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hQ_cont.continuousOn
  have hP_cont : Continuous (fun v : Fin 5 → ℝ => frobNormSq (Ploc v)) := by
    have hPc := Ploc_smooth.continuous
    unfold frobNormSq frobInner
    fun_prop
  have hball_compact : IsCompact {v : Fin 5 → ℝ | norm5Sq v ≤ 1} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_le contDiff_norm5Sq.continuous continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 5 → ℝ)]
      refine ⟨1, fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hle : (v i) ^ 2 ≤ 1 :=
        le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)) hv
      rw [Real.norm_eq_abs]; nlinarith [sq_abs (v i), abs_nonneg (v i)]
  obtain ⟨M2, hM2⟩ := hball_compact.exists_bound_of_continuousOn hP_cont.continuousOn
  have hT_cont : Continuous (fun u : ℝ =>
      u * (∑ α : Fin 3,
        ((gammaR / 2) * Q1vec 0 α + ((gammaR + 2) / 2) * u * Q1vec 1 α +
         ((gammaR + 4) / 2) * u ^ 2 * Q1vec 2 α) ^ 2) +
      u ^ 2 * (∑ β : Fin 2,
        (((gammaR + 1) / 2) * Q2vec 0 β + ((gammaR + 3) / 2) * u * Q2vec 1 β) ^ 2)) := by
    fun_prop
  obtain ⟨M3, hM3⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hT_cont.continuousOn
  let C : ℝ := max 1 (max (Real.sqrt (max 0 M1)) (max (Real.sqrt (max 0 M2)) (Real.sqrt (max 0 M3))))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC1 : Real.sqrt (max 0 M1) ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2 : Real.sqrt (max 0 M2) ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC3 : Real.sqrt (max 0 M3) ≤ C :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨C, hC_pos, fun x t hx ht1 ht0 hw => ?_⟩
  have hu0 : 0 ≤ norm5Sq x / (norm5Sq x - t) :=
    div_nonneg (norm5Sq_nonneg x) (le_of_lt hw)
  have hu1 : norm5Sq x / (norm5Sq x - t) ≤ 1 := by
    rw [div_le_one hw]; linarith
  have hu_mem : norm5Sq x / (norm5Sq x - t) ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0, hu1⟩
  have hU_main : vecNorm (Uloc x t) ≤ Real.sqrt (max 0 M1) * Real.sqrt (norm5Sq x) *
      (norm5Sq x - t) ^ (-gammaR / 2) := by
    unfold vecNorm
    rw [Uloc_vecNormSq hw]
    have hq_le : (∑ α : Fin 3, (q1Hat (norm5Sq x / (norm5Sq x - t)) α) ^ 2) +
        (norm5Sq x / (norm5Sq x - t)) * (∑ β : Fin 2, (q2Hat (norm5Sq x / (norm5Sq x - t)) β) ^ 2) ≤
        max 0 M1 := le_trans (le_abs_self _) (le_trans (hM1 _ hu_mem) (le_max_right 0 M1))
    have h1 : norm5Sq x * (norm5Sq x - t) ^ (-gammaR) *
        ((∑ α : Fin 3, (q1Hat (norm5Sq x / (norm5Sq x - t)) α) ^ 2) +
         (norm5Sq x / (norm5Sq x - t)) * (∑ β : Fin 2, (q2Hat (norm5Sq x / (norm5Sq x - t)) β) ^ 2)) ≤
        max 0 M1 * norm5Sq x * (norm5Sq x - t) ^ (-gammaR) := by
      have hnn : 0 ≤ norm5Sq x * (norm5Sq x - t) ^ (-gammaR) :=
        mul_nonneg (norm5Sq_nonneg x) (Real.rpow_nonneg (le_of_lt hw) _)
      nlinarith
    calc
      Real.sqrt _ ≤ Real.sqrt (max 0 M1 * norm5Sq x * (norm5Sq x - t) ^ (-gammaR)) :=
        Real.sqrt_le_sqrt h1
      _ = Real.sqrt (max 0 M1) * Real.sqrt (norm5Sq x) * Real.sqrt ((norm5Sq x - t) ^ (-gammaR)) := by
        rw [Real.sqrt_mul (mul_nonneg (le_max_left 0 M1) (norm5Sq_nonneg x)),
          Real.sqrt_mul (le_max_left 0 M1)]
      _ = Real.sqrt (max 0 M1) * Real.sqrt (norm5Sq x) * (norm5Sq x - t) ^ (-gammaR / 2) := by
        congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hw)]; congr 1; ring
  have h1 : vecNorm (Uloc x t) ≤ C * (norm5Sq x - t) ^ ((1 - gammaR) / 2) := by
    have hr_le : Real.sqrt (norm5Sq x) ≤ (norm5Sq x - t) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
    have hmul : Real.sqrt (norm5Sq x) * (norm5Sq x - t) ^ (-gammaR / 2) ≤
        (norm5Sq x - t) ^ ((1 - gammaR) / 2) := by
      calc
        Real.sqrt (norm5Sq x) * (norm5Sq x - t) ^ (-gammaR / 2)
        _ ≤ (norm5Sq x - t) ^ ((1 : ℝ) / 2) * (norm5Sq x - t) ^ (-gammaR / 2) :=
          mul_le_mul_of_nonneg_right hr_le (Real.rpow_nonneg (le_of_lt hw) _)
        _ = (norm5Sq x - t) ^ ((1 - gammaR) / 2) := by
          rw [← Real.rpow_add hw]; congr 1; ring
    calc
      vecNorm (Uloc x t) ≤ Real.sqrt (max 0 M1) * (Real.sqrt (norm5Sq x) * (norm5Sq x - t) ^ (-gammaR / 2)) := by
        linarith
      _ ≤ C * (norm5Sq x - t) ^ ((1 - gammaR) / 2) := by
        refine mul_le_mul hC1 hmul (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (le_of_lt hw) _))
          (le_of_lt hC_pos)
  refine ⟨h1, fun hr2 => ?_⟩
  have hr_pos : 0 < norm5 x := Real.sqrt_pos.mpr hr2
  have hw_ge : norm5Sq x ≤ norm5Sq x - t := by linarith
  have hgamma_pos : 0 < gammaR := by unfold gammaR gammaQ; norm_num
  have hw_rpow_le : ∀ p : ℝ, p ≤ 0 → (norm5Sq x - t) ^ p ≤ (norm5 x) ^ (2 * p) := by
    intro p hp
    have hle : (norm5Sq x - t) ^ p ≤ (norm5Sq x) ^ p :=
      Real.rpow_le_rpow_of_nonpos hr2 hw_ge hp
    have heq : (norm5 x) ^ (2 * p) = (norm5Sq x) ^ p := by
      unfold norm5; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hr2)]; congr 1; ring
    rwa [heq]
  -- (a) |U| ≤ C r^(1-γ)
  have hb1 : vecNorm (Uloc x t) ≤ C * (norm5 x) ^ (1 - gammaR) := by
    have hpow := hw_rpow_le (-gammaR / 2) (by linarith)
    have hrpow : norm5 x * (norm5 x) ^ (2 * (-gammaR / 2)) = (norm5 x) ^ (1 - gammaR) := by
      rw [show (1 : ℝ) - gammaR = 1 + 2 * (-gammaR / 2) by ring, Real.rpow_add hr_pos, Real.rpow_one]
    calc
      vecNorm (Uloc x t) ≤ Real.sqrt (max 0 M1) * (norm5 x * (norm5Sq x - t) ^ (-gammaR / 2)) := by
        simpa [norm5, mul_assoc] using hU_main
      _ ≤ C * (norm5 x * (norm5 x) ^ (2 * (-gammaR / 2))) := by
        refine mul_le_mul hC1
          (mul_le_mul_of_nonneg_left hpow (le_of_lt hr_pos))
          (mul_nonneg (le_of_lt hr_pos) (Real.rpow_nonneg (le_of_lt hw) _))
          (le_of_lt hC_pos)
      _ = C * (norm5 x) ^ (1 - gammaR) := by rw [hrpow]
  -- (b) |DU| ≤ C r^(-γ)
  have hb2 : Real.sqrt (frobNormSq (spatialGradAt (fun y => Uloc y t) x)) ≤
      C * (norm5 x) ^ (-gammaR) := by
    rw [Uloc_spatialGrad hw]
    have hsmul : frobNormSq (rhoVal x t • Ploc (simVec x t)) =
        (rhoVal x t) ^ 2 * frobNormSq (Ploc (simVec x t)) := by
      unfold frobNormSq frobInner
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1; funext a; congr 1; funext j; ring
    rw [hsmul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (show 0 ≤ rhoVal x t from Real.rpow_nonneg (le_of_lt hw) _)]
    have hP_le : frobNormSq (Ploc (simVec x t)) ≤ max 0 M2 := by
      have hmem : simVec x t ∈ {v : Fin 5 → ℝ | norm5Sq v ≤ 1} := by
        change norm5Sq (simVec x t) ≤ 1; rwa [norm5Sq_simVec hw]
      exact le_trans (le_abs_self _) (le_trans (hM2 _ hmem) (le_max_right 0 M2))
    have hpow := hw_rpow_le (-gammaR / 2) (by linarith)
    have h2 : 2 * (-gammaR / 2) = -gammaR := by ring
    rw [h2] at hpow
    calc
      rhoVal x t * Real.sqrt (frobNormSq (Ploc (simVec x t)))
      _ = Real.sqrt (frobNormSq (Ploc (simVec x t))) * (norm5Sq x - t) ^ (-gammaR / 2) := by
        unfold rhoVal; ring
      _ ≤ C * (norm5 x) ^ (-gammaR) :=
        mul_le_mul (le_trans (Real.sqrt_le_sqrt hP_le) hC2) hpow
          (Real.rpow_nonneg (le_of_lt hw) _) (le_of_lt hC_pos)
  -- (c) |U_t| ≤ C r^(-1-γ)
  have hb3 : vecNorm (deriv (fun τ => Uloc x τ) t) ≤ C * (norm5 x) ^ (-1 - gammaR) := by
    rw [(hasDerivAt_Uloc_t hw).deriv]
    set u := norm5Sq x / (norm5Sq x - t)
    have hsq_Ut : vecNormSq (packVec
        (fun α k =>
          (norm5Sq x - t) ^ (-gammaR / 2 - 1) *
            ((gammaR / 2) * Q1vec 0 α + ((gammaR + 2) / 2) * u * Q1vec 1 α +
             ((gammaR + 4) / 2) * u ^ 2 * Q1vec 2 α) * x k)
        (fun β m =>
          (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
            (((gammaR + 1) / 2) * Q2vec 0 β + ((gammaR + 3) / 2) * u * Q2vec 1 β) * H2 x m)) =
      (norm5Sq x - t) ^ (-1 - gammaR) *
        (u * (∑ α : Fin 3,
          ((gammaR / 2) * Q1vec 0 α + ((gammaR + 2) / 2) * u * Q1vec 1 α +
           ((gammaR + 4) / 2) * u ^ 2 * Q1vec 2 α) ^ 2) +
         u ^ 2 * (∑ β : Fin 2,
          (((gammaR + 1) / 2) * Q2vec 0 β + ((gammaR + 3) / 2) * u * Q2vec 1 β) ^ 2)) := by
      unfold vecNormSq vecInner
      have hpack : ∀ a : Fin 43,
          packVec
            (fun α k => (norm5Sq x - t) ^ (-gammaR / 2 - 1) *
              ((gammaR / 2) * Q1vec 0 α + ((gammaR + 2) / 2) * u * Q1vec 1 α +
               ((gammaR + 4) / 2) * u ^ 2 * Q1vec 2 α) * x k)
            (fun β m => (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
              (((gammaR + 1) / 2) * Q2vec 0 β + ((gammaR + 3) / 2) * u * Q2vec 1 β) * H2 x m) a *
          packVec
            (fun α k => (norm5Sq x - t) ^ (-gammaR / 2 - 1) *
              ((gammaR / 2) * Q1vec 0 α + ((gammaR + 2) / 2) * u * Q1vec 1 α +
               ((gammaR + 4) / 2) * u ^ 2 * Q1vec 2 α) * x k)
            (fun β m => (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
              (((gammaR + 1) / 2) * Q2vec 0 β + ((gammaR + 3) / 2) * u * Q2vec 1 β) * H2 x m) a =
          packVec
            (fun α k => ((norm5Sq x - t) ^ (-gammaR / 2 - 1) *
              ((gammaR / 2) * Q1vec 0 α + ((gammaR + 2) / 2) * u * Q1vec 1 α +
               ((gammaR + 4) / 2) * u ^ 2 * Q1vec 2 α) * x k) ^ 2)
            (fun β m => ((norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
              (((gammaR + 1) / 2) * Q2vec 0 β + ((gammaR + 3) / 2) * u * Q2vec 1 β) * H2 x m) ^ 2) a := by
        intro a; unfold packVec; split_ifs <;> ring
      simp_rw [hpack]
      rw [sum_fin43_pack]
      have hp1 : ((norm5Sq x - t) ^ (-gammaR / 2 - 1)) ^ 2 * norm5Sq x =
          (norm5Sq x - t) ^ (-1 - gammaR) * u := by
        rw [sq, ← Real.rpow_add hw]
        have : (norm5Sq x - t) ^ (-gammaR / 2 - 1 + (-gammaR / 2 - 1)) =
            (norm5Sq x - t) ^ (-1 - gammaR) / (norm5Sq x - t) := by
          rw [← Real.rpow_sub_one (ne_of_gt hw)]; congr 1; ring
        rw [this]; dsimp only [u]; ring
      have hp2 : ((norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1)) ^ 2 * (norm5Sq x) ^ 2 =
          (norm5Sq x - t) ^ (-1 - gammaR) * u ^ 2 := by
        rw [sq, ← Real.rpow_add hw]
        have : (norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1 + (-(gammaR + 1) / 2 - 1)) =
            (norm5Sq x - t) ^ (-1 - gammaR) / (norm5Sq x - t) ^ 2 := by
          rw [← Real.rpow_natCast (norm5Sq x - t) 2, ← Real.rpow_sub hw]; congr 1; push_cast; ring
        rw [this]; dsimp only [u]; field_simp [ne_of_gt hw]
      have hs1 : (∑ α : Fin 3, ∑ k : Fin 5, ((norm5Sq x - t) ^ (-gammaR / 2 - 1) *
          ((gammaR / 2) * Q1vec 0 α + ((gammaR + 2) / 2) * u * Q1vec 1 α +
           ((gammaR + 4) / 2) * u ^ 2 * Q1vec 2 α) * x k) ^ 2) =
          (norm5Sq x - t) ^ (-1 - gammaR) * u * ∑ α : Fin 3,
            ((gammaR / 2) * Q1vec 0 α + ((gammaR + 2) / 2) * u * Q1vec 1 α +
             ((gammaR + 4) / 2) * u ^ 2 * Q1vec 2 α) ^ 2 := by
        calc
          _ = ∑ α : Fin 3, (((norm5Sq x - t) ^ (-gammaR / 2 - 1)) ^ 2 *
                ((gammaR / 2) * Q1vec 0 α + ((gammaR + 2) / 2) * u * Q1vec 1 α +
                 ((gammaR + 4) / 2) * u ^ 2 * Q1vec 2 α) ^ 2) * (∑ k : Fin 5, (x k) ^ 2) := by
            congr 1; funext α; rw [Finset.mul_sum]; congr 1; funext k; ring
          _ = _ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            change _ * norm5Sq x = _
            rw [mul_assoc, mul_comm (∑ _ : Fin 3, _), ← mul_assoc, hp1]
      have hs2 : (∑ β : Fin 2, ∑ m : Fin 14, ((norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1) *
          (((gammaR + 1) / 2) * Q2vec 0 β + ((gammaR + 3) / 2) * u * Q2vec 1 β) * H2 x m) ^ 2) =
          (norm5Sq x - t) ^ (-1 - gammaR) * u ^ 2 * ∑ β : Fin 2,
            (((gammaR + 1) / 2) * Q2vec 0 β + ((gammaR + 3) / 2) * u * Q2vec 1 β) ^ 2 := by
        calc
          _ = ∑ β : Fin 2, (((norm5Sq x - t) ^ (-(gammaR + 1) / 2 - 1)) ^ 2 *
                (((gammaR + 1) / 2) * Q2vec 0 β + ((gammaR + 3) / 2) * u * Q2vec 1 β) ^ 2) *
                (∑ m : Fin 14, (H2 x m) ^ 2) := by
            congr 1; funext β; rw [Finset.mul_sum]; congr 1; funext m; ring
          _ = _ := by
            rw [H2_normSq, ← Finset.sum_mul, ← Finset.mul_sum,
              mul_assoc, mul_comm (∑ _ : Fin 2, _), ← mul_assoc, hp2]
      rw [hs1, hs2]; ring
    unfold vecNorm
    rw [hsq_Ut]
    have hT_le : u * (∑ α : Fin 3, ((gammaR / 2) * Q1vec 0 α + ((gammaR + 2) / 2) * u * Q1vec 1 α +
        ((gammaR + 4) / 2) * u ^ 2 * Q1vec 2 α) ^ 2) +
        u ^ 2 * (∑ β : Fin 2, (((gammaR + 1) / 2) * Q2vec 0 β +
        ((gammaR + 3) / 2) * u * Q2vec 1 β) ^ 2) ≤ max 0 M3 :=
      le_trans (le_abs_self _) (le_trans (hM3 _ hu_mem) (le_max_right 0 M3))
    have hpow := hw_rpow_le ((-1 - gammaR) / 2) (by linarith)
    have h2 : 2 * ((-1 - gammaR) / 2) = -1 - gammaR := by ring
    rw [h2] at hpow
    calc
      Real.sqrt _ ≤ Real.sqrt ((norm5Sq x - t) ^ (-1 - gammaR) * max 0 M3) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hT_le (Real.rpow_nonneg (le_of_lt hw) _))
      _ = Real.sqrt (max 0 M3) * (norm5Sq x - t) ^ ((-1 - gammaR) / 2) := by
        rw [mul_comm, Real.sqrt_mul (le_max_left 0 M3)]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hw)]
        congr 1; ring
      _ ≤ C * (norm5 x) ^ (-1 - gammaR) :=
        mul_le_mul hC3 hpow (Real.rpow_nonneg (le_of_lt hw) _) (le_of_lt hC_pos)
  exact ⟨hb1, hb2, hb3⟩

private lemma Uloc_terminal_and_blowup :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      (∀ x : Fin 5 → ℝ, x ≠ 0 → vecNorm (Uloc x 0) = c₀ * (norm5 x) ^ (-(1 : ℝ) / 100)) ∧
      (∀ t : ℝ, -1 ≤ t → t < 0 →
        ∃ x : Fin 5 → ℝ, norm5 x = Real.sqrt (-t) ∧
          c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ vecNorm (Uloc x t)) := by
  let S0 : ℝ := (∑ α : Fin 3, (q1Hat 1 α) ^ 2) + 1 * (∑ β : Fin 2, (q2Hat 1 β) ^ 2)
  let S1 : ℝ := (∑ α : Fin 3, (q1Hat (1 / 2) α) ^ 2) + (1 / 2) * (∑ β : Fin 2, (q2Hat (1 / 2) β) ^ 2)
  have hS0_pos : 0 < S0 := by
    have h1 : 0 ≤ ∑ α : Fin 3, (q1Hat 1 α) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : ∑ β : Fin 2, (q2Hat 1 β) ^ 2 = (1 : ℝ) / 8000 := by
      simp only [Fin.sum_univ_two, q2Hat, Q2vec, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs := rOdd_sq; nlinarith
    dsimp only [S0]; linarith
  have hS1_pos : 0 < S1 := by
    have h1 : 0 ≤ ∑ α : Fin 3, (q1Hat (1 / 2) α) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : ∑ β : Fin 2, (q2Hat (1 / 2) β) ^ 2 = (5 : ℝ) / 64000 := by
      simp only [Fin.sum_univ_two, q2Hat, Q2vec, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs := rOdd_sq; nlinarith
    dsimp only [S1]; linarith
  let c₀ : ℝ := Real.sqrt S0
  let c₁ : ℝ := 2 ^ (-gammaR / 2) * Real.sqrt S1
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr hS0_pos
  have hc₁ : 0 < c₁ := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.sqrt_pos.mpr hS1_pos)
  refine ⟨c₀, c₁, hc₀, hc₁, ?_, ?_⟩
  · intro x hx
    have hr2 : 0 < norm5Sq x := norm5Sq_pos_of_ne_zero hx
    have hw : 0 < norm5Sq x - 0 := by simpa using hr2
    unfold vecNorm
    rw [Uloc_vecNormSq hw]
    simp only [sub_zero, div_self (ne_of_gt hr2)]
    rw [Real.sqrt_mul (mul_nonneg (le_of_lt hr2) (Real.rpow_nonneg (le_of_lt hr2) _)),
      mul_comm _ (Real.sqrt S0)]
    congr 1
    unfold norm5
    have hmul : norm5Sq x * (norm5Sq x) ^ (-gammaR) = (norm5Sq x) ^ (1 - gammaR) := by
      rw [← Real.rpow_one_add' (le_of_lt hr2) (by unfold gammaR gammaQ; norm_num)]; ring_nf
    rw [hmul, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (le_of_lt hr2), ← Real.rpow_mul (le_of_lt hr2)]
    congr 1
    unfold gammaR gammaQ; norm_num
  · intro t _ ht0
    have hmt : 0 < -t := neg_pos.mpr ht0
    let x : Fin 5 → ℝ := ![Real.sqrt (-t), 0, 0, 0, 0]
    have hnormSq : norm5Sq x = -t := by
      simp [norm5Sq, x, Fin.sum_univ_five, Real.sq_sqrt (le_of_lt hmt)]
    have hnorm : norm5 x = Real.sqrt (-t) := by simp [norm5, hnormSq]
    refine ⟨x, hnorm, ?_⟩
    have hw : norm5Sq x - t = 2 * (-t) := by rw [hnormSq]; ring
    have hw_pos : 0 < norm5Sq x - t := by rw [hw]; linarith
    have hu : norm5Sq x / (norm5Sq x - t) = 1 / 2 := by
      have ht_ne : t ≠ 0 := ne_of_lt ht0
      rw [hw, hnormSq]; field_simp [ht_ne]
    unfold vecNorm
    rw [Uloc_vecNormSq hw_pos]
    rw [hu, hw, hnormSq]
    have hval : Real.sqrt ((-t) * (2 * (-t)) ^ (-gammaR) * S1) =
        c₁ * (-t) ^ (-(1 : ℝ) / 200) := by
      rw [Real.mul_rpow (le_of_lt two_pos) (le_of_lt hmt)]
      rw [Real.sqrt_mul (mul_nonneg (le_of_lt hmt)
        (mul_nonneg (Real.rpow_nonneg (le_of_lt two_pos) _) (Real.rpow_nonneg (le_of_lt hmt) _)))]
      rw [Real.sqrt_mul (le_of_lt hmt), Real.sqrt_mul (Real.rpow_nonneg (le_of_lt two_pos) _)]
      have h2r : Real.sqrt ((2 : ℝ) ^ (-gammaR)) = 2 ^ (-gammaR / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt two_pos)]; congr 1; ring
      have htr : Real.sqrt (-t) * Real.sqrt ((-t) ^ (-gammaR)) = (-t) ^ (-(1 : ℝ) / 200) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hmt),
          ← Real.rpow_add hmt]
        congr 1; unfold gammaR gammaQ; norm_num
      dsimp only [c₁]
      rw [h2r]; linear_combination Real.sqrt S1 * 2 ^ (-gammaR / 2) * htr
    exact le_of_eq hval.symm

end LocalProfileAux

/-- Packaged local 5D profile data $(U, P, G, T_{\text{corr}})$ satisfying all identities of
§§4.1–4.3, 4.5, and the tangential cutoff correction identity of Section 2. -/
theorem exists_local_profile_5d :
    ∃ (U : (Fin 5 → ℝ) → ℝ → (Fin 43 → ℝ))
      (P G : (Fin 5 → ℝ) → Mat 43 5)
      (Tcorr : (Fin 5 → ℝ) → ℝ → Mat 43 5),
      -- (1) Smoothness
      ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => U p.1 p.2)
        {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 - p.2} ∧
      ContDiff ℝ ∞ P ∧
      ContDiff ℝ ∞ G ∧
      ContDiffOn ℝ ∞ (fun p : (Fin 5 → ℝ) × ℝ => Tcorr p.1 p.2)
        {p : (Fin 5 → ℝ) × ℝ | 0 < norm5Sq p.1 ∧ 0 < norm5Sq p.1 - p.2} ∧
      -- (2) PDE flux identities (3): DU = ρ P(se), div(ρ G(se)) = 2 U_t
      (∀ x t, 0 < norm5Sq x - t →
        spatialGradAt (fun y => U y t) x = rhoVal x t • P (simVec x t)) ∧
      (∀ x t, 0 < norm5Sq x - t →
        spatialDivAt (fun y => rhoVal y t • G (simVec y t)) x =
          (2 : ℝ) • deriv (fun τ => U x τ) t) ∧
      -- (3) Tangential cutoff correction identity (Section 2): for any smooth radial χ(r),
      --     div(χ(r) * ρ G / 2 + χ'(r) * Tcorr) = χ(r) * U_t
      (∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ →
        ∀ x t, 0 < norm5Sq x → 0 < norm5Sq x - t →
          spatialDivAt (fun y =>
            (χ (norm5 y) * rhoVal y t / 2) • G (simVec y t) +
            (deriv χ (norm5 y)) • Tcorr y t) x =
          χ (norm5 x) • deriv (fun τ => U x τ) t) ∧
      -- (4) Cross contraction identity for G(se) : P(bh)
      (∀ (s b : ℝ) (e h : Fin 5 → ℝ),
        norm5Sq e = 1 → norm5Sq h = 1 →
        let z := ∑ i : Fin 5, e i * h i
        frobInner (G (s • e)) (P (b • h)) =
          M1_val s b + (z ^ 2 - 1) * N1_val s b +
          z * (M2_val s b + (z ^ 2 - 1) * N2_val s b)) ∧
      -- (5) Componentwise parity of U under x ↦ -x (odd for a < 15, even for a ≥ 15)
      (∀ x t (a : Fin 43),
        U (-x) t a = if a.1 < 15 then -(U x t a) else U x t a) ∧
      -- (6) Pointwise singular bounds on |x| ≤ 1, -1 ≤ t < 0 (and at t = 0 for x ≠ 0)
      (∃ C : ℝ, 0 < C ∧ ∀ x t, norm5Sq x ≤ 1 → -1 ≤ t → t ≤ 0 → 0 < norm5Sq x - t →
        vecNorm (U x t) ≤ C * (norm5Sq x - t) ^ ((1 - gammaR) / 2) ∧
        (0 < norm5Sq x →
          vecNorm (U x t) ≤ C * (norm5 x) ^ (1 - gammaR) ∧
          Real.sqrt (frobNormSq (spatialGradAt (fun y => U y t) x)) ≤ C * (norm5 x) ^ (-gammaR) ∧
          vecNorm (deriv (fun τ => U x τ) t) ≤ C * (norm5 x) ^ (-1 - gammaR))) ∧
      -- (7) Exact terminal trace norm at t = 0 and lower blowup bound at r = √(-t)
      (∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
        (∀ x : Fin 5 → ℝ, x ≠ 0 → vecNorm (U x 0) = c₀ * (norm5 x) ^ (-(1 : ℝ) / 100)) ∧
        (∀ t : ℝ, -1 ≤ t → t < 0 →
          ∃ x : Fin 5 → ℝ, norm5 x = Real.sqrt (-t) ∧
            c₁ * (-t) ^ (-(1 : ℝ) / 200) ≤ vecNorm (U x t))) := by
  exact ⟨LocalProfileAux.Uloc, LocalProfileAux.Ploc, LocalProfileAux.Gloc, LocalProfileAux.Tloc,
    LocalProfileAux.Uloc_smooth, LocalProfileAux.Ploc_smooth, LocalProfileAux.Gloc_smooth,
    LocalProfileAux.Tloc_smooth,
    fun _ _ hw => LocalProfileAux.Uloc_spatialGrad hw,
    fun _ _ hw => LocalProfileAux.rho_Gloc_div hw,
    fun χ hχ _ _ hr2 hw => LocalProfileAux.Tloc_cutoff_identity χ hχ hr2 hw,
    fun s b e h he hh => LocalProfileAux.Gloc_Ploc_cross s b e h he hh,
    LocalProfileAux.Uloc_parity,
    LocalProfileAux.Uloc_pointwise_bounds,
    LocalProfileAux.Uloc_terminal_and_blowup⟩

end GradientFlowBlowup5D
