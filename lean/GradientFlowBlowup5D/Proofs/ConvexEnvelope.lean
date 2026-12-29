-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Convex.Basic
public import Mathlib

/-!
# Homogeneous Convex Envelope on the Unbounded Gradient Cone (§4.4)

Given polynomial fields $P, G : \mathbb{R}^5 \to \mathbb{R}^{43 \times 5}$ satisfying the
cross-contraction identity and the strict positivity of Lemma 4.1 on $[0, 1]^2 \times [-1, 1]$,
constructs the positively 2-homogeneous envelope $H(X)$ of (8) with $H - \varepsilon |\cdot|^2$
convex, $|H(X)| \le C |X|^2$, $H \in C^\infty$ on an open neighborhood $U$ of
$\{P(w) : |w| \le 1\}$, and $DH(P(w)) = G(w)$ for all $|w| \le 1$.
-/

@[expose] public section

open scoped ContDiff

namespace GradientFlowBlowup5D

/-- Euclidean squared norm on $\mathbb{R}^5$ (local alias matching `LocalProfile`). -/
def norm5Sq' (x : Fin 5 → ℝ) : ℝ := ∑ i : Fin 5, (x i) ^ 2

open Set Filter Topology

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private abbrev V := Fin 5 → ℝ
private abbrev W := Mat 43 5
private abbrev Y := ℝ × V

private lemma n5_nonneg (x : V) : 0 ≤ norm5Sq' x := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private lemma n5_continuous : Continuous norm5Sq' := by
  unfold norm5Sq'
  fun_prop

private lemma n5_coord (x : V) (i : Fin 5) : (x i)^2 ≤ norm5Sq' x := by
  unfold norm5Sq'
  exact Finset.single_le_sum
    (f := fun j : Fin 5 => (x j)^2)
    (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private lemma n5_norm_le (x : V) : ‖x‖^2 ≤ norm5Sq' x := by
  have hx : ‖x‖ ≤ Real.sqrt (norm5Sq' x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (n5_coord x i)
  nlinarith [Real.sq_sqrt (n5_nonneg x), norm_nonneg x]

private lemma n5_smul (s : ℝ) (x : V) :
    norm5Sq' (s • x) = s^2 * norm5Sq' x := by
  simp only [norm5Sq', Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma n5_zero : norm5Sq' (0 : V) = 0 := by
  simp [norm5Sq']

private lemma unit_exists : ∃ e : V, norm5Sq' e = 1 := by
  refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
  simp [norm5Sq']

private lemma polar5 (x : V) :
    ∃ s : ℝ, ∃ e : V, 0 ≤ s ∧ s^2 = norm5Sq' x ∧
      norm5Sq' e = 1 ∧ x = s • e := by
  let s := Real.sqrt (norm5Sq' x)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = norm5Sq' x := Real.sq_sqrt (n5_nonneg x)
  by_cases h : s = 0
  · obtain ⟨e, he⟩ := unit_exists
    have hx : x = 0 := by
      apply norm_eq_zero.mp
      nlinarith [n5_norm_le x, norm_nonneg x]
    exact ⟨s, e, hs, hs2, he, by rw [h, zero_smul, hx]⟩
  · refine ⟨s, s⁻¹ • x, hs, hs2, ?_, ?_⟩
    · rw [n5_smul, ← hs2]
      field_simp
    · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

private lemma polar_distance (s b : ℝ) (e h : V)
    (he : norm5Sq' e = 1) (hh : norm5Sq' h = 1) :
    norm5Sq' (s • e - b • h) =
      (s - b)^2 + 2*s*b*(1 - ∑ i : Fin 5, e i * h i) := by
  have hsum :
      norm5Sq' (s • e - b • h) =
        s^2 * norm5Sq' e + b^2 * norm5Sq' h -
          (2*s*b) * (∑ i : Fin 5, e i * h i) := by
    simp only [norm5Sq', Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, he, hh]
  ring

private lemma polar_angle (e h : V)
    (he : norm5Sq' e = 1) (hh : norm5Sq' h = 1) :
    (∑ i : Fin 5, e i * h i) ∈ Icc (-1 : ℝ) 1 := by
  have h₁ := n5_nonneg ((1 : ℝ) • e - (1 : ℝ) • h)
  have h₂ := n5_nonneg ((1 : ℝ) • e - (-1 : ℝ) • h)
  rw [polar_distance _ _ _ _ he hh] at h₁ h₂
  constructor <;> linarith

private lemma fi_comm (X Z : W) : frobInner X Z = frobInner Z X := by
  unfold frobInner
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

private lemma fi_add (X Z T : W) :
    frobInner X (Z + T) = frobInner X Z + frobInner X T := by
  simp only [frobInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma fi_sub (X Z T : W) :
    frobInner X (Z - T) = frobInner X Z - frobInner X T := by
  simp only [frobInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma fi_smul (X Z : W) (a : ℝ) :
    frobInner X (a • Z) = a * frobInner X Z := by
  simp only [frobInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma fi_sub_left (X Z T : W) :
    frobInner (X - Z) T = frobInner X T - frobInner Z T := by
  rw [fi_comm, fi_sub, fi_comm T X, fi_comm T Z]

private lemma fi_smul_left (a : ℝ) (X Z : W) :
    frobInner (a • X) Z = a * frobInner X Z := by
  rw [fi_comm, fi_smul, fi_comm]

private lemma fn_nonneg (X : W) : 0 ≤ frobNormSq X := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma fn_smul (a : ℝ) (X : W) :
    frobNormSq (a • X) = a^2 * frobNormSq X := by
  unfold frobNormSq
  rw [fi_smul_left, fi_smul]
  ring

private lemma fn_sub (X Z : W) :
    frobNormSq (X - Z) =
      frobNormSq X + frobNormSq Z - 2 * frobInner X Z := by
  unfold frobNormSq
  rw [fi_sub_left, fi_sub, fi_sub, fi_comm Z X]
  ring

private lemma fn_sub_smul (a : ℝ) (X Z : W) :
    frobNormSq (a • X - Z) =
      a^2 * frobNormSq X + frobNormSq Z - 2*a*frobInner X Z := by
  rw [fn_sub, fn_smul, fi_smul_left]
  ring

private lemma fn_pos_of_inner (X Z : W) (h : 0 < frobInner X Z) :
    0 < frobNormSq Z := by
  by_contra! hz
  have hz' : Z = 0 := by
    funext i j
    have hi :
        (∑ k : Fin 5, Z i k * Z i k) ≤ frobNormSq Z := by
      unfold frobNormSq frobInner
      exact Finset.single_le_sum
        (f := fun a : Fin 43 => ∑ k : Fin 5, Z a k * Z a k)
        (fun a _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have hj : Z i j * Z i j ≤ ∑ k : Fin 5, Z i k * Z i k :=
      Finset.single_le_sum (f := fun k : Fin 5 => Z i k * Z i k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    change Z i j = 0
    nlinarith
  rw [hz'] at h
  simp [frobInner] at h

private lemma fn_continuous : Continuous (fun X : W => frobNormSq X) := by
  unfold frobNormSq frobInner
  fun_prop

private lemma fn_smooth : ContDiff ℝ ∞ (fun X : W => frobNormSq X) := by
  unfold frobNormSq frobInner
  fun_prop

private lemma fi_single (X : W) (a : Fin 43) (j : Fin 5) :
    frobInner X (Pi.single a (Pi.single j (1 : ℝ))) = X a j := by
  unfold frobInner
  rw [Finset.sum_eq_single a]
  · simp [Pi.single_apply]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

private def Cross (P G : V → W) : Prop :=
  ∀ (s b : ℝ) (e h : V),
    norm5Sq' e = 1 → norm5Sq' h = 1 →
    let z := ∑ i : Fin 5, e i * h i
    frobInner (G (s • e)) (P (b • h)) =
      M1_val s b + (z ^ 2 - 1) * N1_val s b +
      z * (M2_val s b + (z ^ 2 - 1) * N2_val s b)

private lemma cross_diag (P G : V → W) (hc : Cross P G)
    (s : ℝ) (e : V) (he : norm5Sq' e = 1) :
    frobInner (G (s • e)) (P (s • e)) = D_val s := by
  have h := hc s s e e he he
  dsimp only at h
  have hz : (∑ i : Fin 5, e i * e i) = 1 := by
    simpa only [norm5Sq', sq] using he
  rw [hz] at h
  simpa [D_val, M_val] using h

private lemma D_continuous (P G : V → W)
    (hp : Continuous P) (hg : Continuous G) (hc : Cross P G) :
    Continuous D_val := by
  obtain ⟨e, he⟩ := unit_exists
  have heq : D_val = fun s : ℝ => frobInner (G (s • e)) (P (s • e)) := by
    funext s
    exact (cross_diag P G hc s e he).symm
  rw [heq]
  unfold frobInner
  fun_prop

private lemma eval_continuous {E : Type*} [TopologicalSpace E]
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : E → Fin n → ℝ)
    (hx : ∀ i, Continuous (fun t => x t i)) :
    Continuous (fun t => MvPolynomial.eval (x t) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hx i)

private lemma uniform_near {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (x : E) (K : Set F) (hK : IsCompact K) (q : E → F → Prop)
    (ho : IsOpen {p : E × F | q p.1 p.2})
    (h : ∀ y ∈ K, q x y) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, q z y := by
  have hsub : ({x} : Set E) ×ˢ K ⊆ {p : E × F | q p.1 p.2} := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change a = x at ha
    subst a
    exact h b hb
  obtain ⟨u,v,hu,_,hxu,hKv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK ho hsub
  filter_upwards [hu.mem_nhds (hxu (mem_singleton x))] with z hz
  intro y hy
  exact huv (show (z,y) ∈ u ×ˢ v from ⟨hz, hKv hy⟩)

private lemma extend_certificate
    (J L : ℝ → ℝ → ℝ) (A : ℝ → ℝ → ℝ → ℝ)
    (hD : Continuous D_val)
    (hJ : Continuous (fun p : ℝ × ℝ => J p.1 p.2))
    (hL : Continuous (fun p : ℝ × ℝ => L p.1 p.2))
    (hA : Continuous (fun p : ℝ × ℝ × ℝ => A p.1 p.2.1 p.2.2))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      0 < D_val s ∧ 0 < D_val s * L s b - (J s b)^2)
    (hapos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      ∀ z ∈ Icc (-1 : ℝ) 1, 0 < A s b z) :
    ∃ R c : ℝ, 1 < R ∧ R ≤ 2 ∧ 0 < c ∧
      ∀ s ∈ Icc (0 : ℝ) R, ∀ b ∈ Icc (0 : ℝ) R,
        ∀ z ∈ Icc (-1 : ℝ) 1,
        c ≤ A s b z ∧
        ∀ u y : ℝ, c * (u^2 + y^2) ≤
          D_val s * u^2 + 2 * J s b * u * y + L s b * y^2 := by
  let K : Set (ℝ × ℝ × ℝ) :=
    Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let q : ℝ → (ℝ × ℝ × ℝ) → Prop := fun t p =>
    let s := (1+t)*p.1
    let b := (1+t)*p.2.1
    0 < D_val s - t ∧
    0 < (D_val s - t) * (L s b - t) - (J s b)^2 ∧
    t < A s b p.2.2
  have ho : IsOpen {p : ℝ × (ℝ × ℝ × ℝ) | q p.1 p.2} := by
    let s : ℝ × (ℝ × ℝ × ℝ) → ℝ := fun p => (1+p.1)*p.2.1
    let b : ℝ × (ℝ × ℝ × ℝ) → ℝ := fun p => (1+p.1)*p.2.2.1
    let z : ℝ × (ℝ × ℝ × ℝ) → ℝ := fun p => p.2.2.2
    have hs : Continuous s := by unfold s; fun_prop
    have hb : Continuous b := by unfold b; fun_prop
    have hz : Continuous z := by unfold z; fun_prop
    have hj : Continuous (fun p => J (s p) (b p)) :=
      hJ.comp (hs.prodMk hb)
    have hl : Continuous (fun p => L (s p) (b p)) :=
      hL.comp (hs.prodMk hb)
    have ha : Continuous (fun p => A (s p) (b p) (z p)) :=
      hA.comp (hs.prodMk (hb.prodMk hz))
    have hd : Continuous (fun p => D_val (s p) - p.1) :=
      (hD.comp hs).sub continuous_fst
    exact (isOpen_lt continuous_const hd).inter
      ((isOpen_lt continuous_const
        ((hd.mul (hl.sub continuous_fst)).sub (hj.pow 2))).inter
        (isOpen_lt continuous_fst ha))
  have hzero : ∀ p ∈ K, q 0 p := by
    rintro ⟨s,b,z⟩ ⟨hs,hb,hz⟩
    simpa [q] using
      And.intro (hpos s hs b hb).1
        (And.intro (hpos s hs b hb).2 (hapos s hs b hb z hz))
  have hu := uniform_near 0 K hK q ho hzero
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 ∧ ∀ p ∈ K, q t p := by
    have hu' := hu.filter_mono (nhdsWithin_le_nhds :
      𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num) :
        ∀ᶠ t in 𝓝 (0 : ℝ), t < 1).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, ht, hu'] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨c,hc,hc1,hq⟩ := hev.exists
  refine ⟨1+c,c,by linarith,by linarith,hc,?_⟩
  intro s hs b hb z hz
  have hden : 0 < 1+c := by linarith
  have hs' : s/(1+c) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hden.le, (div_le_iff₀ hden).2 (by simpa using hs.2)⟩
  have hb' : b/(1+c) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hb.1 hden.le, (div_le_iff₀ hden).2 (by simpa using hb.2)⟩
  have ht := hq (s/(1+c),b/(1+c),z) ⟨hs',hb',hz⟩
  have es : (1+c)*(s/(1+c)) = s := by field_simp
  have eb : (1+c)*(b/(1+c)) = b := by field_simp
  dsimp only [q] at ht
  rw [es,eb] at ht
  obtain ⟨hd,hdet,ha⟩ := ht
  refine ⟨ha.le,?_⟩
  intro u y
  apply le_of_mul_le_mul_left _ hd
  have hsq := sq_nonneg ((D_val s - c)*u + J s b*y)
  have hdet' := mul_nonneg hdet.le (sq_nonneg y)
  nlinarith only [hsq,hdet']

private def base (R : ℝ) : Set V := {v | norm5Sq' v ≤ R^2}

private lemma base_zero (R : ℝ) : (0 : V) ∈ base R := by
  change norm5Sq' 0 ≤ R^2
  rw [n5_zero]
  exact sq_nonneg _

private lemma base_compact (R : ℝ) (hR : 0 ≤ R) : IsCompact (base R) := by
  apply (isCompact_closedBall (0 : V) R).of_isClosed_subset
  · exact isClosed_le n5_continuous continuous_const
  · intro v hv
    change norm5Sq' v ≤ R^2 at hv
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [n5_norm_le v, norm_nonneg v]

private lemma base_bound {R : ℝ} (hR : 1 < R) (hR2 : R ≤ 2)
    {v : V} (hv : v ∈ base R) : ‖v‖ ≤ 2 := by
  change norm5Sq' v ≤ R^2 at hv
  nlinarith [n5_norm_le v, norm_nonneg v]

private def diag (P B : V → W) (v : V) : ℝ := frobInner (B v) (P v)

private def gap (P B : V → W) (a : ℝ) (v w : V) : ℝ :=
  a^2 * diag P B v + diag P B w - 2*a*frobInner (B v) (P w)

private def err (a : ℝ) (v w : V) : ℝ :=
  (a-1)^2 + norm5Sq' (v-w)

private lemma err_nonneg (a : ℝ) (v w : V) : 0 ≤ err a v w :=
  add_nonneg (sq_nonneg _) (n5_nonneg _)

private lemma err_norm (a : ℝ) (v w : V) :
    ‖((a,v) : Y) - (1,w)‖^2 ≤ err a v w := by
  change (max ‖a-1‖ ‖v-w‖)^2 ≤ (a-1)^2 + norm5Sq' (v-w)
  rw [Real.norm_eq_abs]
  rcases le_total |a-1| ‖v-w‖ with h | h
  · rw [max_eq_right h]
    linarith [n5_norm_le (v-w), sq_nonneg (a-1)]
  · rw [max_eq_left h, sq_abs]
    linarith [n5_nonneg (v-w)]

private lemma gap_algebra
    (a s b z J L A F : ℝ)
    (hJ : (b-s)*J = D_val s - M_val s b)
    (hL : (b-s)^2*L = D_val s + D_val b - 2*M_val s b)
    (hA : s*b*A = M2_val s b + (1+z)*(N1_val s b + z*N2_val s b))
    (hF : F = M1_val s b + (z^2-1)*N1_val s b +
      z*(M2_val s b + (z^2-1)*N2_val s b)) :
    a^2*D_val s + D_val b - 2*a*F =
      D_val s*(a-1)^2 + 2*J*(a-1)*(b-s) + L*(b-s)^2 +
        2*a*s*b*(1-z)*A := by
  rw [hF]
  unfold M_val at hJ hL
  linear_combination -2*(a-1)*hJ - hL - 2*a*(1-z)*hA

private lemma gap_numeric (a s b z c : ℝ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hs2 : s ≤ 2) (hb2 : b ≤ 2)
    (hz : -1 ≤ z) (hz' : z ≤ 1) (hc : 0 < c) :
    (c/65) * ((a-1)^2 + ((s-b)^2 + 2*s*b*(1-z))) ≤
      c*((a-1)^2 + (b-s)^2) + 2*a*s*b*(1-z)*c := by
  have hsb : 0 ≤ s*b*(1-z) :=
    mul_nonneg (mul_nonneg hs hb) (sub_nonneg.mpr hz')
  have h₁ : 0 ≤ (a-1)^2 := sq_nonneg _
  have h₂ : 0 ≤ (b-s)^2 := sq_nonneg _
  have hmain :
      (a-1)^2 + ((s-b)^2 + 2*s*b*(1-z)) ≤
        65 * ((a-1)^2 + (b-s)^2 + 2*a*s*b*(1-z)) := by
    by_cases h : 1/2 ≤ a
    · have hm := mul_nonneg (show 0 ≤ 2*a-1 by linarith) hsb
      nlinarith only [hm,hsb,h₁,h₂]
    · have h₃ : 1/4 ≤ (a-1)^2 := by nlinarith
      have h₄ : (s-b)^2 + 2*s*b*(1-z) ≤ 16 := by
        have h₅ := mul_nonneg (mul_nonneg hs hb)
          (show 0 ≤ 1+z by linarith)
        have h₆ : (s+b)^2 ≤ 16 := by nlinarith
        nlinarith only [h₅,h₆]
      have h₇ := mul_nonneg ha hsb
      nlinarith only [h₃,h₄,h₂,h₇]
  have hm := mul_le_mul_of_nonneg_left hmain hc.le
  linarith

private lemma gap_from_certificate
    (P G : V → W) (hc : Cross P G)
    (J L : ℝ → ℝ → ℝ) (A : ℝ → ℝ → ℝ → ℝ)
    (hJ : ∀ s b, (b-s)*J s b = D_val s - M_val s b)
    (hL : ∀ s b, (b-s)^2*L s b = D_val s + D_val b - 2*M_val s b)
    (hA : ∀ s b z, s*b*A s b z =
      M2_val s b + (1+z)*(N1_val s b + z*N2_val s b))
    (R c : ℝ) (hR : 1 < R) (hR2 : R ≤ 2) (hcn : 0 < c)
    (hco : ∀ s ∈ Icc (0 : ℝ) R, ∀ b ∈ Icc (0 : ℝ) R,
      ∀ z ∈ Icc (-1 : ℝ) 1, c ≤ A s b z ∧
        ∀ u y : ℝ, c*(u^2+y^2) ≤
          D_val s*u^2 + 2*J s b*u*y + L s b*y^2) :
    ∀ a : ℝ, 0 ≤ a → ∀ v ∈ base R, ∀ w ∈ base R,
      c/65 * err a v w ≤ gap P G a v w := by
  intro a ha v hv w hw
  obtain ⟨s,e,hs,hsq,he,rfl⟩ := polar5 v
  obtain ⟨b,h,hb,hbq,hh,rfl⟩ := polar5 w
  have hsR : s ≤ R := by
    change norm5Sq' (s • e) ≤ R^2 at hv
    nlinarith
  have hbR : b ≤ R := by
    change norm5Sq' (b • h) ≤ R^2 at hw
    nlinarith
  let z := ∑ i : Fin 5, e i * h i
  have hz : z ∈ Icc (-1 : ℝ) 1 := polar_angle e h he hh
  obtain ⟨hac,hquad⟩ := hco s ⟨hs,hsR⟩ b ⟨hb,hbR⟩ z hz
  have heq := gap_algebra a s b z (J s b) (L s b) (A s b z)
    (frobInner (G (s • e)) (P (b • h)))
    (hJ s b) (hL s b) (hA s b z) (hc s b e h he hh)
  have hm : 0 ≤ 2*a*s*b*(1-z) := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hs) hb)
      (sub_nonneg.mpr hz.2)
  unfold gap diag err
  rw [cross_diag P G hc s e he, cross_diag P G hc b h hh,
    polar_distance s b e h he hh, heq]
  exact (gap_numeric a s b z c ha hs hb (hsR.trans hR2)
    (hbR.trans hR2) hz.1 hz.2 hcn).trans
      (add_le_add (hquad (a-1) (b-s)) (mul_le_mul_of_nonneg_left hac hm))

private lemma norm_matrix_coord (X : W) (i : Fin 43) (j : Fin 5) :
    |X i j| ≤ ‖X‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i)

private lemma fn_le_coord (X : W) (t : ℝ)
    (h : ∀ i j, (X i j)^2 ≤ t) : frobNormSq X ≤ 215*t := by
  calc
    frobNormSq X ≤ ∑ _i : Fin 43, ∑ _j : Fin 5, t := by
      unfold frobNormSq frobInner
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [sq] using h i j
    _ = 215*t := by
      simp
      ring

private lemma image_control
    (P : V → W) (hp : ContDiff ℝ ∞ P)
    (R : ℝ) (hR : 1 < R) (hR2 : R ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, ∀ v ∈ base R, ∀ w ∈ base R,
      frobNormSq (a • P v - P w) ≤ K * err a v w := by
  let D := Metric.closedBall (0 : V) 2
  have hD : IsCompact D := isCompact_closedBall _ _
  have h0 : (0 : V) ∈ D := Metric.mem_closedBall_self (by norm_num)
  have hd : ContDiff ℝ ∞ (fderiv ℝ P) := hp.fderiv_right (by simp)
  let f := fun v : V => ‖P v‖ + ‖fderiv ℝ P v‖ + 1
  have hf : Continuous f := (hp.continuous.norm.add hd.continuous.norm).add
    continuous_const
  obtain ⟨v₀,hv₀,hmax⟩ := hD.exists_isMaxOn ⟨0,h0⟩ hf.continuousOn
  let M := f v₀
  have hM : 0 < M := by
    dsimp [M,f]
    positivity
  have hP : ∀ v ∈ D, ‖P v‖ ≤ M := by
    intro v hv
    have h : f v ≤ M := hmax hv
    dsimp [f] at h
    linarith [norm_nonneg (fderiv ℝ P v)]
  have hP' : ∀ v ∈ D, ‖fderiv ℝ P v‖ ≤ M := by
    intro v hv
    have h : f v ≤ M := hmax hv
    dsimp [f] at h
    linarith [norm_nonneg (P v)]
  have hsub : base R ⊆ D := by
    intro v hv
    rw [show D = Metric.closedBall (0 : V) 2 from rfl,
      Metric.mem_closedBall, dist_zero_right]
    exact base_bound hR hR2 hv
  have hconv : Convex ℝ D := convex_closedBall _ _
  have hdiff : Differentiable ℝ P := hp.differentiable (by simp)
  refine ⟨430*M^2, by positivity, ?_⟩
  intro a v hv w hw
  have hlip : ‖P v - P w‖ ≤ M * ‖v-w‖ :=
    hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hdiff x) hP' (hsub hw) (hsub hv)
  have hcoord : ∀ i j,
      ((a • P v - P w) i j)^2 ≤ 2*M^2*err a v w := by
    intro i j
    have hx := (norm_matrix_coord (P v) i j).trans (hP v (hsub hv))
    have hy := (norm_matrix_coord (P v - P w) i j).trans hlip
    have hx2 : (P v i j)^2 ≤ M^2 := by
      nlinarith [sq_abs (P v i j), abs_nonneg (P v i j)]
    have hy2 : (P v i j - P w i j)^2 ≤ M^2 * norm5Sq' (v-w) := by
      have hy' : |P v i j - P w i j| ≤ M * ‖v-w‖ := hy
      calc
        _ ≤ (M * ‖v-w‖)^2 := by
          nlinarith [sq_abs (P v i j - P w i j),
            abs_nonneg (P v i j - P w i j)]
        _ = M^2 * ‖v-w‖^2 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (n5_norm_le _) (sq_nonneg _)
    have hx3 := mul_le_mul_of_nonneg_left hx2 (sq_nonneg (a-1))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    unfold err
    nlinarith only [hx3,hy2,
      sq_nonneg ((a-1)*P v i j - (P v i j-P w i j))]
  calc
    _ ≤ 215 * (2*M^2*err a v w) := fn_le_coord _ _ hcoord
    _ = _ := by ring

private def adjusted (P G : V → W) (ε : ℝ) : V → W :=
  fun v => G v - (2*ε) • P v

private lemma gap_adjusted (P G : V → W) (ε a : ℝ) (v w : V) :
    gap P (adjusted P G ε) a v w =
      gap P G a v w - 2*ε*frobNormSq (a • P v - P w) := by
  unfold gap diag adjusted
  rw [fi_sub_left, fi_sub_left, fi_sub_left,
    fi_smul_left, fi_smul_left, fi_smul_left, fn_sub_smul]
  unfold frobNormSq
  ring

private lemma choose_adjustment
    (P G : V → W) (hp : ContDiff ℝ ∞ P)
    (R d : ℝ) (hR : 1 < R) (hR2 : R ≤ 2) (hd : 0 < d)
    (hg : ∀ a : ℝ, 0 ≤ a → ∀ v ∈ base R, ∀ w ∈ base R,
      d * err a v w ≤ gap P G a v w) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ a : ℝ, 0 ≤ a → ∀ v ∈ base R, ∀ w ∈ base R,
        c * err a v w ≤ gap P (adjusted P G ε) a v w := by
  obtain ⟨K,hK,hcontrol⟩ := image_control P hp R hR hR2
  let ε := d/(4*K)
  have he : 0 < ε := by unfold ε; positivity
  have heq : 2*ε*K = d/2 := by
    unfold ε
    field_simp
    ring
  refine ⟨ε,d/2,he,by positivity,?_⟩
  intro a ha v hv w hw
  rw [gap_adjusted]
  have hm := mul_le_mul_of_nonneg_left (hcontrol a v hv w hw)
    (show 0 ≤ 2*ε by positivity)
  rw [← mul_assoc (2*ε) K, heq] at hm
  linarith only [hm,hg a ha v hv w hw]

private def cone (R : ℝ) : Set Y := Ici (0 : ℝ) ×ˢ base R

private def box (R T : ℝ) : Set Y := Icc (0 : ℝ) T ×ˢ base R

private def support (P B : V → W) (X : W) (p : Y) : ℝ :=
  p.1 * frobInner (B p.2) X - p.1^2 * diag P B p.2 / 2

private def envelope (P B : V → W) (R : ℝ) (X : W) : ℝ :=
  sSup (support P B X '' cone R)

private lemma cone_zero (R : ℝ) : ((0,0) : Y) ∈ cone R :=
  ⟨le_rfl,base_zero R⟩

private lemma support_zero (P B : V → W) (X : W) :
    support P B X (0,0) = 0 := by
  simp [support]

private lemma support_smooth (P B : V → W)
    (hp : ContDiff ℝ ∞ P) (hb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun p : W × Y => support P B p.1 p.2) := by
  unfold support diag frobInner
  fun_prop

private lemma support_center (P B : V → W) (w : V) :
    support P B (P w) (1,w) = diag P B w / 2 := by
  simp only [support,diag]
  ring

private lemma support_difference (P B : V → W) (a : ℝ) (v w : V) :
    support P B (P w) (1,w) - support P B (P w) (a,v) =
      gap P B a v w / 2 := by
  rw [support_center]
  unfold support gap
  simp only
  ring

private lemma support_affine (P B : V → W) (X Z : W) (p : Y)
    (a b : ℝ) (hab : a+b = 1) :
    support P B (a • X + b • Z) p =
      a * support P B X p + b * support P B Z p := by
  unfold support
  rw [fi_add,fi_smul,fi_smul]
  linear_combination (p.1^2 * diag P B p.2 / 2) * hab

private lemma support_scale (P B : V → W) (t : ℝ) (X : W) (p : Y) :
    support P B (t • X) (t*p.1,p.2) = t^2 * support P B X p := by
  unfold support
  simp only
  rw [fi_smul]
  ring

private lemma diagonal_lower (P B : V → W) (R c : ℝ)
    (hg : ∀ a : ℝ, 0 ≤ a → ∀ v ∈ base R, ∀ w ∈ base R,
      c * err a v w ≤ gap P B a v w) :
    ∀ v ∈ base R, c ≤ diag P B v := by
  intro v hv
  have h := hg 0 le_rfl v hv v hv
  simpa [gap,err,n5_zero] using h

private lemma support_coercive (P B : V → W) (R c : ℝ)
    (hb : Continuous B) (hR : 1 < R) (hc : 0 < c)
    (hd : ∀ v ∈ base R, c ≤ diag P B v) :
    ∃ k : ℝ, 0 < k ∧ ∀ X : W, ∀ p ∈ cone R,
      support P B X p ≤ k*frobNormSq X - c*p.1^2/4 := by
  have hK := base_compact R (by linarith)
  have hf : Continuous (fun v => frobNormSq (B v)) := fn_continuous.comp hb
  obtain ⟨v₀,hv₀,hmax⟩ :=
    hK.exists_isMaxOn ⟨0,base_zero R⟩ hf.continuousOn
  let k := (frobNormSq (B v₀)+1)/c
  have hk : 0 < k := by
    have := fn_nonneg (B v₀)
    unfold k
    positivity
  have hkc : k*c = frobNormSq (B v₀)+1 := by
    unfold k
    field_simp
  refine ⟨k,hk,?_⟩
  rintro X ⟨a,v⟩ ⟨ha,hv⟩
  have hmv : frobNormSq (B v) ≤ frobNormSq (B v₀) := hmax hv
  have hmv' : frobNormSq (B v) ≤ k*c := by linarith
  have hsq := fn_nonneg (a • B v - (2*k) • X)
  rw [fn_sub_smul,fn_smul,fi_smul] at hsq
  have h₁ := mul_le_mul_of_nonneg_left hmv' (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_left (hd v hv) (sq_nonneg a)
  unfold support
  simp only
  apply le_of_mul_le_mul_left _ hk
  nlinarith only [hsq,h₁,mul_le_mul_of_nonneg_left h₂ hk.le]

private lemma support_attainment (P B : V → W) (R c k : ℝ)
    (hp : ContDiff ℝ ∞ P) (hb : ContDiff ℝ ∞ B)
    (hR : 1 < R) (hc : 0 < c) (hk : 0 < k)
    (hbound : ∀ X : W, ∀ p ∈ cone R,
      support P B X p ≤ k*frobNormSq X - c*p.1^2/4)
    (r : ℝ) (_hr : 0 < r) :
    ∃ T : ℝ, 1 < T ∧ ∀ X : W, frobNormSq X < r →
      ∃ p ∈ box R T, IsGreatest (support P B X '' cone R) (support P B X p) := by
  obtain ⟨T,hT⟩ := exists_gt (max 1 (4*k*r/c))
  have hT1 : 1 < T := lt_of_le_of_lt (le_max_left _ _) hT
  have hT2 : 4*k*r < T*c :=
    (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hT)
  have hbox : IsCompact (box R T) :=
    isCompact_Icc.prod (base_compact R (by linarith))
  have hzero : ((0,0) : Y) ∈ box R T :=
    ⟨⟨le_rfl,by linarith⟩,base_zero R⟩
  have hsub : box R T ⊆ cone R := fun _ h => ⟨h.1.1,h.2⟩
  refine ⟨T,hT1,?_⟩
  intro X hX
  have hf : Continuous (support P B X) :=
    (support_smooth P B hp hb).continuous.comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨p,hp',hmax⟩ := hbox.exists_isMaxOn ⟨_,hzero⟩ hf.continuousOn
  have hpos : 0 ≤ support P B X p := by
    have h : support P B X (0,0) ≤ support P B X p := hmax hzero
    simpa only [support_zero] using h
  refine ⟨p,hp',⟨p,hsub hp',rfl⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  by_cases hqT : q.1 ≤ T
  · exact hmax (show q ∈ box R T from ⟨⟨hq.1,hqT⟩,hq.2⟩)
  · have hqt : T < q.1^2 := by nlinarith
    have h₁ := mul_lt_mul_of_pos_right hqt hc
    have h₂ := mul_lt_mul_of_pos_left hX hk
    have hneg : k*frobNormSq X - c*q.1^2/4 < 0 := by
      linarith only [h₁,h₂,hT2]
    exact (hbound X q hq).trans (hneg.le.trans hpos)

private lemma envelope_max (P B : V → W) (R c k : ℝ)
    (hp : ContDiff ℝ ∞ P) (hb : ContDiff ℝ ∞ B)
    (hR : 1 < R) (hc : 0 < c) (hk : 0 < k)
    (hbound : ∀ X : W, ∀ p ∈ cone R,
      support P B X p ≤ k*frobNormSq X - c*p.1^2/4) :
    ∀ X : W, IsGreatest (support P B X '' cone R) (envelope P B R X) := by
  intro X
  obtain ⟨T,_,hT⟩ := support_attainment P B R c k hp hb hR hc hk hbound
    (frobNormSq X + 1) (by linarith [fn_nonneg X])
  obtain ⟨p,_,hmax⟩ := hT X (by linarith)
  unfold envelope
  rw [hmax.csSup_eq]
  exact hmax

private lemma envelope_dominates (P B : V → W) (R : ℝ)
    (hm : ∀ X : W, IsGreatest (support P B X '' cone R) (envelope P B R X))
    (X : W) (p : Y) (hp : p ∈ cone R) :
    support P B X p ≤ envelope P B R X :=
  (hm X).2 ⟨p,hp,rfl⟩

private lemma envelope_bounds (P B : V → W) (R c k : ℝ)
    (hc : 0 < c)
    (hbound : ∀ X : W, ∀ p ∈ cone R,
      support P B X p ≤ k*frobNormSq X - c*p.1^2/4)
    (hm : ∀ X : W, IsGreatest (support P B X '' cone R) (envelope P B R X)) :
    ∀ X : W, 0 ≤ envelope P B R X ∧ envelope P B R X ≤ k*frobNormSq X := by
  intro X
  constructor
  · have h := envelope_dominates P B R hm X (0,0) (cone_zero R)
    simpa only [support_zero] using h
  · obtain ⟨p,hp,heq⟩ := (hm X).1
    rw [← heq]
    exact (hbound X p hp).trans
      (sub_le_self _ (by have := sq_nonneg p.1; positivity))

private lemma envelope_homogeneous (P B : V → W) (R : ℝ)
    (hm : ∀ X : W, IsGreatest (support P B X '' cone R) (envelope P B R X))
    (hz : envelope P B R 0 = 0) :
    ∀ t : ℝ, 0 ≤ t → ∀ X : W,
      envelope P B R (t • X) = t^2 * envelope P B R X := by
  intro t ht X
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [hz]
  apply le_antisymm
  · obtain ⟨p,hp,heq⟩ := (hm (t • X)).1
    let q : Y := (p.1/t,p.2)
    have hq : q ∈ cone R := ⟨div_nonneg hp.1 h.le,hp.2⟩
    have hscale := support_scale P B t X q
    have he : (t*q.1,q.2) = p := by
      apply Prod.ext
      · change t*(p.1/t) = p.1
        field_simp
      · rfl
    rw [he] at hscale
    rw [← heq,hscale]
    exact mul_le_mul_of_nonneg_left
      (envelope_dominates P B R hm X q hq) (sq_nonneg _)
  · obtain ⟨p,hp,heq⟩ := (hm X).1
    have hpt : (t*p.1,p.2) ∈ cone R := ⟨mul_nonneg h.le hp.1,hp.2⟩
    rw [← heq,← support_scale P B t X p]
    exact envelope_dominates P B R hm _ _ hpt

private lemma envelope_convex (P B : V → W) (R : ℝ)
    (hm : ∀ X : W, IsGreatest (support P B X '' cone R) (envelope P B R X)) :
    ConvexOn ℝ univ (envelope P B R) := by
  refine ⟨convex_univ,?_⟩
  intro X _ Z _ a b ha hb hab
  obtain ⟨p,hp,heq⟩ := (hm (a • X + b • Z)).1
  rw [← heq,support_affine P B X Z p a b hab]
  simp only [smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (envelope_dominates P B R hm X p hp) ha)
    (mul_le_mul_of_nonneg_left (envelope_dominates P B R hm Z p hp) hb)

private lemma envelope_center (P B : V → W) (R c : ℝ)
    (hc : 0 < c)
    (hg : ∀ a : ℝ, 0 ≤ a → ∀ v ∈ base R, ∀ w ∈ base R,
      c * err a v w ≤ gap P B a v w)
    (hm : ∀ X : W, IsGreatest (support P B X '' cone R) (envelope P B R X))
    (w : V) (hw : w ∈ base R) :
    envelope P B R (P w) = support P B (P w) (1,w) := by
  apply le_antisymm
  · obtain ⟨⟨a,v⟩,hp,heq⟩ := (hm (P w)).1
    rw [← heq]
    have h₁ := hg a hp.1 v hp.2 w hw
    have h₂ := mul_nonneg hc.le (err_nonneg a v w)
    linarith only [h₁,h₂,support_difference P B a v w]
  · exact envelope_dominates P B R hm _ _ ⟨by norm_num,hw⟩

private lemma cone_interior (R : ℝ) (hR : 1 < R)
    (w : V) (hw : norm5Sq' w ≤ 1) :
    cone R ∈ 𝓝 ((1,w) : Y) := by
  have ho : IsOpen {p : Y | 0 < p.1 ∧ norm5Sq' p.2 < R^2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (n5_continuous.comp continuous_snd) continuous_const)
  have hm : ((1,w) : Y) ∈ {p : Y | 0 < p.1 ∧ norm5Sq' p.2 < R^2} :=
    ⟨by norm_num,by change norm5Sq' w < R^2; nlinarith⟩
  exact mem_of_superset (ho.mem_nhds hm) fun p hp => ⟨hp.1.le,hp.2.le⟩

private lemma quantitative_max_hessian
    (f : Y → ℝ) (hf : ContDiff ℝ ∞ f) (y : Y) (c : ℝ)
    (hc : 0 < c)
    (hgap : ∀ᶠ z in 𝓝 y, c*‖z-y‖^2 ≤ f y - f z) :
    Function.Injective (fderiv ℝ (fderiv ℝ f) y) := by
  have hmax : IsLocalMax f y := by
    filter_upwards [hgap] with z hz
    change f z ≤ f y
    exact sub_nonneg.mp ((mul_nonneg hc.le (sq_nonneg _)).trans hz)
  have hzero := hmax.fderiv_eq_zero
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hdf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hdd := hdf'.differentiable (by simp)
  intro v w hvw
  by_contra hne
  let r := v-w
  have hr : 0 < ‖r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hker : fderiv ℝ (fderiv ℝ f) y r = 0 := by
    unfold r
    rw [map_sub,hvw,sub_self]
  let l : ℝ → Y := fun t => y + t • r
  let d : ℝ → ℝ := fun t => fderiv ℝ f (l t) r
  have hl0 : l 0 = y := by simp [l]
  have hl : ∀ t : ℝ, HasDerivAt l r t := by
    intro t
    simpa [l] using ((hasDerivAt_id' t).smul_const r).const_add y
  have hlc : Continuous l := by unfold l; fun_prop
  have hd0 : d 0 = 0 := by simp [d,hl0,hzero]
  have hd : HasDerivAt d 0 0 := by
    have hline : HasDerivAt (fun t => fderiv ℝ f (l t))
        (fderiv ℝ (fderiv ℝ f) (l 0) r) 0 :=
      (hdd (l 0)).hasFDerivAt.comp_hasDerivAt 0 (hl 0)
    rw [hl0,hker] at hline
    have hconst : HasDerivAt (fun _ : ℝ => r) 0 0 := by
      apply hasDerivAt_const
    simpa [d] using hline.clm_apply hconst
  let C := c*‖r‖^2
  have hC : 0 < C := by unfold C; positivity
  have hneg : -C < 0 := by linarith
  have hs : ∀ᶠ u in 𝓝[≠] (0 : ℝ), -C < slope d 0 u :=
    (hasDerivAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds hneg)
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → -C < slope d 0 u :=
    eventually_nhdsWithin_iff.mp hs
  have htend : Tendsto l (𝓝 0) (𝓝 y) := by
    simpa only [hl0] using hlc.tendsto 0
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    (hsmall.and (htend.eventually hgap))
  let t := δ/2
  have ht : 0 < t := by unfold t; positivity
  have htδ : t < δ := by unfold t; linarith
  have hmem : ∀ u ∈ Ioc (0 : ℝ) t, u ∈ Metric.ball (0 : ℝ) δ := by
    intro u hu
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hu.1]
    exact hu.2.trans_lt htδ
  have htgap : c*‖l t-y‖^2 ≤ f y - f (l t) :=
    (hsub (hmem t ⟨ht,le_rfl⟩)).2
  have hmvt : ∃ u ∈ Ioo (0 : ℝ) t,
      d u = (f (l t) - f (l 0)) / (t - 0) := by
    apply exists_hasDerivAt_eq_slope (f := fun s => f (l s)) (f' := d)
    · exact ht
    · exact (hf.continuous.comp hlc).continuousOn
    · intro s _
      exact (hdf (l s)).hasFDerivAt.comp_hasDerivAt s (hl s)
  obtain ⟨u,hu,heq⟩ := hmvt
  have hsl : -C < slope d 0 u :=
    (hsub (hmem u ⟨hu.1,hu.2.le⟩)).1 hu.1.ne'
  simp only [slope_def_field,hd0,sub_zero] at hsl
  have h₁ : -C*u < d u := (lt_div_iff₀ hu.1).mp hsl
  have h₂ : -C*t < d u :=
    (mul_lt_mul_of_neg_left hu.2 hneg).trans h₁
  rw [heq,hl0,sub_zero] at h₂
  have h₃ := (lt_div_iff₀ ht).mp h₂
  rw [show l t - y = t • r by simp [l],norm_smul,
    Real.norm_eq_abs,abs_of_pos ht] at htgap
  unfold C at h₃
  nlinarith only [h₃,htgap]

private def dualCoordinates : (Y →L[ℝ] ℝ) →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L =>
        (L (1,0),fun i : Fin 5 => L (0,Pi.single i (1 : ℝ)))
      map_add' := by
        intro L M
        rfl
      map_smul' := by
        intro a L
        rfl }

private lemma dualCoordinates_injective : Function.Injective dualCoordinates := by
  intro L M h
  have h₁ : L (1,0) = M (1,0) :=
    congrArg (fun p : Y => p.1) h
  let ι := ContinuousLinearMap.inr ℝ ℝ V
  have hi : ∀ i : Fin 5,
      L (ι (Pi.single i (1 : ℝ))) = M (ι (Pi.single i (1 : ℝ))) := by
    intro i
    exact congrArg (fun p : Y => p.2 i) h
  apply ContinuousLinearMap.ext
  rintro ⟨a,v⟩
  have hrepr : v = ∑ i : Fin 5, v i • (Pi.single i (1 : ℝ) : V) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  have hv : L (0,v) = M (0,v) := by
    change L (ι v) = M (ι v)
    rw [hrepr]
    simp only [map_sum,map_smul,hi]
  have he : ((a,v) : Y) = a • ((1,0) : Y) + ((0,v) : Y) := by
    apply Prod.ext
    · change a = a * 1 + 0
      ring
    · change v = a • (0 : V) + v
      simp
  rw [he,map_add,map_add,map_smul,map_smul,h₁,hv]

private lemma vertical_derivative (x : W) (z : Y) :
    HasFDerivAt (fun v : Y => (x,v)) (ContinuousLinearMap.inr ℝ W Y) z := by
  have h₁ : HasFDerivAt (fun _ : Y => x) (0 : Y →L[ℝ] W) z := by
    apply hasFDerivAt_const
  have h₂ : HasFDerivAt (fun v : Y => v) (ContinuousLinearMap.id ℝ Y) z := by
    apply hasFDerivAt_id
  exact h₁.prodMk h₂

private lemma injective_derivative_near
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (T : E → E) (hT : ContDiff ℝ ∞ T) (a : E)
    (hinj : Function.Injective (fderiv ℝ T a)) :
    ∀ᶠ p in 𝓝 a, Function.Injective (fderiv ℝ T p) := by
  let K := Metric.sphere (0 : E) 1
  have hK : IsCompact K := isCompact_sphere _ _
  have hd : ContDiff ℝ ∞ (fderiv ℝ T) := hT.fderiv_right (by simp)
  have hcont : Continuous (fun q : E × E => fderiv ℝ T q.1 q.2) :=
    (hd.continuous.comp continuous_fst).clm_apply continuous_snd
  have ho : IsOpen {q : E × E | 0 < ‖fderiv ℝ T q.1 q.2‖} :=
    isOpen_lt continuous_const hcont.norm
  have h₀ : ∀ v ∈ K, 0 < ‖fderiv ℝ T a v‖ := by
    intro v hv
    apply norm_pos_iff.mpr
    intro he
    have hv0 : v = 0 := hinj (by rw [he,map_zero])
    have hv1 : ‖v‖ = 1 := by
      change dist v 0 = 1 at hv
      simpa using hv
    simp [hv0] at hv1
  have hu := uniform_near a K hK
    (fun p v => 0 < ‖fderiv ℝ T p v‖) ho h₀
  filter_upwards [hu] with p hp
  intro v w hvw
  by_contra hne
  let d := v-w
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hmem : ‖d‖⁻¹ • d ∈ K := by
    change dist (‖d‖⁻¹ • d) 0 = 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
  have hzero : fderiv ℝ T p d = 0 := by
    unfold d
    rw [map_sub,hvw,sub_self]
  have h := hp _ hmem
  rw [map_smul,hzero,smul_zero,norm_zero] at h
  exact (lt_irrefl _ h)

private lemma smooth_inverse_near
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (T : E → E) (hT : ContDiff ℝ ∞ T) (a : E)
    (hinj : Function.Injective (fderiv ℝ T a)) :
    ∃ S : E → E, (∀ᶠ b in 𝓝 (T a), ContDiffAt ℝ ∞ S b) ∧
      ∀ᶠ p in 𝓝 a, S (T p) = p := by
  have hequiv : ∀ p : E, Function.Injective (fderiv ℝ T p) →
      ∃ A : E ≃L[ℝ] E, HasFDerivAt T (A : E →L[ℝ] E) p := by
    intro p hp
    let L := (fderiv ℝ T p).toLinearMap
    have hsur : Function.Surjective L := by
      rw [← LinearMap.injective_iff_surjective]
      exact hp
    exact ⟨(LinearEquiv.ofBijective L ⟨hp,hsur⟩).toContinuousLinearEquiv,
      (hT.differentiable (by simp) p).hasFDerivAt⟩
  obtain ⟨A,hA⟩ := hequiv a hinj
  have hs : HasStrictFDerivAt T (A : E →L[ℝ] E) a := by
    exact hT.contDiffAt.hasStrictFDerivAt hA
      (by simp)
  let e := HasStrictFDerivAt.toOpenPartialHomeomorph (f := T) (f' := A) hs
  have ha : a ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hta : T a ∈ e.target := e.map_source ha
  have htend : Tendsto e.symm (𝓝 (T a)) (𝓝 a) := by
    have h : Tendsto e.symm (𝓝 (T a)) (𝓝 (e.symm (e a))) :=
      e.symm.continuousAt hta
    rw [e.left_inv ha] at h
    exact h
  have hi := injective_derivative_near T hT a hinj
  refine ⟨e.symm,?_,?_⟩
  · filter_upwards [e.open_target.mem_nhds hta,htend.eventually hi] with b hb hb'
    obtain ⟨B,hB⟩ := hequiv (e.symm b) hb'
    have hd : HasFDerivAt e (B : E →L[ℝ] E) (e.symm b) := hB
    have hc : ContDiffAt ℝ ∞ e (e.symm b) := hT.contDiffAt
    exact e.contDiffAt_symm (f₀' := B) hb hd hc
  · filter_upwards [e.open_source.mem_nhds ha] with p hp
    exact e.left_inv hp

private lemma smooth_stationary_branch
    (f : W × Y → ℝ) (hf : ContDiff ℝ ∞ f) (x : W) (y : Y)
    (hstat : fderiv ℝ (fun z => f (x,z)) y = 0)
    (hess : Function.Injective
      (fderiv ℝ (fderiv ℝ (fun z => f (x,z))) y)) :
    ∃ g : W → Y,
      (∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ g u) ∧
      ∃ U ∈ 𝓝 x, ∃ V₀ ∈ 𝓝 y,
        ∀ u ∈ U, ∀ z ∈ V₀,
          fderiv ℝ (fun v => f (u,v)) z = 0 → g u = z := by
  let D : W × Y → (Y →L[ℝ] ℝ) :=
    fun p => fderiv ℝ (fun v => f (p.1,v)) p.2
  let I := ContinuousLinearMap.inr ℝ W Y
  have hD : ContDiff ℝ ∞ D := by
    have heq : D = fun p => (fderiv ℝ f p).comp I := by
      funext p
      have hd := (hf.differentiable (by simp) p).hasFDerivAt
      exact (hd.comp p.2 (vertical_derivative p.1 p.2)).fderiv
    rw [heq]
    have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact hdf.clm_comp contDiff_const
  let T : W × Y → W × Y := fun p => (p.1,dualCoordinates (D p))
  have hT : ContDiff ℝ ∞ T :=
    contDiff_fst.prodMk (dualCoordinates.contDiff.comp hD)
  let A := fderiv ℝ D (x,y)
  have hA : HasFDerivAt D A (x,y) :=
    (hD.differentiable (by simp) (x,y)).hasFDerivAt
  have hvertical :
      fderiv ℝ (fderiv ℝ (fun z => f (x,z))) y = A.comp I :=
    (hA.comp y (vertical_derivative x y)).fderiv
  have hvinj : ∀ v w : Y, A (0,v) = A (0,w) → v = w := by
    intro v w h
    apply hess
    rw [hvertical]
    exact h
  have hinj : Function.Injective (fderiv ℝ T (x,y)) := by
    let pr := ContinuousLinearMap.fst ℝ W Y
    have hpr : HasFDerivAt pr pr (x,y) := pr.hasFDerivAt
    have henc : HasFDerivAt dualCoordinates dualCoordinates (D (x,y)) :=
      dualCoordinates.hasFDerivAt
    have ht : HasFDerivAt T (pr.prod (dualCoordinates.comp A)) (x,y) :=
      hpr.prodMk (henc.comp (x,y) hA)
    rw [ht.fderiv]
    rintro ⟨u,v⟩ ⟨u',w⟩ h
    change (u,dualCoordinates (A (u,v))) =
      (u',dualCoordinates (A (u',w))) at h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    have heq := dualCoordinates_injective h
    have hcancel : ∀ z : Y, ((u,z) : W × Y) - (u,0) = (0,z) := by
      intro z
      exact Prod.ext (sub_self u) (sub_zero z)
    have hsub : A ((u,v) - (u,0)) = A ((u,w) - (u,0)) := by
      rw [map_sub,map_sub,heq]
    rw [hcancel,hcancel] at hsub
    rw [hvinj v w hsub]
  obtain ⟨S,hS,hleft⟩ := smooth_inverse_near T hT (x,y) hinj
  have hbase : T (x,y) = (x,0) := by
    change (x,dualCoordinates (fderiv ℝ (fun z => f (x,z)) y)) = (x,0)
    rw [hstat,map_zero]
  rw [hbase] at hS
  have he : ContDiff ℝ ∞ (fun u : W => (u,(0 : Y))) :=
    contDiff_id.prodMk contDiff_const
  refine ⟨fun u => (S (u,0)).2,?_,?_⟩
  · filter_upwards [(he.continuous.tendsto x).eventually hS] with u hu
    exact (hu.comp u he.contDiffAt).snd
  · obtain ⟨U,hU,V₀,hV,hsub⟩ := mem_nhds_prod_iff.mp hleft
    refine ⟨U,hU,V₀,hV,?_⟩
    intro u hu z hz hzero
    have h : S (T (u,z)) = (u,z) :=
      hsub (show (u,z) ∈ U ×ˢ V₀ from ⟨hu,hz⟩)
    have hTzero : T (u,z) = (u,0) := by
      change (u,dualCoordinates (fderiv ℝ (fun v => f (u,v)) z)) = (u,0)
      rw [hzero,map_zero]
    rw [hTzero] at h
    exact congrArg Prod.snd h

private lemma localize_maximizers
    (f : W × Y → ℝ) (hf : Continuous f)
    (x : W) (y : Y) (K : Set Y) (hK : IsCompact K)
    (hstrict : ∀ z ∈ K, z ≠ y → f (x,z) < f (x,y))
    (U : Set Y) (hU : U ∈ 𝓝 y) :
    ∀ᶠ u in 𝓝 x, ∀ z ∈ K, f (u,y) ≤ f (u,z) → z ∈ U := by
  obtain ⟨V₀,hsub,hopen,hy⟩ := mem_nhds_iff.mp hU
  have hcompact : IsCompact (K \ V₀) := hK.diff hopen
  have ho : IsOpen {p : W × Y | f (p.1,p.2) < f (p.1,y)} := by
    exact isOpen_lt hf
      (hf.comp (continuous_fst.prodMk continuous_const))
  have h₀ : ∀ z ∈ K \ V₀, f (x,z) < f (x,y) := by
    intro z hz
    exact hstrict z hz.1 (fun he => hz.2 (he.symm ▸ hy))
  have hu := uniform_near x (K \ V₀) hcompact
    (fun u z => f (u,z) < f (u,y)) ho h₀
  filter_upwards [hu] with u hu'
  intro z hz hle
  apply hsub
  by_contra hnot
  exact (hu' z ⟨hz,hnot⟩).not_ge hle

private lemma smooth_maximum
    (f : W × Y → ℝ) (hf : ContDiff ℝ ∞ f)
    (F : W → ℝ) (S K : Set Y)
    (hK : IsCompact K) (hKS : K ⊆ S)
    (x : W) (y : Y) (hy : S ∈ 𝓝 y)
    (hdom : ∀ u : W, ∀ z ∈ S, f (u,z) ≤ F u)
    (hatt : ∀ᶠ u in 𝓝 x, ∃ z ∈ K, f (u,z) = F u)
    (c : ℝ) (hc : 0 < c)
    (hgap : ∀ z ∈ S, c*‖z-y‖^2 ≤ f (x,y) - f (x,z)) :
    ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ F u := by
  have hyS : y ∈ S := mem_of_mem_nhds hy
  have hfy : ContDiff ℝ ∞ (fun z => f (x,z)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hlocal : IsLocalMax (fun z => f (x,z)) y := by
    filter_upwards [hy] with z hz
    have h := hgap z hz
    have hn := mul_nonneg hc.le (sq_nonneg ‖z-y‖)
    change f (x,z) ≤ f (x,y)
    linarith
  have hstat : fderiv ℝ (fun z => f (x,z)) y = 0 :=
    hlocal.fderiv_eq_zero
  have hhess := quantitative_max_hessian (fun z => f (x,z)) hfy y c hc
    (by filter_upwards [hy] with z hz; exact hgap z hz)
  obtain ⟨g,hg,U,hU,V₀,hV,hbranch⟩ :=
    smooth_stationary_branch f hf x y hstat hhess
  have hstrict : ∀ z ∈ K, z ≠ y → f (x,z) < f (x,y) := by
    intro z hz hne
    have hn : 0 < ‖z-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hp : 0 < c*‖z-y‖^2 := by positivity
    linarith only [hp,hgap z (hKS hz)]
  have hneigh : V₀ ∩ interior S ∈ 𝓝 y :=
    inter_mem hV (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hy))
  have hloc := localize_maximizers f hf.continuous x y K hK hstrict
    (V₀ ∩ interior S) hneigh
  have heq : ∀ᶠ u in 𝓝 x, F u = f (u,g u) := by
    filter_upwards [hU,hatt,hloc] with u hu huatt huloc
    obtain ⟨z,hz,hzF⟩ := huatt
    have hcmp : f (u,y) ≤ f (u,z) := by
      rw [hzF]
      exact hdom u y hyS
    have hzin := huloc z hz hcmp
    have hmax : IsLocalMax (fun v => f (u,v)) z := by
      have hs : S ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hzin.2
      filter_upwards [hs] with v hv
      change f (u,v) ≤ f (u,z)
      rw [hzF]
      exact hdom u v hv
    have hgz := hbranch u hu z hzin.1 hmax.fderiv_eq_zero
    rw [hgz,hzF]
  obtain ⟨O,hO,hopen,hx⟩ := mem_nhds_iff.mp heq
  filter_upwards [hopen.mem_nhds hx,hg] with u hu hgu
  have hcomp : ContDiffAt ℝ ∞ (fun v => f (v,g v)) u :=
    hf.contDiffAt.comp u (contDiffAt_id.prodMk hgu)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hu] with v hv
  exact hO hv

private lemma envelope_smooth_near (P B : V → W) (R c k : ℝ)
    (hp : ContDiff ℝ ∞ P) (hb : ContDiff ℝ ∞ B)
    (hR : 1 < R) (hc : 0 < c) (hk : 0 < k)
    (hg : ∀ a : ℝ, 0 ≤ a → ∀ v ∈ base R, ∀ w ∈ base R,
      c * err a v w ≤ gap P B a v w)
    (hbound : ∀ X : W, ∀ p ∈ cone R,
      support P B X p ≤ k*frobNormSq X - c*p.1^2/4)
    (hm : ∀ X : W, IsGreatest (support P B X '' cone R) (envelope P B R X))
    (w : V) (hw : norm5Sq' w ≤ 1) :
    ∀ᶠ X in 𝓝 (P w), ContDiffAt ℝ ∞ (envelope P B R) X := by
  have hwR : w ∈ base R := by
    change norm5Sq' w ≤ R^2
    nlinarith
  let r := frobNormSq (P w) + 1
  have hr : 0 < r := by unfold r; linarith [fn_nonneg (P w)]
  obtain ⟨T,hT,hatt⟩ := support_attainment P B R c k hp hb hR hc hk hbound r hr
  have hK : IsCompact (box R T) :=
    isCompact_Icc.prod (base_compact R (by linarith))
  have hKS : box R T ⊆ cone R := fun _ h => ⟨h.1.1,h.2⟩
  have hev : ∀ᶠ X in 𝓝 (P w), frobNormSq X < r :=
    (isOpen_lt fn_continuous continuous_const).mem_nhds
      (show frobNormSq (P w) < r by unfold r; linarith)
  have hmax : ∀ᶠ X in 𝓝 (P w),
      ∃ p ∈ box R T, support P B X p = envelope P B R X := by
    filter_upwards [hev] with X hX
    obtain ⟨p,hp',hgreat⟩ := hatt X hX
    exact ⟨p,hp',hgreat.csSup_eq.symm⟩
  apply smooth_maximum
    (fun p : W × Y => support P B p.1 p.2)
    (support_smooth P B hp hb) (envelope P B R)
    (cone R) (box R T) hK hKS (P w) (1,w)
    (cone_interior R hR w hw)
    (envelope_dominates P B R hm) hmax (c/2) (by positivity)
  rintro ⟨a,v⟩ ⟨ha,hv⟩
  change c/2 * ‖((a,v) : Y)-(1,w)‖^2 ≤
    support P B (P w) (1,w) - support P B (P w) (a,v)
  rw [support_difference]
  have h₁ := hg a ha v hv w hwR
  have h₂ := mul_le_mul_of_nonneg_left (err_norm a v w) hc.le
  linarith

private def density (P B : V → W) (R ε : ℝ) (X : W) : ℝ :=
  ε*frobNormSq X + envelope P B R X

private lemma density_tangent (P G : V → W) (R ε : ℝ)
    (he : 0 < ε)
    (hm : ∀ X : W, IsGreatest
      (support P (adjusted P G ε) X '' cone R)
      (envelope P (adjusted P G ε) R X))
    (w : V) (hw : w ∈ base R) (X : W) :
    frobInner (G w) X - diag P G w / 2 ≤
      density P (adjusted P G ε) R ε X := by
  have h := envelope_dominates P (adjusted P G ε) R hm X (1,w)
    ⟨by norm_num,hw⟩
  have hsq := mul_nonneg he.le (fn_nonneg (X-P w))
  rw [fn_sub,fi_comm X (P w)] at hsq
  unfold density
  have heq :
      ε*frobNormSq X + support P (adjusted P G ε) X (1,w) =
        frobInner (G w) X - diag P G w / 2 +
          ε*(frobNormSq X + frobNormSq (P w) - 2*frobInner (P w) X) := by
    unfold support adjusted diag
    simp only
    rw [fi_sub_left,fi_sub_left,fi_smul_left,fi_smul_left]
    unfold frobNormSq
    ring
  linarith only [h,hsq,heq]

private lemma density_center (P G : V → W) (R ε c : ℝ)
    (hc : 0 < c)
    (hg : ∀ a : ℝ, 0 ≤ a → ∀ v ∈ base R, ∀ w ∈ base R,
      c * err a v w ≤ gap P (adjusted P G ε) a v w)
    (hm : ∀ X : W, IsGreatest
      (support P (adjusted P G ε) X '' cone R)
      (envelope P (adjusted P G ε) R X))
    (w : V) (hw : w ∈ base R) :
    density P (adjusted P G ε) R ε (P w) = diag P G w / 2 := by
  unfold density
  rw [envelope_center P (adjusted P G ε) R c hc hg hm w hw,
    support_center]
  unfold diag adjusted
  rw [fi_sub_left,fi_smul_left]
  unfold frobNormSq
  ring

private lemma flux_of_tangent (H : W → ℝ) (X Z : W)
    (hd : DifferentiableAt ℝ H X)
    (h : ∀ T : W, frobInner Z T - frobInner Z X ≤ H T - H X) :
    fluxOf H X = Z := by
  funext a j
  let E : W := Pi.single a (Pi.single j (1 : ℝ))
  let f : ℝ → ℝ := fun t => H (X + t • E) - t*frobInner Z E
  have hmin : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have ht := h (X+t • E)
    rw [fi_add,fi_smul] at ht
    change f 0 ≤ f t
    simp only [f,zero_smul,add_zero,zero_mul,sub_zero]
    linarith
  have hline : HasDerivAt (fun t : ℝ => X+t • E) E 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const E).const_add X
  have hd' : HasFDerivAt H (fderiv ℝ H X) (X+(0 : ℝ) • E) := by
    simpa using hd.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => H (X+t • E))
      (fderiv ℝ H X E) 0 :=
    hd'.comp_hasDerivAt 0 hline
  have hlin : HasDerivAt (fun t : ℝ => t*frobInner Z E)
      (frobInner Z E) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (frobInner Z E)
  have hder : HasDerivAt f (fderiv ℝ H X E - frobInner Z E) 0 :=
    hcomp.sub hlin
  have heq := hmin.hasDerivAt_eq_zero hder
  change fderiv ℝ H X E = Z a j
  rw [sub_eq_zero.mp heq]
  exact fi_single Z a j

private lemma assemble_envelope
    (P G : V → W)
    (hp : ContDiff ℝ ∞ P) (hG : ContDiff ℝ ∞ G)
    (R ε c : ℝ) (hR : 1 < R) (he : 0 < ε) (hc : 0 < c)
    (hg : ∀ a : ℝ, 0 ≤ a → ∀ v ∈ base R, ∀ w ∈ base R,
      c * err a v w ≤ gap P (adjusted P G ε) a v w) :
    ∃ (H : W → ℝ) (ε C : ℝ) (U : Set W),
      0 < ε ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ X : W, H (t • X) = t ^ 2 * H X) ∧
      ConvexOn ℝ univ (fun X : W => H X - ε * frobNormSq X) ∧
      (∀ X : W, |H X| ≤ C * frobNormSq X) ∧
      IsOpen U ∧
      (∀ w : V, norm5Sq' w ≤ 1 → P w ∈ U ∧ 0 < frobNormSq (P w)) ∧
      ContDiffOn ℝ ∞ H U ∧
      (∀ w : V, norm5Sq' w ≤ 1 → fluxOf H (P w) = G w) := by
  let B := adjusted P G ε
  have hb : ContDiff ℝ ∞ B := by
    unfold B adjusted
    fun_prop
  have hd : ∀ v ∈ base R, c ≤ diag P B v :=
    diagonal_lower P B R c hg
  obtain ⟨k,hk,hbound⟩ :=
    support_coercive P B R c hb.continuous hR hc hd
  have hm := envelope_max P B R c k hp hb hR hc hk hbound
  have hbounds := envelope_bounds P B R c k hc hbound hm
  have hz : envelope P B R 0 = 0 := by
    obtain ⟨h₁,h₂⟩ := hbounds 0
    have hzero : frobNormSq (0 : W) = 0 := by
      simp [frobNormSq,frobInner]
    rw [hzero,mul_zero] at h₂
    exact le_antisymm h₂ h₁
  have hhom := envelope_homogeneous P B R hm hz
  let H := density P B R ε
  let U := interior {X : W | ContDiffAt ℝ ∞ H X}
  have hin : ∀ w : V, norm5Sq' w ≤ 1 → w ∈ base R := by
    intro w hw
    change norm5Sq' w ≤ R^2
    nlinarith
  have hU : ∀ w : V, norm5Sq' w ≤ 1 → P w ∈ U := by
    intro w hw
    apply mem_interior_iff_mem_nhds.mpr
    have hev := envelope_smooth_near P B R c k hp hb hR hc hk hg hbound hm w hw
    filter_upwards [hev] with X hX
    change ContDiffAt ℝ ∞ (fun T => ε*frobNormSq T + envelope P B R T) X
    exact (contDiffAt_const.mul fn_smooth.contDiffAt).add hX
  have hUsmooth : ∀ X ∈ U, ContDiffAt ℝ ∞ H X := by
    intro X hX
    exact interior_subset hX
  refine ⟨H,ε,ε+k,U,he,?_,?_,?_,isOpen_interior,?_,?_,?_⟩
  · intro t ht X
    unfold H density
    rw [fn_smul,hhom t ht]
    ring
  · have heq : (fun X : W => H X - ε*frobNormSq X) = envelope P B R := by
      funext X
      unfold H density
      ring
    rw [heq]
    exact envelope_convex P B R hm
  · intro X
    obtain ⟨h₁,h₂⟩ := hbounds X
    have hpos : 0 ≤ H X := add_nonneg (mul_nonneg he.le (fn_nonneg X)) h₁
    rw [abs_of_nonneg hpos]
    unfold H density
    linarith
  · intro w hw
    refine ⟨hU w hw,?_⟩
    exact fn_pos_of_inner (B w) (P w) (hc.trans_le (hd w (hin w hw)))
  · intro X hX
    exact (hUsmooth X hX).contDiffWithinAt
  · intro w hw
    apply flux_of_tangent H (P w) (G w)
    · exact (hUsmooth _ (hU w hw)).differentiableAt (by simp)
    · intro T
      have h₁ := density_tangent P G R ε he hm w (hin w hw) T
      have h₂ := density_center P G R ε c hc hg hm w (hin w hw)
      change frobInner (G w) T - frobInner (G w) (P w) ≤
        density P (adjusted P G ε) R ε T -
          density P (adjusted P G ε) R ε (P w)
      unfold diag at h₁ h₂
      linarith

/-- Existence of the positively 2-homogeneous convex envelope $H$ realizing $DH(P(w)) = G(w)$
smoothly near the compact cone base $\{P(w) : |w| \le 1\}$ (§4.4). -/
theorem exists_convex_envelope
    (P G : (Fin 5 → ℝ) → Mat 43 5)
    (hP_smooth : ContDiff ℝ ∞ P)
    (hG_smooth : ContDiff ℝ ∞ G)
    (h_cross : ∀ (s b : ℝ) (e h : Fin 5 → ℝ),
      norm5Sq' e = 1 → norm5Sq' h = 1 →
      let z := ∑ i : Fin 5, e i * h i
      frobInner (G (s • e)) (P (b • h)) =
        M1_val s b + (z ^ 2 - 1) * N1_val s b +
        z * (M2_val s b + (z ^ 2 - 1) * N2_val s b))
    (h_cert : ∃ (Jp Lp : MvPolynomial (Fin 2) ℝ) (Ap : MvPolynomial (Fin 3) ℝ),
      (∀ s b : ℝ, (b - s) * MvPolynomial.eval ![s, b] Jp = D_val s - M_val s b) ∧
      (∀ s b : ℝ, (b - s) ^ 2 * MvPolynomial.eval ![s, b] Lp =
        D_val s + D_val b - 2 * M_val s b) ∧
      (∀ s b z : ℝ, s * b * MvPolynomial.eval ![s, b, z] Ap =
        M2_val s b + (1 + z) * (N1_val s b + z * N2_val s b)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        0 < D_val s ∧
        0 < D_val s * MvPolynomial.eval ![s, b] Lp - (MvPolynomial.eval ![s, b] Jp) ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        0 < MvPolynomial.eval ![s, b, z] Ap)) :
    ∃ (H : Mat 43 5 → ℝ) (ε C : ℝ) (U : Set (Mat 43 5)),
      0 < ε ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ X : Mat 43 5, H (t • X) = t ^ 2 * H X) ∧
      ConvexOn ℝ Set.univ (fun X : Mat 43 5 => H X - ε * frobNormSq X) ∧
      (∀ X : Mat 43 5, |H X| ≤ C * frobNormSq X) ∧
      IsOpen U ∧
      (∀ w : Fin 5 → ℝ, norm5Sq' w ≤ 1 → P w ∈ U ∧ 0 < frobNormSq (P w)) ∧
      ContDiffOn ℝ ∞ H U ∧
      (∀ w : Fin 5 → ℝ, norm5Sq' w ≤ 1 → fluxOf H (P w) = G w) := by
  obtain ⟨Jp,Lp,Ap,hJ,hL,hA,hpos,hapos⟩ := h_cert
  let J := fun s b : ℝ => MvPolynomial.eval ![s,b] Jp
  let L := fun s b : ℝ => MvPolynomial.eval ![s,b] Lp
  let A := fun s b z : ℝ => MvPolynomial.eval ![s,b,z] Ap
  have hc : Cross P G := h_cross
  have hD := D_continuous P G hP_smooth.continuous hG_smooth.continuous hc
  have hj : Continuous (fun p : ℝ × ℝ => J p.1 p.2) := by
    apply eval_continuous Jp (fun p : ℝ × ℝ => ![p.1,p.2])
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hl : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := by
    apply eval_continuous Lp (fun p : ℝ × ℝ => ![p.1,p.2])
    intro i
    fin_cases i <;> simp <;> fun_prop
  have ha : Continuous (fun p : ℝ × ℝ × ℝ => A p.1 p.2.1 p.2.2) := by
    apply eval_continuous Ap (fun p : ℝ × ℝ × ℝ => ![p.1,p.2.1,p.2.2])
    intro i
    fin_cases i <;> simp <;> fun_prop
  obtain ⟨R,d,hR,hR2,hd,hco⟩ :=
    extend_certificate J L A hD hj hl ha hpos hapos
  have hgap := gap_from_certificate P G hc J L A hJ hL hA R d hR hR2 hd hco
  obtain ⟨ε,c,he,hc',hg⟩ :=
    choose_adjustment P G hP_smooth R (d/65) hR hR2 (by positivity) hgap
  exact assemble_envelope P G hP_smooth hG_smooth R ε c hR he hc' hg

end

end GradientFlowBlowup5D
