-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 4.1: Exact Rational Bernstein Cone Support Certificate (§4.3)

Proves `lemma_2_cone_certificate_proved` using exact integer-scaled polynomials and
kernel-checked tensor-product Bernstein positivity on the four half-size squares
$(a, c) \in \{0, 1\}^2$ at degree $12$ for $\mathcal H$ and degree $7$ for the five
angular polynomials of $\mathcal A$.
-/

@[expose] public section

namespace GradientFlowBlowup5D

/-! ## 1. Exact integer-scaled polynomial tables -/

/-- Common positive integer denominator of $M_1, M_2, N_1, N_2, D, J, L$. -/
def scaleD : ℤ := 2055711588198912000000000

def polyD_ts : List (Nat × Nat × Int) := [
  (0, 0, 3597495279348096000000000),
  (2, 0, -13253172609118385664000000),
  (4, 0, 22963887633233132660520000),
  (6, 0, -18980207324426507782621600),
  (8, 0, 6295991160136375651520000),
  (10, 0, -239260031417760060960000)
]

def polyJ_ts : List (Nat × Nat × Int) := [
  (0, 1, 6914385926907040512000000),
  (0, 3, -6546002410301795481600000),
  (0, 5, 2162814161944075315200000),
  (1, 0, 6338786682211345152000000),
  (1, 2, -5825681069796896716800000),
  (1, 4, 1915512057883746201600000),
  (2, 1, -15195688236972397847880000),
  (2, 3, 9057259686445586380800000),
  (2, 5, -1544867258531482368000000),
  (3, 0, -18360403549395175274760000),
  (3, 2, -2081613554210218291200000),
  (3, 4, 2741702545180888934400000),
  (4, 1, 24688829520147863049932400),
  (4, 3, 19141552882355349196800000),
  (4, 5, -11638000014270500505600000),
  (5, 0, 21197820101068470691532400),
  (5, 2, -21093552536109883462080000),
  (5, 4, 2375785882481482598400000),
  (6, 1, -13573431067678488176800000),
  (6, 3, -5511605535292992906960000),
  (7, 0, -10855369205761886730400000),
  (7, 2, 15491599761335290997040000),
  (8, 1, 239260031417760060960000),
  (9, 0, 239260031417760060960000)
]

def polyL_ts : List (Nat × Nat × Int) := [
  (0, 0, 575599244695695360000000),
  (0, 2, 9871882812629541697320000),
  (0, 4, -14654579000538357152221600),
  (0, 6, 6295991160136375651520000),
  (0, 8, -239260031417760060960000),
  (1, 1, 21184408306268880924240000),
  (1, 3, -29803762209197372531643200),
  (1, 5, 12591982320272751303040000),
  (1, 7, -478520062835520121920000),
  (2, 0, 13756919465557217889000000),
  (2, 2, -30669450160732707552664800),
  (2, 4, 15798238963346162218560000),
  (2, 6, -717780094253280182880000),
  (3, 1, -53812884593579651917686400),
  (3, 3, 27577635213844315738880000),
  (3, 5, -957040125671040243840000),
  (4, 0, -23415432877710433600443200),
  (4, 2, 72156732138691389784000000),
  (4, 4, -24472300185629801316000000),
  (5, 1, 36265618226607998511360000),
  (5, 3, -19959988452084596180160000),
  (6, 0, 15414747251387397809280000),
  (6, 2, -31222459554088342055040000),
  (7, 1, -478520062835520121920000),
  (8, 0, -239260031417760060960000)
]

def polyM2d_ts : List (Nat × Nat × Int) := [
  (0, 0, 575599244695695360000000),
  (0, 2, -720321340504898764800000),
  (0, 4, 247302104060329113600000),
  (2, 0, 3164715312422777426880000),
  (2, 2, 11138873240655804672000000),
  (2, 4, -4286569803712371302400000),
  (4, 0, 3491009419079392358400000),
  (4, 2, 40235105418465232658880000),
  (4, 4, -14013785896751983104000000),
  (6, 0, -2718061861916601446400000),
  (6, 2, -21003205296628283904000000)
]

def polyN1d_ts : List (Nat × Nat × Int) := [
  (1, 1, -4004366752282780622682000),
  (1, 3, 7589602742102378277318360),
  (1, 5, -3919070757017948853888000),
  (3, 1, 15863760322535155699504500),
  (3, 3, -24103658783077183704486708),
  (3, 5, 5024680758373646401920000),
  (5, 1, -4444883587521643114900023),
  (5, 3, 4958208391712909725224000),
  (5, 5, 1676147181535377993103200),
  (7, 1, -8777412821479207015457200),
  (7, 3, 11477385646762942029400200)
]

def polyN2d_ts : List (Nat × Nat × Int) := [
  (2, 2, -842254077823326912592800),
  (2, 4, 2267554209146501030784000),
  (4, 2, -4682457071102052363744000),
  (4, 4, 9715983167781746540143200),
  (6, 2, 9135776562701049725184000),
  (6, 4, -21055713309869854613760000)
]

/-- Evaluate an integer-coefficient bivariate polynomial list on `(s, b)`. -/
def evalPoly2I (ts : List (Nat × Nat × Int)) (s b : ℝ) : ℝ :=
  (ts.map fun t => (t.2.2 : ℝ) * s ^ t.1 * b ^ t.2.1).sum

/-- Construct the corresponding `MvPolynomial (Fin 2) ℝ`, divided by `scale`. -/
noncomputable def mkMvPoly2 (scale : ℝ) (ts : List (Nat × Nat × Int)) : MvPolynomial (Fin 2) ℝ :=
  (ts.map fun t =>
    MvPolynomial.C ((t.2.2 : ℝ) / scale) *
      MvPolynomial.X (0 : Fin 2) ^ t.1 * MvPolynomial.X (1 : Fin 2) ^ t.2.1).sum

lemma eval_mkMvPoly2 (scale : ℝ) (ts : List (Nat × Nat × Int)) (s b : ℝ) :
    MvPolynomial.eval ![s, b] (mkMvPoly2 scale ts) = evalPoly2I ts s b / scale := by
  induction ts with
  | nil => simp [mkMvPoly2, evalPoly2I]
  | cons t ts ih =>
    simp only [mkMvPoly2, evalPoly2I, List.map_cons, List.sum_cons, map_add, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at ih ⊢
    rw [ih]
    ring

/-- Embed a bivariate polynomial list into `MvPolynomial (Fin 3) ℝ` (in variables 0, 1). -/
noncomputable def mkMvPoly3xy (scale : ℝ) (ts : List (Nat × Nat × Int)) : MvPolynomial (Fin 3) ℝ :=
  (ts.map fun t =>
    MvPolynomial.C ((t.2.2 : ℝ) / scale) *
      MvPolynomial.X (0 : Fin 3) ^ t.1 * MvPolynomial.X (1 : Fin 3) ^ t.2.1).sum

lemma eval_mkMvPoly3xy (scale : ℝ) (ts : List (Nat × Nat × Int)) (s b z : ℝ) :
    MvPolynomial.eval ![s, b, z] (mkMvPoly3xy scale ts) = evalPoly2I ts s b / scale := by
  induction ts with
  | nil => simp [mkMvPoly3xy, evalPoly2I]
  | cons t ts ih =>
    simp only [mkMvPoly3xy, evalPoly2I, List.map_cons, List.sum_cons, map_add, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at ih ⊢
    rw [ih]
    ring

/-- Polynomial `Jp` in Lemma 4.1. -/
noncomputable def J_mvpoly : MvPolynomial (Fin 2) ℝ := mkMvPoly2 (scaleD : ℝ) polyJ_ts

/-- Polynomial `Lp` in Lemma 4.1. -/
noncomputable def L_mvpoly : MvPolynomial (Fin 2) ℝ := mkMvPoly2 (scaleD : ℝ) polyL_ts

/-- Polynomial `Ap` in Lemma 4.1: `M2_div + (1 + z) * (N1_div + z * N2_div)`. -/
noncomputable def A_mvpoly : MvPolynomial (Fin 3) ℝ :=
  mkMvPoly3xy (scaleD : ℝ) polyM2d_ts +
    (1 + MvPolynomial.X (2 : Fin 3)) *
      (mkMvPoly3xy (scaleD : ℝ) polyN1d_ts +
        MvPolynomial.X (2 : Fin 3) * mkMvPoly3xy (scaleD : ℝ) polyN2d_ts)

/-! ## 2. Exact algebraic polynomial identities -/

lemma scaleD_pos : (0 : ℝ) < (scaleD : ℝ) := by
  unfold scaleD; norm_num

lemma D_val_eq_evalPoly2I (s b : ℝ) :
    D_val s = evalPoly2I polyD_ts s b / (scaleD : ℝ) := by
  unfold D_val M_val M1_val M2_val M_mode idxI1 idxI2 idxJ1 idxJ2
    coeffB gramCExt gramC gramU gramW gammaQ muQ b20Q b40Q b60Q b62Q
    evalPoly2I polyD_ts scaleD
  norm_num [List.map, List.sum]
  ring

lemma J_quotient_id (s b : ℝ) :
    (b - s) * MvPolynomial.eval ![s, b] J_mvpoly = D_val s - M_val s b := by
  rw [J_mvpoly, eval_mkMvPoly2]
  unfold D_val M_val M1_val M2_val M_mode idxI1 idxI2 idxJ1 idxJ2
    coeffB gramCExt gramC gramU gramW gammaQ muQ b20Q b40Q b60Q b62Q
    evalPoly2I polyJ_ts scaleD
  norm_num [List.map, List.sum]
  ring

lemma L_quotient_id (s b : ℝ) :
    (b - s) ^ 2 * MvPolynomial.eval ![s, b] L_mvpoly = D_val s + D_val b - 2 * M_val s b := by
  rw [L_mvpoly, eval_mkMvPoly2]
  unfold D_val M_val M1_val M2_val M_mode idxI1 idxI2 idxJ1 idxJ2
    coeffB gramCExt gramC gramU gramW gammaQ muQ b20Q b40Q b60Q b62Q
    evalPoly2I polyL_ts scaleD
  norm_num [List.map, List.sum]
  ring

lemma M2_div_id (s b : ℝ) :
    s * b * (evalPoly2I polyM2d_ts s b / (scaleD : ℝ)) = M2_val s b := by
  unfold M2_val M_mode idxI2 idxJ2 coeffB gramCExt gramC gramU gramW gammaQ muQ
    b20Q b40Q b60Q b62Q evalPoly2I polyM2d_ts scaleD
  norm_num [List.map, List.sum]
  ring

lemma N1_div_id (s b : ℝ) :
    s * b * (evalPoly2I polyN1d_ts s b / (scaleD : ℝ)) = N1_val s b := by
  unfold N1_val N_mode idxI1 idxJ1 coeffB gramCExt gramC gramU gramW gammaQ muQ
    b20Q b40Q b60Q b62Q evalPoly2I polyN1d_ts scaleD
  norm_num [List.map, List.sum]
  ring

lemma N2_div_id (s b : ℝ) :
    s * b * (evalPoly2I polyN2d_ts s b / (scaleD : ℝ)) = N2_val s b := by
  unfold N2_val N_mode idxI2 idxJ2 coeffB gramCExt gramC gramU gramW gammaQ muQ
    b20Q b40Q b60Q b62Q evalPoly2I polyN2d_ts scaleD
  norm_num [List.map, List.sum]
  ring

lemma A_quotient_id (s b z : ℝ) :
    s * b * MvPolynomial.eval ![s, b, z] A_mvpoly =
      M2_val s b + (1 + z) * (N1_val s b + z * N2_val s b) := by
  simp only [A_mvpoly, map_add, map_mul, map_one, MvPolynomial.eval_X,
    eval_mkMvPoly3xy]
  have hz : (![s, b, z] : Fin 3 → ℝ) 2 = z := rfl
  rw [hz, ← M2_div_id s b, ← N1_div_id s b, ← N2_div_id s b]
  ring

/-! ## 3. 1D & 2D Bernstein basis theory -/

/-- Standard degree-$d$ Bernstein basis polynomial $B_{d, i}(X) = \binom{d}{i} X^i (1 - X)^{d - i}$. -/
def bernBasis (d i : ℕ) (X : ℝ) : ℝ :=
  (Nat.choose d i : ℝ) * X ^ i * (1 - X) ^ (d - i)

lemma bernBasis_nonneg (d i : ℕ) {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1) :
    0 ≤ bernBasis d i X := by
  unfold bernBasis
  positivity

lemma sum_bernBasis (d : ℕ) (X : ℝ) :
    ∑ i ∈ Finset.range (d + 1), bernBasis d i X = 1 := by
  have h := add_pow X (1 - X) d
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  unfold bernBasis
  ring

/-- Shifted-monomial-to-Bernstein weight $W(i, m, a) = 2^{-m} \sum_{k=0}^m \binom{m}{k} a^{m-k} \frac{\binom{i}{k}}{\binom{d}{k}}$. -/
noncomputable def bernW (d i m a : ℕ) : ℝ :=
  ((1 / 2 : ℝ) ^ m) *
    ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * (a : ℝ) ^ (m - k) * ((Nat.choose i k : ℝ) / (Nat.choose d k : ℝ))

/-- Integer weight. The scaling identity uses the power, degree and divisibility hypotheses of `bernWInt_cast`. -/
def bernWInt (d lcmC maxPow i m a : ℕ) : ℤ :=
  ((2 ^ (maxPow - m) : ℕ) : ℤ) *
    ∑ k ∈ Finset.range (m + 1),
      ((Nat.choose m k * a ^ (m - k) * Nat.choose i k * (lcmC / Nat.choose d k) : ℕ) : ℤ)

lemma bernWInt_cast (d lcmC maxPow i m a : ℕ) (hm_pow : m ≤ maxPow) (hm_d : m ≤ d)
    (hlcm : ∀ k ≤ d, Nat.choose d k ∣ lcmC) :
    (bernWInt d lcmC maxPow i m a : ℝ) = ((2 ^ maxPow * lcmC : ℕ) : ℝ) * bernW d i m a := by
  unfold bernWInt bernW
  push_cast
  have hpow : (2 : ℝ) ^ maxPow * (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (maxPow - m) := by
    have hsplit : maxPow = (maxPow - m) + m := (Nat.sub_add_cancel hm_pow).symm
    conv_lhs => rw [hsplit, pow_add]
    have h2 : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ (maxPow - m) * (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m
        = (2 : ℝ) ^ (maxPow - m) * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) := by ring
      _ = (2 : ℝ) ^ (maxPow - m) := by rw [h2, mul_one]
  rw [Finset.mul_sum, ← mul_assoc ((2 : ℝ) ^ maxPow * (lcmC : ℝ)),
    show (2 : ℝ) ^ maxPow * (lcmC : ℝ) * (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (maxPow - m) * (lcmC : ℝ) by
      rw [← hpow]; ring,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk_le_m : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk_le_d : k ≤ d := le_trans hk_le_m hm_d
  have hpos_choose : (0 : ℝ) < (Nat.choose d k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk_le_d
  have hdiv_int : ((((lcmC : ℤ) / (Nat.choose d k : ℤ) : ℤ)) : ℝ) = (lcmC : ℝ) / (Nat.choose d k : ℝ) := by
    rw [eq_div_iff (ne_of_gt hpos_choose)]
    have hmul : ((lcmC : ℤ) / (Nat.choose d k : ℤ)) * (Nat.choose d k : ℤ) = (lcmC : ℤ) :=
      Int.ediv_mul_cancel (Int.ofNat_dvd.mpr (hlcm k hk_le_d))
    exact_mod_cast hmul
  rw [hdiv_int]
  ring

lemma pow_eq_sum_bernBasis (d k : ℕ) (hk : k ≤ d) (X : ℝ) :
    X ^ k = ∑ i ∈ Finset.range (d + 1),
      ((Nat.choose i k : ℝ) / (Nat.choose d k : ℝ)) * bernBasis d i X := by
  have hbin : X ^ k = X ^ k * (X + (1 - X)) ^ (d - k) := by
    rw [add_sub_cancel, one_pow, mul_one]
  rw [hbin, add_pow, Finset.mul_sum]
  have hsplit : ∑ i ∈ Finset.range (d + 1),
      ((Nat.choose i k : ℝ) / (Nat.choose d k : ℝ)) * bernBasis d i X =
      ∑ r ∈ Finset.range (d - k + 1),
      ((Nat.choose (r + k) k : ℝ) / (Nat.choose d k : ℝ)) * bernBasis d (r + k) X := by
    have hrw : d + 1 = k + (d - k + 1) := by omega
    rw [hrw, Finset.sum_range_add]
    have hzero : ∑ i ∈ Finset.range k,
        ((Nat.choose i k : ℝ) / (Nat.choose d k : ℝ)) * bernBasis d i X = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hilt : i < k := Finset.mem_range.mp hi
      simp [Nat.choose_eq_zero_of_lt hilt]
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro r _
    rw [add_comm k r]
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro r hr
  have hr_le : r ≤ d - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hrk_le : r + k ≤ d := by omega
  have hsub : d - (r + k) = d - k - r := by omega
  have hpos_dk : (0 : ℝ) < (Nat.choose d k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  -- Key identity: C(d, r+k) * C(r+k, k) = C(d, k) * C(d-k, r)
  have hch_nat : Nat.choose d (r + k) * Nat.choose (r + k) k =
      Nat.choose d k * Nat.choose (d - k) r := by
    have hsym := @Nat.choose_mul d (r + k) k (Nat.le_add_left k r)
    rw [Nat.add_sub_cancel r k] at hsym
    exact hsym
  have hch : (Nat.choose d (r + k) : ℝ) * (Nat.choose (r + k) k : ℝ) =
      (Nat.choose d k : ℝ) * (Nat.choose (d - k) r : ℝ) := by exact_mod_cast hch_nat
  unfold bernBasis
  rw [hsub, pow_add]
  have hdiv_eq : ((Nat.choose (r + k) k : ℝ) / (Nat.choose d k : ℝ)) * (Nat.choose d (r + k) : ℝ) =
      (Nat.choose (d - k) r : ℝ) := by
    rw [div_mul_eq_mul_div, mul_comm, hch, mul_div_cancel_left₀ _ (ne_of_gt hpos_dk)]
  calc
    X ^ k * (X ^ r * (1 - X) ^ (d - k - r) * (Nat.choose (d - k) r : ℝ))
        = (Nat.choose (d - k) r : ℝ) * (X ^ r * X ^ k * (1 - X) ^ (d - k - r)) := by ring
    _ = (((Nat.choose (r + k) k : ℝ) / (Nat.choose d k : ℝ)) * (Nat.choose d (r + k) : ℝ)) *
          (X ^ r * X ^ k * (1 - X) ^ (d - k - r)) := by rw [hdiv_eq]
    _ = (Nat.choose (r + k) k : ℝ) / (Nat.choose d k : ℝ) *
          ((Nat.choose d (r + k) : ℝ) * (X ^ r * X ^ k) * (1 - X) ^ (d - k - r)) := by ring

lemma shifted_pow_eq_sum_bernBasis (d m a : ℕ) (hm : m ≤ d) (X : ℝ) :
    (((a : ℝ) + X) / 2) ^ m =
      ∑ i ∈ Finset.range (d + 1), bernW d i m a * bernBasis d i X := by
  have h1 : (((a : ℝ) + X) / 2) ^ m = ((1 / 2 : ℝ) ^ m) * ((X + (a : ℝ)) ^ m) := by
    rw [div_eq_mul_inv, mul_pow, add_comm (a : ℝ) X, mul_comm]
    simp [one_div]
  rw [h1, add_pow, Finset.mul_sum]
  have h2 : ∑ k ∈ Finset.range (m + 1),
      (1 / 2 : ℝ) ^ m * (X ^ k * (a : ℝ) ^ (m - k) * (Nat.choose m k : ℝ)) =
      ∑ k ∈ Finset.range (m + 1),
      ∑ i ∈ Finset.range (d + 1),
        (1 / 2 : ℝ) ^ m * ((Nat.choose m k : ℝ) * (a : ℝ) ^ (m - k) *
          ((Nat.choose i k : ℝ) / (Nat.choose d k : ℝ))) * bernBasis d i X := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ d := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hm
    rw [pow_eq_sum_bernBasis d k hk_le X, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold bernW
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Integer at `(i, j)` for square `(a, c)`. The scaled Bernstein interpretation uses the hypotheses of `evalPoly2I_eq_sum_bernCoeffInt`. -/
def bernCoeffInt (d lcmC maxPow a c : ℕ) (ts : List (Nat × Nat × Int)) (i j : ℕ) : ℤ :=
  (ts.map fun t =>
    t.2.2 * bernWInt d lcmC maxPow i t.1 a * bernWInt d lcmC maxPow j t.2.1 c).sum

lemma evalPoly2I_eq_sum_bernCoeffInt (d lcmC maxPow a c : ℕ)
    (ts : List (Nat × Nat × Int))
    (hdeg : ∀ t ∈ ts, t.1 ≤ maxPow ∧ t.2.1 ≤ maxPow ∧ t.1 ≤ d ∧ t.2.1 ≤ d)
    (hlcm : ∀ k ≤ d, Nat.choose d k ∣ lcmC)
    (X Y : ℝ) :
    ((2 ^ maxPow * lcmC : ℕ) : ℝ) ^ 2 *
      evalPoly2I ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) =
    ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
      (bernCoeffInt d lcmC maxPow a c ts i j : ℝ) * bernBasis d i X * bernBasis d j Y := by
  set K : ℝ := ((2 ^ maxPow * lcmC : ℕ) : ℝ)
  induction ts with
  | nil =>
    simp [evalPoly2I, bernCoeffInt]
  | cons t ts ih =>
    have ht := hdeg t (List.mem_cons_self ..)
    have hts : ∀ t' ∈ ts, t'.1 ≤ maxPow ∧ t'.2.1 ≤ maxPow ∧ t'.1 ≤ d ∧ t'.2.1 ≤ d :=
      fun t' ht' => hdeg t' (List.mem_cons_of_mem _ ht')
    have ih' := ih hts
    simp only [evalPoly2I, bernCoeffInt, List.map_cons, List.sum_cons, mul_add] at ih' ⊢
    rw [ih']
    have hterm :
        K ^ 2 * ((t.2.2 : ℝ) * (((a : ℝ) + X) / 2) ^ t.1 * (((c : ℝ) + Y) / 2) ^ t.2.1) =
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
          ((t.2.2 * bernWInt d lcmC maxPow i t.1 a * bernWInt d lcmC maxPow j t.2.1 c : ℤ) : ℝ) *
            bernBasis d i X * bernBasis d j Y := by
      rw [shifted_pow_eq_sum_bernBasis d t.1 a ht.2.2.1 X,
        shifted_pow_eq_sum_bernBasis d t.2.1 c ht.2.2.2 Y]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have hw1 := bernWInt_cast d lcmC maxPow i t.1 a ht.1 ht.2.2.1 hlcm
      have hw2 := bernWInt_cast d lcmC maxPow j t.2.1 c ht.2.1 ht.2.2.2 hlcm
      push_cast
      rw [hw1, hw2]
      ring
    rw [hterm]
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]

/-! ## 4. Kernel-checked integer positivity certificates (sharded by square) -/

/-- Exact integer check for `H` on square `(a, c)` at degree 12: every `(i, j) ∈ [0..12]^2`
has positive leading entry and positive determinant. -/
def checkH_square (a c : ℕ) : Bool :=
  (List.range 13).all fun i =>
    (List.range 13).all fun j =>
      let d := bernCoeffInt 12 27720 10 a c polyD_ts i j
      let jj := bernCoeffInt 12 27720 10 a c polyJ_ts i j
      let l := bernCoeffInt 12 27720 10 a c polyL_ts i j
      (0 < d) && (0 < d * l - jj * jj)

theorem checkH_00 : checkH_square 0 0 = true := by decide
theorem checkH_01 : checkH_square 0 1 = true := by decide
theorem checkH_10 : checkH_square 1 0 = true := by decide
theorem checkH_11 : checkH_square 1 1 = true := by decide

theorem checkH_all (a c : ℕ) (ha : a = 0 ∨ a = 1) (hc : c = 0 ∨ c = 1)
    (i j : ℕ) (hi : i < 13) (hj : j < 13) :
    let d := bernCoeffInt 12 27720 10 a c polyD_ts i j
    let jj := bernCoeffInt 12 27720 10 a c polyJ_ts i j
    let l := bernCoeffInt 12 27720 10 a c polyL_ts i j
    0 < d ∧ 0 < d * l - jj * jj := by
  have hsq : checkH_square a c = true := by
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · exact checkH_00
    · exact checkH_01
    · exact checkH_10
    · exact checkH_11
  unfold checkH_square at hsq
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hsq
  exact hsq i hi j hj

/-- Integer-scaled five angular polynomials `(2 * M2d + p * N1d + q * N2d)` for
`(p, q) ∈ {(0,0), (1,-1), (2,0), (3,1), (4,4)}`. -/
def angPolyCoeff (p q : ℤ) (a c i j : ℕ) : ℤ :=
  2 * bernCoeffInt 7 105 7 a c polyM2d_ts i j +
    p * bernCoeffInt 7 105 7 a c polyN1d_ts i j +
    q * bernCoeffInt 7 105 7 a c polyN2d_ts i j

def checkA_square (a c : ℕ) : Bool :=
  ([(0, 0), (1, -1), (2, 0), (3, 1), (4, 4)] : List (ℤ × ℤ)).all fun pq =>
    (List.range 8).all fun i =>
      (List.range 8).all fun j =>
        0 < angPolyCoeff pq.1 pq.2 a c i j

theorem checkA_00 : checkA_square 0 0 = true := by decide
theorem checkA_01 : checkA_square 0 1 = true := by decide
theorem checkA_10 : checkA_square 1 0 = true := by decide
theorem checkA_11 : checkA_square 1 1 = true := by decide

theorem checkA_all (a c : ℕ) (ha : a = 0 ∨ a = 1) (hc : c = 0 ∨ c = 1)
    (pq : ℤ × ℤ) (hpq : pq ∈ ([(0, 0), (1, -1), (2, 0), (3, 1), (4, 4)] : List (ℤ × ℤ)))
    (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    0 < angPolyCoeff pq.1 pq.2 a c i j := by
  have hsq : checkA_square a c = true := by
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · exact checkA_00
    · exact checkA_01
    · exact checkA_10
    · exact checkA_11
  unfold checkA_square at hsq
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hsq
  exact hsq pq hpq i hi j hj

/-! ## 5. Positivity of $\mathcal H$ and $\mathcal A$ on $[0, 1]^2 \times [-1, 1]$ -/

private lemma lcm12_dvd : ∀ k ≤ 12, Nat.choose 12 k ∣ 27720 := by decide
private lemma lcm7_dvd : ∀ k ≤ 7, Nat.choose 7 k ∣ 105 := by decide

private lemma deg_D : ∀ t ∈ polyD_ts, t.1 ≤ 10 ∧ t.2.1 ≤ 10 ∧ t.1 ≤ 12 ∧ t.2.1 ≤ 12 := by decide
private lemma deg_J : ∀ t ∈ polyJ_ts, t.1 ≤ 10 ∧ t.2.1 ≤ 10 ∧ t.1 ≤ 12 ∧ t.2.1 ≤ 12 := by decide
private lemma deg_L : ∀ t ∈ polyL_ts, t.1 ≤ 10 ∧ t.2.1 ≤ 10 ∧ t.1 ≤ 12 ∧ t.2.1 ≤ 12 := by decide
private lemma deg_M2d : ∀ t ∈ polyM2d_ts, t.1 ≤ 7 ∧ t.2.1 ≤ 7 ∧ t.1 ≤ 7 ∧ t.2.1 ≤ 7 := by decide
private lemma deg_N1d : ∀ t ∈ polyN1d_ts, t.1 ≤ 7 ∧ t.2.1 ≤ 7 ∧ t.1 ≤ 7 ∧ t.2.1 ≤ 7 := by decide
private lemma deg_N2d : ∀ t ∈ polyN2d_ts, t.1 ≤ 7 ∧ t.2.1 ≤ 7 ∧ t.1 ≤ 7 ∧ t.2.1 ≤ 7 := by decide

private lemma split_unit_interval {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ (a : ℕ) (X : ℝ), (a = 0 ∨ a = 1) ∧ 0 ≤ X ∧ X ≤ 1 ∧ s = ((a : ℝ) + X) / 2 := by
  by_cases h : s ≤ 1 / 2
  · exact ⟨0, 2 * s, Or.inl rfl, by linarith, by linarith, by push_cast; ring⟩
  · exact ⟨1, 2 * s - 1, Or.inr rfl, by linarith, by linarith, by push_cast; ring⟩

private lemma quad_form_pos_of_pos_det {d jj l v0 v1 : ℝ} (hd : 0 < d) (hdet : 0 < d * l - jj ^ 2)
    (hv : v0 ≠ 0 ∨ v1 ≠ 0) :
    0 < d * v0 ^ 2 + 2 * jj * v0 * v1 + l * v1 ^ 2 := by
  have hid : d * (d * v0 ^ 2 + 2 * jj * v0 * v1 + l * v1 ^ 2) =
      (d * v0 + jj * v1) ^ 2 + (d * l - jj ^ 2) * v1 ^ 2 := by ring
  have hpos : 0 < (d * v0 + jj * v1) ^ 2 + (d * l - jj ^ 2) * v1 ^ 2 := by
    by_cases hv1 : v1 = 0
    · subst hv1
      have hv0 : v0 ≠ 0 := hv.resolve_right (not_not.mpr rfl)
      have hdv0 : d * v0 ≠ 0 := mul_ne_zero (ne_of_gt hd) hv0
      have hsq : 0 < (d * v0) ^ 2 := sq_pos_of_ne_zero hdv0
      simpa using hsq
    · have hv1sq : 0 < v1 ^ 2 := sq_pos_of_ne_zero hv1
      have hterm2 : 0 < (d * l - jj ^ 2) * v1 ^ 2 := mul_pos hdet hv1sq
      have hterm1 : 0 ≤ (d * v0 + jj * v1) ^ 2 := sq_nonneg _
      linarith
  nlinarith

private lemma sum_weighted_pos {n : ℕ} {w f : ℕ → ℕ → ℝ}
    (hw_nonneg : ∀ i < n, ∀ j < n, 0 ≤ w i j)
    (hw_sum : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, w i j = 1)
    (hf_pos : ∀ i < n, ∀ j < n, 0 < f i j) :
    0 < ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, w i j * f i j := by
  have hne : ∃ i ∈ Finset.range n, ∃ j ∈ Finset.range n, 0 < w i j := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, w i j = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      apply Finset.sum_eq_zero; intro j hj
      exact le_antisymm (hall i hi j hj) (hw_nonneg i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
    linarith
  obtain ⟨i₀, hi₀, j₀, hj₀, hw₀⟩ := hne
  have hterm_pos : 0 < w i₀ j₀ * f i₀ j₀ :=
    mul_pos hw₀ (hf_pos i₀ (Finset.mem_range.mp hi₀) j₀ (Finset.mem_range.mp hj₀))
  have hall_nonneg : ∀ i ∈ Finset.range n, 0 ≤ ∑ j ∈ Finset.range n, w i j * f i j := by
    intro i hi
    apply Finset.sum_nonneg; intro j hj
    exact mul_nonneg (hw_nonneg i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
      (le_of_lt (hf_pos i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)))
  have hrow_pos : 0 < ∑ j ∈ Finset.range n, w i₀ j * f i₀ j := by
    have hle : w i₀ j₀ * f i₀ j₀ ≤ ∑ j ∈ Finset.range n, w i₀ j * f i₀ j :=
      Finset.single_le_sum (fun j hj => mul_nonneg
        (hw_nonneg i₀ (Finset.mem_range.mp hi₀) j (Finset.mem_range.mp hj))
        (le_of_lt (hf_pos i₀ (Finset.mem_range.mp hi₀) j (Finset.mem_range.mp hj)))) hj₀
    linarith
  have htot : ∑ j ∈ Finset.range n, w i₀ j * f i₀ j ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, w i j * f i j :=
    Finset.single_le_sum hall_nonneg hi₀
  linarith

theorem H_pos_def_on_unit_square (s b : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    0 < D_val s ∧
    0 < D_val s * MvPolynomial.eval ![s, b] L_mvpoly - (MvPolynomial.eval ![s, b] J_mvpoly) ^ 2 ∧
    ∀ v : Fin 2 → ℝ, v ≠ 0 →
      0 < D_val s * (v 0) ^ 2 + 2 * MvPolynomial.eval ![s, b] J_mvpoly * v 0 * v 1 +
          MvPolynomial.eval ![s, b] L_mvpoly * (v 1) ^ 2 := by
  obtain ⟨a, X, ha, hX0, hX1, hs_eq⟩ := split_unit_interval hs.1 hs.2
  obtain ⟨c, Y, hc, hY0, hY1, hb_eq⟩ := split_unit_interval hb.1 hb.2
  have hq : ∀ v : Fin 2 → ℝ, v ≠ 0 →
      0 < D_val s * (v 0) ^ 2 + 2 * MvPolynomial.eval ![s, b] J_mvpoly * v 0 * v 1 +
          MvPolynomial.eval ![s, b] L_mvpoly * (v 1) ^ 2 := by
    intro v hv
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv; ext i; fin_cases i
      · exact h.1
      · exact h.2
    rw [D_val_eq_evalPoly2I s b, J_mvpoly, L_mvpoly, eval_mkMvPoly2, eval_mkMvPoly2, hs_eq, hb_eq]
    set K : ℝ := ((2 ^ 10 * 27720 : ℕ) : ℝ)
    have hK_pos : 0 < K := by positivity
    have hsc_pos : 0 < (scaleD : ℝ) := scaleD_pos
    have hscale_pos : 0 < K ^ 2 * (scaleD : ℝ) := by positivity
    suffices hbig : 0 < K ^ 2 *
        (evalPoly2I polyD_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * (v 0) ^ 2 +
         2 * evalPoly2I polyJ_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * v 0 * v 1 +
         evalPoly2I polyL_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * (v 1) ^ 2) by
      have hdiv : 0 < (K ^ 2 *
          (evalPoly2I polyD_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * (v 0) ^ 2 +
           2 * evalPoly2I polyJ_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * v 0 * v 1 +
           evalPoly2I polyL_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * (v 1) ^ 2)) /
          (K ^ 2 * (scaleD : ℝ)) := div_pos hbig hscale_pos
      have heq : (K ^ 2 *
          (evalPoly2I polyD_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * (v 0) ^ 2 +
           2 * evalPoly2I polyJ_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * v 0 * v 1 +
           evalPoly2I polyL_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * (v 1) ^ 2)) /
          (K ^ 2 * (scaleD : ℝ)) =
          evalPoly2I polyD_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) / (scaleD : ℝ) * (v 0) ^ 2 +
          2 * (evalPoly2I polyJ_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) / (scaleD : ℝ)) * v 0 * v 1 +
          evalPoly2I polyL_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) / (scaleD : ℝ) * (v 1) ^ 2 := by
        field_simp
      linarith
    have hD := evalPoly2I_eq_sum_bernCoeffInt 12 27720 10 a c polyD_ts deg_D lcm12_dvd X Y
    have hJ := evalPoly2I_eq_sum_bernCoeffInt 12 27720 10 a c polyJ_ts deg_J lcm12_dvd X Y
    have hL := evalPoly2I_eq_sum_bernCoeffInt 12 27720 10 a c polyL_ts deg_L lcm12_dvd X Y
    have hrewrite :
        K ^ 2 *
          (evalPoly2I polyD_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * (v 0) ^ 2 +
           2 * evalPoly2I polyJ_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * v 0 * v 1 +
           evalPoly2I polyL_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * (v 1) ^ 2) =
        ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          (bernBasis 12 i X * bernBasis 12 j Y) *
          ((bernCoeffInt 12 27720 10 a c polyD_ts i j : ℝ) * (v 0) ^ 2 +
           2 * (bernCoeffInt 12 27720 10 a c polyJ_ts i j : ℝ) * v 0 * v 1 +
           (bernCoeffInt 12 27720 10 a c polyL_ts i j : ℝ) * (v 1) ^ 2) := by
      have h1 : K ^ 2 *
          (evalPoly2I polyD_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * (v 0) ^ 2 +
           2 * evalPoly2I polyJ_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * v 0 * v 1 +
           evalPoly2I polyL_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) * (v 1) ^ 2) =
          (K ^ 2 * evalPoly2I polyD_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)) * (v 0) ^ 2 +
          2 * (K ^ 2 * evalPoly2I polyJ_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)) * v 0 * v 1 +
          (K ^ 2 * evalPoly2I polyL_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)) * (v 1) ^ 2 := by ring
      rw [h1, hD, hJ, hL]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hrewrite]
    apply sum_weighted_pos
    · intro i _ j _
      exact mul_nonneg (bernBasis_nonneg 12 i hX0 hX1) (bernBasis_nonneg 12 j hY0 hY1)
    · simp only [← Finset.mul_sum, sum_bernBasis, mul_one]
    · intro i hi j hj
      have hck := checkH_all a c ha hc i j hi hj
      have hd : (0 : ℝ) < (bernCoeffInt 12 27720 10 a c polyD_ts i j : ℝ) := by
        exact_mod_cast hck.1
      have hdet : (0 : ℝ) <
          (bernCoeffInt 12 27720 10 a c polyD_ts i j : ℝ) *
            (bernCoeffInt 12 27720 10 a c polyL_ts i j : ℝ) -
          (bernCoeffInt 12 27720 10 a c polyJ_ts i j : ℝ) ^ 2 := by
        have hsq' : (0 : ℤ) <
            bernCoeffInt 12 27720 10 a c polyD_ts i j *
              bernCoeffInt 12 27720 10 a c polyL_ts i j -
            bernCoeffInt 12 27720 10 a c polyJ_ts i j *
              bernCoeffInt 12 27720 10 a c polyJ_ts i j := hck.2
        have hcast : (0 : ℝ) <
            ((bernCoeffInt 12 27720 10 a c polyD_ts i j *
              bernCoeffInt 12 27720 10 a c polyL_ts i j -
              bernCoeffInt 12 27720 10 a c polyJ_ts i j *
              bernCoeffInt 12 27720 10 a c polyJ_ts i j : ℤ) : ℝ) := by exact_mod_cast hsq'
        push_cast at hcast
        linarith [sq (bernCoeffInt 12 27720 10 a c polyJ_ts i j : ℝ)]
      exact quad_form_pos_of_pos_det hd hdet hv'
  have hDpos : 0 < D_val s := by
    have h1 := hq ![1, 0] (by intro h; have := congr_fun h 0; norm_num at this)
    simpa using h1
  have hdetpos : 0 < D_val s * MvPolynomial.eval ![s, b] L_mvpoly -
      (MvPolynomial.eval ![s, b] J_mvpoly) ^ 2 := by
    have hvne : ![-MvPolynomial.eval ![s, b] J_mvpoly, D_val s] ≠ (0 : Fin 2 → ℝ) := by
      intro h
      have := congr_fun h 1
      simp at this
      linarith
    have h2 := hq ![-MvPolynomial.eval ![s, b] J_mvpoly, D_val s] hvne
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
    have hfac : D_val s * (-MvPolynomial.eval ![s, b] J_mvpoly) ^ 2 +
        2 * MvPolynomial.eval ![s, b] J_mvpoly * (-MvPolynomial.eval ![s, b] J_mvpoly) * D_val s +
        MvPolynomial.eval ![s, b] L_mvpoly * (D_val s) ^ 2 =
        D_val s * (D_val s * MvPolynomial.eval ![s, b] L_mvpoly -
          (MvPolynomial.eval ![s, b] J_mvpoly) ^ 2) := by ring
    rw [hfac] at h2
    nlinarith
  exact ⟨hDpos, hdetpos, hq⟩

private lemma ang_combo_pos (a c : ℕ) (ha : a = 0 ∨ a = 1) (hc : c = 0 ∨ c = 1)
    {X Y : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (p q : ℤ) (hpq : (p, q) ∈ ([(0, 0), (1, -1), (2, 0), (3, 1), (4, 4)] : List (ℤ × ℤ))) :
    0 < 2 * evalPoly2I polyM2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) +
        (p : ℝ) * evalPoly2I polyN1d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) +
        (q : ℝ) * evalPoly2I polyN2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) := by
  set K : ℝ := ((2 ^ 7 * 105 : ℕ) : ℝ)
  have hKpos : 0 < K ^ 2 := by positivity
  suffices hbig : 0 < K ^ 2 *
      (2 * evalPoly2I polyM2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) +
       (p : ℝ) * evalPoly2I polyN1d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) +
       (q : ℝ) * evalPoly2I polyN2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)) by
    nlinarith
  have hM := evalPoly2I_eq_sum_bernCoeffInt 7 105 7 a c polyM2d_ts deg_M2d lcm7_dvd X Y
  have hN1 := evalPoly2I_eq_sum_bernCoeffInt 7 105 7 a c polyN1d_ts deg_N1d lcm7_dvd X Y
  have hN2 := evalPoly2I_eq_sum_bernCoeffInt 7 105 7 a c polyN2d_ts deg_N2d lcm7_dvd X Y
  have hrew : K ^ 2 *
      (2 * evalPoly2I polyM2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) +
       (p : ℝ) * evalPoly2I polyN1d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) +
       (q : ℝ) * evalPoly2I polyN2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)) =
      ∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 8,
        (bernBasis 7 i X * bernBasis 7 j Y) * (angPolyCoeff p q a c i j : ℝ) := by
    have h1 : K ^ 2 *
        (2 * evalPoly2I polyM2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) +
         (p : ℝ) * evalPoly2I polyN1d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2) +
         (q : ℝ) * evalPoly2I polyN2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)) =
        2 * (K ^ 2 * evalPoly2I polyM2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)) +
        (p : ℝ) * (K ^ 2 * evalPoly2I polyN1d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)) +
        (q : ℝ) * (K ^ 2 * evalPoly2I polyN2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)) := by ring
    rw [h1, hM, hN1, hN2]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    unfold angPolyCoeff
    push_cast
    ring
  rw [hrew]
  apply sum_weighted_pos
  · intro i _ j _
    exact mul_nonneg (bernBasis_nonneg 7 i hX0 hX1) (bernBasis_nonneg 7 j hY0 hY1)
  · simp only [← Finset.mul_sum, sum_bernBasis, mul_one]
  · intro i hi j hj
    exact_mod_cast checkA_all a c ha hc (p, q) hpq i j hi hj

theorem A_pos_on_unit_cube (s b z : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    0 < MvPolynomial.eval ![s, b, z] A_mvpoly := by
  obtain ⟨a, X, ha, hX0, hX1, hs_eq⟩ := split_unit_interval hs.1 hs.2
  obtain ⟨c, Y, hc, hY0, hY1, hb_eq⟩ := split_unit_interval hb.1 hb.2
  simp only [A_mvpoly, map_add, map_mul, map_one, MvPolynomial.eval_X, eval_mkMvPoly3xy]
  have hz2 : (![s, b, z] : Fin 3 → ℝ) 2 = z := rfl
  rw [hz2, hs_eq, hb_eq]
  set m2 := evalPoly2I polyM2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)
  set n1 := evalPoly2I polyN1d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)
  set n2 := evalPoly2I polyN2d_ts (((a : ℝ) + X) / 2) (((c : ℝ) + Y) / 2)
  have hsc : (0 : ℝ) < (scaleD : ℝ) := scaleD_pos
  have hA0 : 0 < 2 * m2 := by
    have := ang_combo_pos a c ha hc hX0 hX1 hY0 hY1 0 0 (by simp)
    simpa [m2, n1, n2] using this
  have hA1 : 0 < 2 * m2 + n1 - n2 := by
    have := ang_combo_pos a c ha hc hX0 hX1 hY0 hY1 1 (-1) (by simp)
    simpa [m2, n1, n2, sub_eq_add_neg] using this
  have hA2 : 0 < 2 * m2 + 2 * n1 := by
    have := ang_combo_pos a c ha hc hX0 hX1 hY0 hY1 2 0 (by simp)
    simpa [m2, n1, n2] using this
  have hA3 : 0 < 2 * m2 + 3 * n1 + n2 := by
    have := ang_combo_pos a c ha hc hX0 hX1 hY0 hY1 3 1 (by simp)
    simpa [m2, n1, n2] using this
  have hA4 : 0 < 2 * m2 + 4 * n1 + 4 * n2 := by
    have := ang_combo_pos a c ha hc hX0 hX1 hY0 hY1 4 4 (by simp)
    simpa [m2, n1, n2] using this
  suffices hnum : 0 < 2 * (m2 + (1 + z) * (n1 + z * n2)) by
    have hdiv : 0 < (2 * (m2 + (1 + z) * (n1 + z * n2))) / (2 * (scaleD : ℝ)) :=
      div_pos hnum (by linarith)
    have heq : (2 * (m2 + (1 + z) * (n1 + z * n2))) / (2 * (scaleD : ℝ)) =
        m2 / (scaleD : ℝ) + (1 + z) * (n1 / (scaleD : ℝ) + z * (n2 / (scaleD : ℝ))) := by
      field_simp
    linarith
  by_cases hz0 : z ≤ 0
  · set t := z + 1
    have ht0 : 0 ≤ t := by linarith [hz.1]
    have ht1 : 0 ≤ 1 - t := by linarith
    have hid : 2 * (m2 + (1 + z) * (n1 + z * n2)) =
        (1 - t) ^ 2 * (2 * m2) + 2 * t * (1 - t) * (2 * m2 + n1 - n2) + t ^ 2 * (2 * m2 + 2 * n1) := by
      simp only [t]; ring
    rw [hid]
    have hsum1 : (1 - t) ^ 2 + 2 * t * (1 - t) + t ^ 2 = 1 := by ring
    have hpos_m : 0 < min (2 * m2) (min (2 * m2 + n1 - n2) (2 * m2 + 2 * n1)) :=
      lt_min hA0 (lt_min hA1 hA2)
    set μ := min (2 * m2) (min (2 * m2 + n1 - n2) (2 * m2 + 2 * n1))
    have h1 : μ ≤ 2 * m2 := min_le_left _ _
    have h2 : μ ≤ 2 * m2 + n1 - n2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h3 : μ ≤ 2 * m2 + 2 * n1 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hw1 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
    have hw2 : 0 ≤ 2 * t * (1 - t) := by positivity
    have hw3 : 0 ≤ t ^ 2 := sq_nonneg _
    nlinarith
  · set t := z
    have ht0 : 0 ≤ t := by linarith
    have ht1 : 0 ≤ 1 - t := by linarith [hz.2]
    have hid : 2 * (m2 + (1 + z) * (n1 + z * n2)) =
        (1 - t) ^ 2 * (2 * m2 + 2 * n1) + 2 * t * (1 - t) * (2 * m2 + 3 * n1 + n2) +
          t ^ 2 * (2 * m2 + 4 * n1 + 4 * n2) := by
      simp only [t]; ring
    rw [hid]
    have hsum1 : (1 - t) ^ 2 + 2 * t * (1 - t) + t ^ 2 = 1 := by ring
    have hpos_m : 0 < min (2 * m2 + 2 * n1) (min (2 * m2 + 3 * n1 + n2) (2 * m2 + 4 * n1 + 4 * n2)) :=
      lt_min hA2 (lt_min hA3 hA4)
    set μ := min (2 * m2 + 2 * n1) (min (2 * m2 + 3 * n1 + n2) (2 * m2 + 4 * n1 + 4 * n2))
    have h1 : μ ≤ 2 * m2 + 2 * n1 := min_le_left _ _
    have h2 : μ ≤ 2 * m2 + 3 * n1 + n2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h3 : μ ≤ 2 * m2 + 4 * n1 + 4 * n2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hw1 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
    have hw2 : 0 ≤ 2 * t * (1 - t) := by positivity
    have hw3 : 0 ≤ t ^ 2 := sq_nonneg _
    nlinarith

/-- **Lemma 4.1 (`\label{cone:certificate}`, §4.3) — Proved from Lean's three standard axioms.** -/
theorem lemma_2_cone_certificate_proved :
    ∃ (Jp Lp : MvPolynomial (Fin 2) ℝ) (Ap : MvPolynomial (Fin 3) ℝ),
      (∀ s b : ℝ, (b - s) * MvPolynomial.eval ![s, b] Jp = D_val s - M_val s b) ∧
      (∀ s b : ℝ, (b - s) ^ 2 * MvPolynomial.eval ![s, b] Lp =
        D_val s + D_val b - 2 * M_val s b) ∧
      (∀ s b z : ℝ, s * b * MvPolynomial.eval ![s, b, z] Ap =
        M2_val s b + (1 + z) * (N1_val s b + z * N2_val s b)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        0 < D_val s ∧
        0 < D_val s * MvPolynomial.eval ![s, b] Lp - (MvPolynomial.eval ![s, b] Jp) ^ 2 ∧
        ∀ v : Fin 2 → ℝ, v ≠ 0 →
          0 < D_val s * (v 0) ^ 2 + 2 * MvPolynomial.eval ![s, b] Jp * v 0 * v 1 +
              MvPolynomial.eval ![s, b] Lp * (v 1) ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        0 < MvPolynomial.eval ![s, b, z] Ap) :=
  ⟨J_mvpoly, L_mvpoly, A_mvpoly,
   J_quotient_id, L_quotient_id, A_quotient_id,
   fun s hs b hb => H_pos_def_on_unit_square s b hs hb,
   fun s hs b hb z hz => A_pos_on_unit_cube s b z hs hb hz⟩

end GradientFlowBlowup5D
