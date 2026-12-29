-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.MetricSpace.Sequences
import Mathlib

/-!
# Weak Sequential Compactness in Countable-Basis Real Hilbert Spaces

Elementary weak sequential compactness (via Cantor diagonalization on a countable orthonormal
basis `HilbertBasis ι ℝ E`) and weak lower semicontinuity of the squared norm, with zero
custom axioms and no abstract weak-topology machinery.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace GradientFlowBlowup5D

namespace WeakCompactness

section SingleSpace

variable {ι : Type*} [Countable ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [Countable ι] [CompleteSpace E] in
/-- Given a bounded sequence `x : ℕ → E` and a countable orthonormal basis `b`, construct
a nested sequence of strictly monotone index extractions `σ : ℕ → ℕ → ℕ` such that along
`σ j`, the inner products with the `j`-th basis vector converge. -/
private lemma exists_nested_subseq (b : HilbertBasis ι ℝ E)
    (e : ℕ → ι) (x : ℕ → E) (M : ℝ) (hbd : ∀ k, ‖x k‖ ≤ M) :
    ∃ σ : ℕ → ℕ → ℕ,
      (∀ j, StrictMono (σ j)) ∧
      (∀ j, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ σ (j + 1) = σ j ∘ ψ) ∧
      (∀ j, ∃ L : ℝ, Tendsto (fun k => ⟪x (σ j k), b (e j)⟫_ℝ) atTop (nhds L)) := by
  have step : ∀ (j : ℕ) (τ : ℕ → ℕ),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ L : ℝ, Tendsto (fun k => ⟪x (τ (ψ k)), b (e j)⟫_ℝ) atTop (nhds L) := by
    intro j τ
    have hmem : ∀ k, ⟪x (τ k), b (e j)⟫_ℝ ∈ Set.Icc (-M) M := fun k => by
      have h1 : |⟪x (τ k), b (e j)⟫_ℝ| ≤ M := by
        calc |⟪x (τ k), b (e j)⟫_ℝ|
            ≤ ‖x (τ k)‖ * ‖b (e j)‖ := abs_real_inner_le_norm _ _
          _ ≤ M * 1 := by
              rw [b.orthonormal.1 (e j)]
              exact mul_le_mul_of_nonneg_right (hbd (τ k)) zero_le_one
          _ = M := mul_one M
      exact abs_le.mp h1
    obtain ⟨L, _, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨ψ, hψ, L, hlim⟩
  let build : ℕ → { τ : ℕ → ℕ // StrictMono τ } :=
    Nat.rec
      ⟨Classical.choose (step 0 id), (Classical.choose_spec (step 0 id)).1⟩
      (fun j prev =>
        ⟨prev.1 ∘ Classical.choose (step (j + 1) prev.1),
          prev.2.comp (Classical.choose_spec (step (j + 1) prev.1)).1⟩)
  refine ⟨fun j => (build j).1, fun j => (build j).2, ?_, ?_⟩
  · intro j
    exact ⟨Classical.choose (step (j + 1) (build j).1),
      (Classical.choose_spec (step (j + 1) (build j).1)).1, rfl⟩
  · intro j
    cases j with
    | zero =>
        exact (Classical.choose_spec (step 0 id)).2
    | succ j =>
        exact (Classical.choose_spec (step (j + 1) (build j).1)).2

/-- Diagonal extraction from nested strictly monotone subsequences is strictly monotone
and eventually a subsequence of every row. -/
private lemma nested_diag_properties {σ : ℕ → ℕ → ℕ}
    (hmono : ∀ j, StrictMono (σ j))
    (hsub : ∀ j, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ σ (j + 1) = σ j ∘ ψ) :
    StrictMono (fun k => σ k k) ∧
    ∀ j, ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ k, σ (j + k) (j + k) = σ j (τ k) := by
  have hchain : ∀ j d, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ σ (j + d) = σ j ∘ ψ := by
    intro j d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih
      obtain ⟨ψ₂, hψ₂, heq₂⟩ := hsub (j + d)
      refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ?_⟩
      rw [show j + (d + 1) = (j + d) + 1 by omega, heq₂, heq₁]
      rfl
  have hdiag_step : ∀ k, σ k k < σ (k + 1) (k + 1) := by
    intro k
    obtain ⟨ψ, hψ, heq⟩ := hsub k
    have hge : k + 1 ≤ ψ (k + 1) := hψ.id_le (k + 1)
    calc σ k k < σ k (k + 1) := hmono k (Nat.lt_succ_self k)
      _ ≤ σ k (ψ (k + 1)) := (hmono k).monotone hge
      _ = σ (k + 1) (k + 1) := by rw [heq]; rfl
  have hdiag_mono : StrictMono (fun k => σ k k) := strictMono_nat_of_lt_succ hdiag_step
  refine ⟨hdiag_mono, fun j => ?_⟩
  let τ : ℕ → ℕ := fun k => Classical.choose (hchain j k) (j + k)
  have hτ_eq : ∀ k, σ (j + k) (j + k) = σ j (τ k) := fun k => by
    have h := (Classical.choose_spec (hchain j k)).2
    change σ (j + k) (j + k) = (σ j ∘ Classical.choose (hchain j k)) (j + k)
    rw [← h]
  have hτ_mono : StrictMono τ := by
    intro a b hab
    have hlt : σ j (τ a) < σ j (τ b) := by
      rw [← hτ_eq a, ← hτ_eq b]
      exact hdiag_mono (by omega)
    exact (hmono j).lt_iff_lt.mp hlt
  exact ⟨τ, hτ_mono, hτ_eq⟩

/-- **Weak sequential compactness** in any real Hilbert space admitting a countable
orthonormal basis `b : HilbertBasis ι ℝ E`. -/
theorem hilbert_weak_subseq (b : HilbertBasis ι ℝ E)
    (x : ℕ → E) (M : ℝ) (hM : 0 ≤ M) (hbd : ∀ k, ‖x k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (xLim : E), StrictMono φ ∧ ‖xLim‖ ≤ M ∧
      ∀ y : E, Tendsto (fun k => ⟪x (φ k), y⟫_ℝ) atTop (nhds ⟪xLim, y⟫_ℝ) := by
  by_cases hne : Nonempty ι
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    obtain ⟨σ, hmono, hsub, hlim⟩ := exists_nested_subseq b e x M hbd
    obtain ⟨hdiag_mono, hdiag_sub⟩ := nested_diag_properties hmono hsub
    let φ : ℕ → ℕ := fun k => σ k k
    have hcoord_lim : ∀ i : ι, ∃ L : ℝ,
        Tendsto (fun k => ⟪x (φ k), b i⟫_ℝ) atTop (nhds L) := by
      intro i
      obtain ⟨j, rfl⟩ := he i
      obtain ⟨L, hL⟩ := hlim j
      obtain ⟨τ, hτ_mono, hτ_eq⟩ := hdiag_sub j
      refine ⟨L, ?_⟩
      have hshift : Tendsto (fun k => ⟪x (φ (k + j)), b (e j)⟫_ℝ) atTop (nhds L) := by
        have hcomp : Tendsto (fun k => ⟪x (σ j (τ k)), b (e j)⟫_ℝ) atTop (nhds L) :=
          hL.comp hτ_mono.tendsto_atTop
        refine hcomp.congr fun k => ?_
        simp only [φ, Nat.add_comm k j, hτ_eq]
      exact (tendsto_add_atTop_iff_nat j).mp hshift
    let c : ι → ℝ := fun i => Classical.choose (hcoord_lim i)
    have hc_lim : ∀ i : ι, Tendsto (fun k => ⟪x (φ k), b i⟫_ℝ) atTop (nhds (c i)) :=
      fun i => Classical.choose_spec (hcoord_lim i)
    -- Uniform Bessel bound for every finite subset s of ι
    have hfin_le : ∀ s : Finset ι, ∑ i ∈ s, (c i) ^ 2 ≤ M ^ 2 := by
      intro s
      have hsum_lim : Tendsto (fun k => ∑ i ∈ s, ⟪x (φ k), b i⟫_ℝ ^ 2) atTop
          (nhds (∑ i ∈ s, (c i) ^ 2)) :=
        tendsto_finsetSum s fun i _ => (hc_lim i).pow 2
      refine le_of_tendsto hsum_lim (Eventually.of_forall fun k => ?_)
      have hbessel : ∑ i ∈ s, ‖⟪b i, x (φ k)⟫_ℝ‖ ^ 2 ≤ ‖x (φ k)‖ ^ 2 :=
        b.orthonormal.sum_inner_products_le (x (φ k))
      have heq : ∑ i ∈ s, ⟪x (φ k), b i⟫_ℝ ^ 2 = ∑ i ∈ s, ‖⟪b i, x (φ k)⟫_ℝ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact hbessel.trans (pow_le_pow_left₀ (norm_nonneg _) (hbd (φ k)) 2)
    have hcsum : Summable (fun i : ι => (c i) ^ 2) :=
      summable_of_sum_le (fun i => sq_nonneg (c i)) hfin_le
    have hmem : Memℓp c 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      simpa [Real.norm_eq_abs, sq_abs] using hcsum
    let xLim : E := b.repr.symm ⟨c, hmem⟩
    have hxLim_coord : ∀ i : ι, ⟪xLim, b i⟫_ℝ = c i := by
      intro i
      rw [real_inner_comm, ← b.repr_apply_apply xLim i]
      simp [xLim]
    have hxLim_norm : ‖xLim‖ ≤ M := by
      have hnsq : ‖xLim‖ ^ 2 ≤ M ^ 2 := by
        have h1 : ‖xLim‖ ^ 2 = ‖b.repr xLim‖ ^ 2 := by rw [b.repr.norm_map]
        rw [h1]
        have h2 : ‖b.repr xLim‖ ^ 2 = ∑' i : ι, (c i) ^ 2 := by
          have h3 := lp.hasSum_inner (𝕜 := ℝ) (b.repr xLim) (b.repr xLim)
          have h4 : ⟪b.repr xLim, b.repr xLim⟫_ℝ = ‖b.repr xLim‖ ^ 2 :=
            real_inner_self_eq_norm_sq _
          rw [h4] at h3
          have h5 : (fun i => ⟪(b.repr xLim) i, (b.repr xLim) i⟫_ℝ) = (fun i => (c i) ^ 2) := by
            funext i
            simp [xLim, sq]
          rw [h5] at h3
          exact h3.tsum_eq.symm
        rw [h2]
        exact hcsum.tsum_le_of_sum_le hfin_le
      nlinarith [norm_nonneg xLim]
    refine ⟨φ, xLim, hdiag_mono, hxLim_norm, fun y => ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrep := b.hasSum_repr y
    set δ : ℝ := ε / (2 * (2 * M + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨s₀, hs₀⟩ := (Metric.tendsto_nhds.mp hrep δ hδ).exists
    let y₀ : E := ∑ i ∈ s₀, (b.repr y i) • b i
    have hy₀_dist : ‖y - y₀‖ < δ := by
      rw [← dist_eq_norm, dist_comm]
      exact hs₀
    have hfin_lim : Tendsto (fun k => ⟪x (φ k), y₀⟫_ℝ) atTop (nhds ⟪xLim, y₀⟫_ℝ) := by
      have h1 : ∀ k, ⟪x (φ k), y₀⟫_ℝ = ∑ i ∈ s₀, b.repr y i * ⟪x (φ k), b i⟫_ℝ := fun k => by
        simp only [y₀, inner_sum, inner_smul_right]
      have h2 : ⟪xLim, y₀⟫_ℝ = ∑ i ∈ s₀, b.repr y i * c i := by
        simp only [y₀, inner_sum, inner_smul_right, hxLim_coord]
      simp_rw [h1, h2]
      exact tendsto_finsetSum s₀ fun i _ => (hc_lim i).const_mul (b.repr y i)
    rw [Metric.tendsto_atTop] at hfin_lim
    obtain ⟨N, hN⟩ := hfin_lim (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hsplit : ⟪x (φ k), y⟫_ℝ - ⟪xLim, y⟫_ℝ =
        (⟪x (φ k), y₀⟫_ℝ - ⟪xLim, y₀⟫_ℝ) + ⟪x (φ k) - xLim, y - y₀⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    rw [hsplit]
    have hhead : |⟪x (φ k), y₀⟫_ℝ - ⟪xLim, y₀⟫_ℝ| < ε / 2 := by
      simpa [Real.dist_eq] using hN k hk
    have htail : |⟪x (φ k) - xLim, y - y₀⟫_ℝ| < ε / 2 := by
      have hnx : ‖x (φ k) - xLim‖ ≤ 2 * M := by
        calc ‖x (φ k) - xLim‖ ≤ ‖x (φ k)‖ + ‖xLim‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hbd (φ k)) hxLim_norm
          _ = 2 * M := by ring
      calc |⟪x (φ k) - xLim, y - y₀⟫_ℝ|
          ≤ ‖x (φ k) - xLim‖ * ‖y - y₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * M) * ‖y - y₀‖ := mul_le_mul_of_nonneg_right hnx (norm_nonneg _)
        _ ≤ (2 * M + 1) * ‖y - y₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (2 * M + 1) * δ := mul_lt_mul_of_pos_left hy₀_dist (by positivity)
        _ = ε / 2 := by
            dsimp [δ]
            have hpos : (2 * M + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hpos]
    calc |(⟪x (φ k), y₀⟫_ℝ - ⟪xLim, y₀⟫_ℝ) + ⟪x (φ k) - xLim, y - y₀⟫_ℝ|
        ≤ |⟪x (φ k), y₀⟫_ℝ - ⟪xLim, y₀⟫_ℝ| + |⟪x (φ k) - xLim, y - y₀⟫_ℝ| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hhead htail
      _ = ε := add_halves ε
  · -- Empty basis: E is trivial
    have hE0 : ∀ z : E, z = 0 := fun z => by
      apply (b.repr.map_eq_zero_iff).mp
      ext i
      exact (hne ⟨i⟩).elim
    refine ⟨id, 0, strictMono_id, by simpa using hM, fun y => ?_⟩
    simp [hE0 y]

/-- Simultaneous weak sequential compactness for a finite family of bounded sequences
in a countable-basis real Hilbert space. -/
theorem hilbert_weak_subseq_finset (b : HilbertBasis ι ℝ E)
    {α : Type*} [DecidableEq α] (s : Finset α)
    (x : α → ℕ → E) (M : ℝ) (hM : 0 ≤ M) (hbd : ∀ a ∈ s, ∀ k, ‖x a k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (xLim : α → E), StrictMono φ ∧
      (∀ a ∈ s, ‖xLim a‖ ≤ M) ∧
      ∀ a ∈ s, ∀ y : E, Tendsto (fun k => ⟪x a (φ k), y⟫_ℝ) atTop (nhds ⟪xLim a, y⟫_ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id, fun _ => 0, strictMono_id, by simp, by simp⟩
  | @insert a₀ s ha₀ ih =>
    obtain ⟨φ₁, x₁, hφ₁, hbd₁, hlim₁⟩ :=
      ih (fun a ha => hbd a (Finset.mem_insert_of_mem ha))
    obtain ⟨φ₂, x₀, hφ₂, hbd₀, hlim₀⟩ :=
      hilbert_weak_subseq b (fun k => x a₀ (φ₁ k)) M hM
        (fun k => hbd a₀ (Finset.mem_insert_self a₀ s) (φ₁ k))
    refine ⟨φ₁ ∘ φ₂, Function.update x₁ a₀ x₀, hφ₁.comp hφ₂, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | has
      · simpa using hbd₀
      · have hne : a ≠ a₀ := fun h => ha₀ (h ▸ has)
        simpa [Function.update, hne] using hbd₁ a has
    · intro a ha y
      rcases Finset.mem_insert.mp ha with rfl | has
      · simpa using hlim₀ y
      · have hne : a ≠ a₀ := fun h => ha₀ (h ▸ has)
        have hcomp : Tendsto (fun k => ⟪x a (φ₁ (φ₂ k)), y⟫_ℝ) atTop (nhds ⟪x₁ a, y⟫_ℝ) :=
          (hlim₁ a has y).comp hφ₂.tendsto_atTop
        simpa [Function.update, hne] using hcomp

omit [CompleteSpace E] in
/-- Weak lower semicontinuity of the squared norm in a real inner product space:
if `x k ⇀ xLim` weakly, then for any `ε > 0`, eventually `‖xLim‖² - ε ≤ ‖x k‖²`. -/
theorem weak_norm_sq_lsc {x : ℕ → E} {xLim : E}
    (hlim : ∀ y : E, Tendsto (fun k => ⟪x k, y⟫_ℝ) atTop (nhds ⟪xLim, y⟫_ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ‖xLim‖ ^ 2 - ε ≤ ‖x k‖ ^ 2 := by
  intro ε hε
  have hinner := hlim xLim
  rw [Metric.tendsto_atTop] at hinner
  obtain ⟨N, hN⟩ := hinner (ε / 2) (half_pos hε)
  rw [eventually_atTop]
  refine ⟨N, fun k hk => ?_⟩
  have hdiff : |⟪x k, xLim⟫_ℝ - ⟪xLim, xLim⟫_ℝ| < ε / 2 := by
    simpa [Real.dist_eq] using hN k hk
  have h1 : ⟪xLim, xLim⟫_ℝ - ε / 2 < ⟪x k, xLim⟫_ℝ := by
    linarith [(abs_lt.mp hdiff).1]
  have hsq : 0 ≤ ‖x k - xLim‖ ^ 2 := sq_nonneg _
  have hexp : ‖x k - xLim‖ ^ 2 = ‖x k‖ ^ 2 - 2 * ⟪x k, xLim⟫_ℝ + ‖xLim‖ ^ 2 :=
    norm_sub_sq_real (x k) xLim
  have hself : ⟪xLim, xLim⟫_ℝ = ‖xLim‖ ^ 2 := real_inner_self_eq_norm_sq xLim
  linarith

end SingleSpace

end WeakCompactness

end GradientFlowBlowup5D
