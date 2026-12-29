-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GradientFlowBlowup5D.Defs
public import GradientFlowBlowup5D.Proofs.ForwardEnergyFlow
public import GradientFlowBlowup5D.Proofs.EnergyGluing

/-!
# Section 5.2: Unconditional Proof of `EnergyContinuationHypothesis`

Combines:
1. `ForwardEnergyFlow.forward_energy_solution`: global forward existence on
   $\mathbb{T}^n \times [0, 1]$ from arbitrary $L^2(\mathbb{T}^n; \mathbb{R}^m)$ initial data
   (via Fourier–Galerkin ODEs, weak compactness, Hilbert-triple energy identity, and Minty's
   monotonicity trick); and
2. `EnergyGluing.glue_energy_solutions`: gluing an energy solution on $[-1, 0]$ with a
   forward energy solution on $[0, 1]$ matching its trace at $t = 0$ across $t = 0$ via
   smooth cutoff ramps.

Together these discharge `EnergyContinuationHypothesis` unconditionally.
-/

@[expose] public section

namespace GradientFlowBlowup5D

/-- Unconditional proof of `EnergyContinuationHypothesis` (Section 5.2 of the paper):
every energy solution on $\mathbb{T}^n \times [-1, 0]$ of a smooth uniformly convex
gradient flow extends to an energy solution on $\mathbb{T}^n \times [-1, 1]$ with the
same initial trace at $t = -1$. -/
theorem energy_continuation_proved : EnergyContinuationHypothesis := by
  intro m n lam Lam F u₀ u _hm _hn hF hu
  have ⟨_, _, _, hu_slice, _, _, _, _, _, _, _, _⟩ := hu
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  obtain ⟨v, hv⟩ := ForwardEnergyFlow.forward_energy_solution hF (fun x => u x 0)
    (hu_slice 0 h0_mem).1 (hu_slice 0 h0_mem).2
  exact EnergyGluing.glue_energy_solutions hF hu hv

end GradientFlowBlowup5D
