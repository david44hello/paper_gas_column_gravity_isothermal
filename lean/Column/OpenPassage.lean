-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.StripBound

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Rates Versions Slab Metric

theorem energy_on_ball (R : ℕ) (z : Point) (hz : z ∈ closedBall (0 : Point) R) :
    energy 1 z.1 z.2 ≤ ((R : ℝ)+1)^2 := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def] at hz
  obtain ⟨hx,hv⟩ := max_le_iff.mp hz
  rw [Real.norm_eq_abs] at hx
  have hx' := (le_abs_self z.1).trans hx
  unfold energy
  nlinarith [norm_nonneg z.2,show 0 ≤ (R:ℝ) by positivity]


end
end Column.Ancient
