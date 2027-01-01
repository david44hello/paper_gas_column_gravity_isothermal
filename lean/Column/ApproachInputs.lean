-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PositiveMode
public import Column.OddPair
public import Column.TransportDerivative
public import Column.MassOperatorNorm

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem mode_bound {a m q r : ℝ} {F : C(Site,ℝ)} (h : mode a m q r F) (x : ℝ)
    (w : Direction) : sourceAt F x w ∈ Icc (0:ℝ) 1 := by
  exact ⟨h.2.1 _, (le_abs_self _).trans ((F.norm_coe_le_norm _).trans_eq h.1)⟩

end
end Column.Slab
