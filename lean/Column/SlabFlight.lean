-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PositiveTest
public import Column.CellMass
public import Column.Equilibrium

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem physicalRadius_eq (B : Operators) (α q : ℝ) {m : ℝ} (hm : 0 < m) :
    physicalRadius B α m q = m * rad (B α m q) := by
  unfold physicalRadius rad
  rw [spectralRadius_smul,ENNReal.toReal_mul]
  simp [abs_of_pos hm]

end
end Column.Slab
