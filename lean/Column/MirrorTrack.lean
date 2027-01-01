-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Bulk
public import Column.MirrorTerms

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Mirror

def highChange (f : Gas) (κ t : ℝ) (z : Point) : ℝ≥0∞ :=
  cut κ (verticalEnergy z) (ENNReal.ofReal |netChange f t z|)

def shotChange (f : Gas) (κ : ℝ) (q : Cell) (u : Shots) :=
  ENNReal.ofReal (speed u.1) * changes 1 κ f full (record (q,u))

end
end Column.Isolated
