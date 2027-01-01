-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.WindowLinear

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem Linear.slice {m α : ℝ} {u : History} (hu : Linear m α u) (t : ℝ) :
    Measurable (u t) :=
  hu.measurable.comp ((measurable_const (a := t)).prodMk measurable_id)

end
end Column.Ancient
