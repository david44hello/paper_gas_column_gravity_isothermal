-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Weak

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section

def shear (p : Event) : Event := (p.1,p.2.1+p.1*p.2.2 0,p.2.2)

def pathTest (φ : ℝ → ℝ) (ψ : Label → ℝ) (p : Event) :=
  φ p.1 * ψ (p.2.1-p.1*p.2.2 0,p.2.2)

end
end Column.Falling
