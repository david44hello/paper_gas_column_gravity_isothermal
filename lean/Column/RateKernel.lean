-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace Column.Rates
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- After integrating out the velocity ball, the power of s is j/2−1,
where j = 5+k−q. -/
def radial (j r t s : ℝ) := s^(j/2-1) * (sqrt s+t)^(-r)

def scale (j r t : ℝ) :=
  if 0 < j then t^(j-r) else if j = 0 then t^(-r)*log t else t^(-r)

def cost (g k q r t : ℝ) :=
  ∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, ENNReal.ofReal
    (momentWeight k (energy g x v) * kernel q r (1+2*energy g x v) t)

end
end Column.Rates
