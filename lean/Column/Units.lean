-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Column.Units
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Versions

def convertLabel (b : ℝ) (q : Launch) : Launch :=
  ((b*q.1.1,b*q.1.2.1,b*q.1.2.2),b*q.2)

def unitsMap (g b : ℝ) (p : Phase) : Phase :=
  (((b/g)*p.1.1,(b^2/g)*p.1.2),b • p.2)

theorem vel_scale (b a y z u : ℝ) :
    b • vel a y z u = vel (b*a) (b*y) (b*z) (b*u) := by
  ext i
  fin_cases i
  · exact mul_sub b a u
  · rfl
  · rfl

theorem height_scale (g b a u : ℝ) :
    (b^2/g)*height 1 a u = height g (b*a) (b*u) := by
  unfold height
  ring

theorem trace_scale (f : Gas) (g b a y z d u : ℝ) :
    traceVal (convertGas g b f) 1 a y z d u =
      b^5/g * traceVal f g (b*a) (b*y) (b*z) (b*d) (b*u) := by
  unfold traceVal slice convertGas velocity
  rw [vel_scale,height_scale,div_one,show b/g*(d+u)=(b*d+b*u)/g by ring]

end
end Column.Units
