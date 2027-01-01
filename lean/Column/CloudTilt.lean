-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Tactic

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

theorem cloud_tilt {m g θ s : ℝ} (ht : 0 < θ) (hs : s < 1) (z : Point) :
    exp (s * E g z / θ) * cloud m g θ 0 z =
      (1-s)^(-(5:ℝ)/2) * cloud m g (θ/(1-s)) 0 z := by
  have h : 0 < 1-s := by linarith
  have ha : (1-s)^(-(3:ℝ)/2) = (1-s)^(-(5:ℝ)/2)*(1-s) := by
    rw [← Real.rpow_add_one h.ne']
    norm_num
  have hq : (2*π*(θ/(1-s)))^(-(3:ℝ)/2) =
      (2*π*θ)^(-(3:ℝ)/2) / ((1-s)^(-(5:ℝ)/2)*(1-s)) := by
    rw [← mul_div_assoc,Real.div_rpow (by positivity) h.le,ha]
  unfold cloud barometric E
  rw [sub_zero,hq,← mul_assoc, mul_comm (exp _),mul_assoc,
    ← Real.exp_add,show s*energy g z.1 z.2 / θ + -energy g z.1 z.2 / θ =
      -energy g z.1 z.2 / (θ/(1-s)) by field_simp; ring]
  have hb : 0 < (1-s)^(-(5:ℝ)/2) := by positivity
  field_simp

end
end Column.Isolated
