-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay
theorem heat_tangent {δ x y : ℝ} (hd : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) (E : ℝ) :
    heat δ E x + slope δ E x * (y-x) ≤ heat δ E y := by
  have hx' := shifted_pos hd hx E
  have hy' := shifted_pos hd hy E
  have hr := ref_pos E
  calc
    heat δ E x + slope δ E x * (y-x)
        ≤ heat δ E x + slope δ E x * (y-x) +
          relativeDensity (shifted δ E y) (shifted δ E x) :=
      le_add_of_nonneg_right (density_nn hy'.le hx')
    _ = heat δ E y := by
      unfold heat slope relativeDensity
      rw [Real.log_div hx'.ne' hr.ne', Real.log_div hy'.ne' hx'.ne',
        Real.log_div hy'.ne' hr.ne']
      unfold shifted
      ring

theorem heat_mix {δ a x y : ℝ} (hd : 0 < δ) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (E : ℝ) :
    heat δ E ((1-a)*x+a*y) ≤ (1-a)*heat δ E x + a*heat δ E y := by
  have h1 : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hm : 0 ≤ (1-a)*x+a*y :=
    add_nonneg (mul_nonneg h1 hx) (mul_nonneg ha.1 hy)
  have htx := mul_le_mul_of_nonneg_left (heat_tangent hd hm hx E) h1
  have hty := mul_le_mul_of_nonneg_left (heat_tangent hd hm hy E) ha.1
  refine le_trans (le_of_eq ?_) (add_le_add htx hty)
  ring

theorem heat_wall_step {δ a y j E : ℝ} (hd : 0 < δ) (ha : a ∈ Icc (0:ℝ) 1)
    (hy : 0 ≤ y) (hj : 0 ≤ j) :
    heat δ E ((1-a)*y+a*reference E*j) ≤
      heat δ E y + a*log (j+δ)*(reference E*j-y) := by
  have hr := ref_pos E
  have hj' : 0 ≤ reference E*j := mul_nonneg hr.le hj
  have hs : slope δ E (reference E*j) = log (j+δ) := by
    unfold slope shifted
    rw [show (reference E*j + δ*reference E) / reference E = j+δ from
      (div_eq_iff hr.ne').2 (by ring)]
  have ht := heat_tangent hd hj' hy E
  rw [hs] at ht
  rw [mul_assoc a (reference E) j]
  refine (heat_mix hd ha hy hj' E).trans ?_
  linarith only [mul_le_mul_of_nonneg_left ht ha.1]

end
end Column.HTheorem
