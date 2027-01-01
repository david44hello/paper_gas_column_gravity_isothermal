-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Units

@[expose] public section
namespace Column.Units
open MeasureTheory Filter Set Real Column.Versions
open scoped ENNReal Topology
noncomputable section

theorem outgoing_scale {b : ℝ} (hb : 0 < b) (A : ℝ) (k : V → ℝ) (v : V) :
    outgoing 1 (velocity b A k) v = A * outgoing (b^2) k (b • v) := by
  let s : Set V := {w : V | w 0 < 0}
  have hs : MeasurableSet s := by
    have hc : Continuous (fun w : V => w 0) := by fun_prop
    exact measurableSet_lt hc.measurable measurable_const
  let H : V → ℝ := s.indicator (fun w : V => |w 0| * k w)
  have hdim : Module.finrank ℝ V = 3 := by simp [V]
  have hpoint :
      s.indicator (fun w : V => |w 0| * velocity b A k w) =
        fun w : V => (A / b) * H (b • w) := by
    funext w
    have hw : (b • w) 0 = b * w 0 := by
      rw [PiLp.smul_apply, smul_eq_mul]
    have hmem : b • w ∈ s ↔ w ∈ s := by
      change (b • w) 0 < 0 ↔ w 0 < 0
      rw [hw]
      constructor
      · intro h
        exact lt_of_not_ge fun h' => (not_le_of_gt h) (mul_nonneg hb.le h')
      · exact fun h => mul_neg_of_pos_of_neg hb h
    unfold H
    by_cases h : w ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h),
        hw, abs_mul, abs_of_pos hb]
      unfold velocity
      field_simp
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (mt hmem.mp h), mul_zero]
  have hexp :
      -(‖b • v‖ ^ 2) / (2 * b ^ 2) = -(‖v‖ ^ 2) / (2 * (1 : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    field_simp
  unfold outgoing
  rw [hexp, ← integral_indicator hs, hpoint, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume H b (hR := hb.le),
    hdim, smul_eq_mul]
  unfold H
  rw [integral_indicator hs]
  have hπ := Real.pi_pos
  field_simp
  ring

end
end Column.Units
