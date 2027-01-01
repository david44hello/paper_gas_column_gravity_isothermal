-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RateKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
namespace Column.Rates
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section

theorem velocity_volume :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 < s →
      volume {v : V | 1+‖v‖^2 < s} ≤ ENNReal.ofReal (C*s^((3:ℝ)/2)) := by
  let B := Metric.ball (0 : V) 1
  have hfin : volume B < ∞ := by
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : V) 1).measure_lt_top
  have hu : volume B ≤ ENNReal.ofReal ((volume B).toReal + 1) := by
    calc
      volume B = ENNReal.ofReal (volume B).toReal :=
        (ENNReal.ofReal_toReal hfin.ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  have hdim : Module.finrank ℝ V = 3 := by
    simp [V]
  refine ⟨(volume B).toReal + 1, by positivity, ?_⟩
  intro s hs
  have hs0 : 0 < s := by linarith
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hsub : {v : V | 1+‖v‖^2 < s} ⊆ Metric.ball (0 : V) (Real.sqrt s) := by
    intro v hv
    change 1 + ‖v‖ ^ 2 < s at hv
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [Real.sq_sqrt hs0.le, norm_nonneg v]
  have hpow : Real.sqrt s ^ 3 = s ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs0.le]
    congr 1
    norm_num
  have hscale : volume (Metric.ball (0 : V) (Real.sqrt s)) =
      ENNReal.ofReal (Real.sqrt s ^ 3) * volume B := by
    rw [Measure.addHaar_ball_of_pos] <;>
      simp [B, hdim, hr, ENNReal.ofReal_pow hr.le]
  refine (measure_mono hsub).trans ?_
  rw [hscale, ← hpow, mul_comm ((volume B).toReal + 1),
    ENNReal.ofReal_mul (pow_nonneg hr.le 3)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end
end Column.Rates
