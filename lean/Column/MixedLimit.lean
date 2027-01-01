-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MixedControl

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {F G : ℕ → V → ℝ} {D E : V → ℝ} {r C : ℝ} {v : V} {N : ℕ}

theorem ControlledLimit.frequency_tendsto (h : ControlledLimit F D r C N v)
    (hr : 4 < r) (hC : 0 ≤ C) :
    Tendsto (fun n => frequency (F n) v) atTop (𝓝 (frequency D v)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun w => (1+‖v‖)*C * momentOne (shellWeight r) w) ?_ ?_
    ((shell_integrable hr).1.const_mul _) ?_
  · filter_upwards with n
    exact ((measurable_const.sub measurable_id).norm.mul (h.meas n)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop N] with n hn
    filter_upwards [h.bounds.partner] with w hw
    rw [Real.norm_eq_abs]
    exact rate_bound hC (hw.2 n hn)
  filter_upwards [h.bounds.partner] with w hw
  exact hw.1.const_mul _

theorem ControlledLimit.gain_tendsto (hf : ControlledLimit F D r C N v)
    (hg : ControlledLimit G E r C N v) (hr : 4 < r) (hC : 0 ≤ C) :
    Tendsto (fun n => ∫ z, mixed (F n) (G n) v z ∂pairs)
      atTop (𝓝 (∫ z, mixed D E v z ∂pairs)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z : Pair => (1+‖v‖)*C^2 * momentOne (shellWeight r) z.1) ?_ ?_
    ((shell_integrable hr).2.1.const_mul _) ?_
  · filter_upwards with n
    exact (mixed_at_meas (hf.meas n) (hg.meas n) v).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop N] with n hn
    filter_upwards [hf.bounds.both,hg.bounds.both] with z hz hz'
    rw [Real.norm_eq_abs]
    exact mixed_bound hr hC (hz.1.2 n hn) (hz'.2.2 n hn)
  filter_upwards [hf.bounds.both,hg.bounds.both] with z hz hz'
  exact (hz.1.1.const_mul ‖v-z.1‖).mul hz'.2.1

theorem ControlledLimit.part_tendsto (hf : ControlledLimit F D r C N v)
    (hg : ControlledLimit G E r C N v) (hr : 4 < r) (hC : 0 ≤ C) :
    Tendsto (fun n => part (F n) (G n) v) atTop (𝓝 (part D E v)) :=
  (hf.gain_tendsto hg hr hC).sub (hf.bounds.atPoint.1.mul (hg.frequency_tendsto hr hC))

theorem ControlledLimit.source_tendsto (hf : ControlledLimit F D r C N v)
    (hg : ControlledLimit G E r C N v) (hr : 4 < r) (hC : 0 ≤ C)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => collision (F n) (G n) v + c n * part (G n) (G n) v)
      atTop (𝓝 (collision D E v)) := by
  simp only [part_sum]
  simpa only [zero_mul,add_zero] using ((hf.part_tendsto hg hr hC).add
    (hg.part_tendsto hf hr hC)).add (hc.mul (hg.part_tendsto hg hr hC))

theorem ControlledAt.source_bound (hx : ControlledAt D r C v) (hy : ControlledAt E r C v)
    (hr : 4 < r) (hC : 0 ≤ C) {c : ℝ} (hc : |c| ≤ 1) :
    |collision D E v + c * part E E v| ≤ 6 * cost r C v := by
  rw [part_sum]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_of_le_one_left (abs_nonneg (part E E v)) hc
  linarith only [h,abs_add_le (part D E v) (part E D v),hx.part_bound hy hr hC,
    hy.part_bound hx hr hC,hy.part_bound hy hr hC]

end
end Column.Ancient
