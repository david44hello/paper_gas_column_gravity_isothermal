-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem
public import Column.Equilibrium

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem thermal_flux_integrable {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun w : V => |w 0| * (A * exp (-‖w‖^2/(2*(1:ℝ)))))
      {w : V | w 0 < 0} := by
  unfold IntegrableOn
  by_contra h
  have hw := wall_integral (θ := 1) zero_lt_one hA
  rw [integral_undef h] at hw
  have hp : 0 < A * (2*π*(1:ℝ)^2) := by positivity
  exact hp.ne hw

theorem thermal_wall {m : ℝ} (hm : 0 < m) (α a y z d : ℝ) :
    reflection α (fixed (cloud m 1 1 0)) a y z d := by
  intro _
  constructor
  · have hA : 0 < m * (2 * π) ^ (-(3:ℝ)/2) := by positivity
    simpa only [fluxFinite, fixed, cloud, sub_zero, barometric, energy,
      mul_one, div_one, mul_zero, add_zero, neg_div] using
      thermal_flux_integrable hA
  · have hw := Column.equilibrium_wall (g := 1) (θ := 1)
      zero_lt_one zero_lt_one hm α a y z 1 zero_lt_one
    have heq (t : ℝ) : equilibrium m 1 1 t 0 =
        fun v : V => barometric m 1 1 (energy 1 0 v) := by
      rfl
    rw [heq] at hw
    simpa only [traceVal, slice, height, zero_mul, sub_self, mul_zero,
      zero_div, equilibrium, fixed, cloud, sub_zero] using hw

end
end Column.Ancient
