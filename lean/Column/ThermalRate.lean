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

theorem thermal_rate {m : ℝ} (hm : 0 < m) (x : ℝ) (v : V) :
    Integrable (fun w => ‖v-w‖ * background m x w) := by
  let A : ℝ := m * (2 * π) ^ (-(3:ℝ)/2) * exp (-x)
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hM (w : V) :
      background m x w = A * exp (-(1:ℝ) * (‖w‖^2/2)) := by
    simp only [background, barometric, energy, A, mul_one, div_one, one_mul]
    rw [show -(‖w‖^2/2 + x) = -x + -(1:ℝ) * (‖w‖^2/2) by ring,
      Real.exp_add, mul_assoc _ (exp (-x)) _]
  have hp : (6:ℝ) < 8 := by norm_num
  obtain ⟨C, hC, hbound⟩ :=
    gaussian_weight (β := 1) (p := 8) hA zero_lt_one (by norm_num)
  let a : ℝ := 1 + ‖v‖
  have ha : 1 ≤ a := le_add_of_nonneg_right (norm_nonneg v)
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hv : ‖v‖ ≤ 2*a := by
    dsimp [a]
    linarith [norm_nonneg v]
  have hcont : Continuous (fun w : V => ‖v-w‖ * background m x w) := by
    simp only [hM]
    fun_prop
  refine ((kernel_int hp).const_mul (3*a*C)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with w
  change ‖‖v-w‖ * background m x w‖ ≤ 3*a*C * kernel 8 w
  have hb := hbound (‖w‖^2/2) (by positivity)
  rw [show 1 + 2*(‖w‖^2/2) = 1 + ‖w‖^2 by ring] at hb
  have hs := split_power hp (X := 1) le_rfl w
  rw [Real.one_rpow, one_mul] at hs
  have hr : 0 < √(1 + ‖w‖^2) := by positivity
  rw [hM, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (3*a * √(1 + ‖w‖^2)) *
        (C * (kernel 8 w * (√(1 + ‖w‖^2))⁻¹)) :=
      mul_le_mul (speed_bound ha hv w)
        (hb.trans (mul_le_mul_of_nonneg_left hs hC.le))
        (mul_nonneg hA.le (Real.exp_pos _).le) (by positivity)
    _ = 3*a*C * kernel 8 w *
        (√(1 + ‖w‖^2) * (√(1 + ‖w‖^2))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hr.ne', mul_one]

end
end Column.Ancient
