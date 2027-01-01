-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightShift
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem height_modulus {m q : ℝ} (hm : 0 < m) (hq : 2 < q) (v : Direction) :
    Tendsto (fun d : ℝ => ∫ w, scattering q v w *
      (1-exp (-m*(|d| / |w.val 0|))) ∂angular) (𝓝 0) (𝓝 0) := by
  let F : ℝ → Direction → ℝ := fun d w =>
    scattering q v w * (1-exp (-m*(|d| / |w.val 0|)))
  have h : Tendsto (fun d => ∫ w, F d w ∂angular) (𝓝 (0 : ℝ))
      (𝓝 (∫ _w : Direction, (0 : ℝ) ∂angular)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := F) (f := fun _ => (0 : ℝ)) (scattering q v)
      ?_ ?_ (scattering_integral hq v).1 ?_
    · refine Eventually.of_forall fun d => ?_
      exact ((measurable_scattering q v).mul (height_factor_meas m d)).aestronglyMeasurable
    · refine Eventually.of_forall fun d => Eventually.of_forall fun w => ?_
      have hs := scattering_nonneg q v w
      obtain ⟨hl,hu⟩ := height_factor_bounds hm d w
      change ‖scattering q v w * (1-exp (-m*(|d| / |w.val 0|)))‖ ≤ scattering q v w
      rw [Real.norm_of_nonneg (mul_nonneg hs hl)]
      exact mul_le_of_le_one_right hs hu
    · refine Eventually.of_forall fun w => ?_
      have hd : Continuous (fun d : ℝ => |d| / |w.val 0|) :=
        continuous_id.abs.div_const _
      have he : Continuous (fun d : ℝ => -m*(|d| / |w.val 0|)) :=
        continuous_const.mul hd
      have hc : Continuous (fun d : ℝ => F d w) :=
        continuous_const.mul
          (continuous_const.sub (Real.continuous_exp.comp he))
      simpa [F] using hc.tendsto (0 : ℝ)
  simpa only [F, integral_zero] using h

end
end Column.Slab
