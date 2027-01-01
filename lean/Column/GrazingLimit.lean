-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PhysicalCurve
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma grazing_vertical_meas :
    Measurable (fun w : Direction => w.val 0) := by fun_prop

private lemma grazing_norm {c : ℝ} (hc : 0 ≤ c) (z : ℝ) :
    ‖grazingBound c z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (grazing_bounds hc z).1]
  exact (grazing_bounds hc z).2

private lemma grazing_pointwise (a : ℝ) {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun m : ℝ => grazingBound (2*m/a) z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Continuous (fun m : ℝ => min 1 (2*m/a/|z|)) :=
    continuous_const.min
      (((continuous_const.mul continuous_id).div_const a).div_const |z|)
  have ht : Tendsto (fun m : ℝ => grazingBound (2*m/a) z)
      (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa [grazingBound, hz, min_eq_right (show (0 : ℝ) ≤ 1 from zero_le_one)]
      using h.tendsto 0
  exact ht.mono_left nhdsWithin_le_nhds

theorem grazing_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m => ∫ w : Direction, grazingBound (2*m/a) (w.val 0) ∂angular)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let _ := Column.angular_prob
  have hlim :
      Tendsto (fun m => ∫ w : Direction, grazingBound (2*m/a) (w.val 0) ∂angular)
        (𝓝[>] (0:ℝ)) (𝓝 (∫ _w : Direction, (0 : ℝ) ∂angular)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : Direction => (1 : ℝ)) ?_ ?_ (integrable_const (1 : ℝ)) ?_
    · exact Eventually.of_forall fun m =>
        ((grazing_meas (2*m/a)).comp grazing_vertical_meas).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with m hm
      have hm' : 0 < m := hm
      have hc : 0 ≤ 2*m/a := by positivity
      exact Eventually.of_forall fun w => grazing_norm hc (w.val 0)
    · filter_upwards [ae_vertical] with w hw
      exact grazing_pointwise a hw
  simpa only [integral_zero] using hlim

theorem realizes.small {B : Operators} (h : realizes B)
    {a q : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hq : 2 < q) :
    Tendsto (fun m => physicalRadius B a m q) (𝓝[>] 0) (𝓝 0) := by
  apply h.thin_limit ha hq (fun u hu t ht => (h.upper ha ht hu).le)
  have ht := (grazing_limit ha.1).const_mul (8:ℝ)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with m hm
    exact (h.pos ha hm (by norm_num : (2:ℝ)<3)).le
  · filter_upwards [eventually_mem_nhdsWithin] with m hm
    exact h.three_bound ha hm

end
end Column.Slab
