-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ConeCuts
public import Column.ConeShape
public import Column.ConeDisk
public import Column.ConeArea
public import Column.SphereMoments

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem cone_volume {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    volume {v : V | ‖v‖ < 1 ∧ t*‖v‖ < v 0} = ENNReal.ofReal ((1-t)*2*π/3) := by
  have hm : MeasurableSet {v : V | ‖v‖ < 1 ∧ t*‖v‖ < v 0} :=
    (measurableSet_lt (measurable_id.norm : Measurable (fun v : V => ‖v‖))
      (measurable_const (a := (1:ℝ)))).inter (measurableSet_lt
        (show Measurable (fun v : V => t*‖v‖) by fun_prop)
        (show Measurable (fun v : V => v 0) by fun_prop))
  rw [← velocity_map.measure_preimage hm.nullMeasurableSet]
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply (velocity_map.measurable hm),← disk_integral ht,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem hz,diskSq,← disk_volume (cone_section_nonneg ht hz)]
    congr 1
    ext p
    exact cone_section ht hz p.1 p.2
  · rw [indicator_of_notMem hz]
    convert measure_empty (μ := (volume : Measure (ℝ × ℝ))) using 2
    exact eq_empty_iff_forall_notMem.mpr fun p => cone_section_empty ht.1 hz p.1 p.2

theorem angular_tail {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    angular {w : Direction | t < w.val 0} = ENNReal.ofReal ((1-t)/2) := by
  have hm : MeasurableSet {w : Direction | t < w.val 0} :=
    measurableSet_lt measurable_const (by fun_prop)
  unfold angular
  rw [smul_apply,smul_eq_mul,Measure.toSphere_apply' _ hm,cone_eq ht.1,cone_volume ht,
    Measure.toSphere_apply_univ,EuclideanSpace.volume_ball_fin_three]
  have hh : 0 < π*4/3 := by positivity
  have hd : (Module.finrank ℝ V : ℝ≥0∞) ≠ 0 := by simp [V]
  rw [ENNReal.ofReal_one,one_pow,one_mul,
    show (1-t)*2*π/3 = (π*4/3)*((1-t)/2) by ring,
    ENNReal.ofReal_mul hh.le,← mul_assoc (Module.finrank ℝ V : ℝ≥0∞),
    ← mul_assoc,ENNReal.inv_mul_cancel (mul_ne_zero hd (ENNReal.ofReal_pos.mpr hh).ne')
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top),one_mul]

end
end Column.Slab
