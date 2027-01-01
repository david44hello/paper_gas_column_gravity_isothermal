-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightWeight

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {α m q : ℝ}

def firstHit (x : Site) (w : Direction) : ℝ :=
  (if 0 < w.val 0 then x.1.val else 2-x.1.val) / |w.val 0|

def hitPeriod (w : Direction) : ℝ := 2 / |w.val 0|

theorem hit_bounds (x : Site) {w : Direction} (hw : w.val 0 ≠ 0) :
    firstHit x w ∈ Icc (0:ℝ) (hitPeriod w) ∧ 2 ≤ hitPeriod w := by
  have hp := abs_pos.mpr hw
  have hx := x.1.property
  refine ⟨⟨div_nonneg ?_ hp.le, div_le_div_of_nonneg_right ?_ hp.le⟩,
    (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (by norm_num) (vertical_le _))⟩
  all_goals split <;> linarith [hx.1,hx.2]

theorem contacts_eq (x : Site) {w : Direction} (hw : w.val 0 ≠ 0) (s : ℝ) :
    contacts x (w,s) = ⌈(s-firstHit x w)/hitPeriod w⌉₊ := by
  have hp := abs_pos.mpr hw
  unfold contacts firstHit hitPeriod phase
  dsimp only
  congr 1
  field_simp
  ring

theorem survival_exact (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (x : Site) {w : Direction} (hw : w.val 0 ≠ 0) :
    survival α m x w =
      1-α*exp (-m*firstHit x w)/(1-(1-α)*exp (-m*hitPeriod w)) := by
  obtain ⟨hd,hD⟩ := hit_bounds x hw
  unfold survival flightWeight
  simp only [contacts_eq x hw]
  rw [flight_loss hm ha hd.1 (by linarith : 0 < hitPeriod w),mul_div_cancel₀ _ hm.ne']

theorem ae_vertical : ∀ᵐ w ∂angular, w.val 0 ≠ 0 := by
  rw [ae_iff]
  have hm : Measurable (fun w : Direction => w.val 0) := by fun_prop
  have he := Measure.map_apply (μ := angular) hm (measurableSet_singleton (0:ℝ))
  rw [vertical_law,smul_apply,smul_eq_mul,measure_singleton,mul_zero] at he
  simpa [Set.preimage] using he.symm

theorem weighted_scattering {v : Direction} (hq : 2 < q) {f : Direction → ℝ}
    (hf : Measurable f) (hb : ∀ w, f w ∈ Icc (0:ℝ) 1) :
    Integrable (fun w => scattering q v w * f w) angular := by
  refine (scattering_integral hq v).1.mono'
    ((measurable_scattering q v).mul hf).aestronglyMeasurable ?_
  filter_upwards with w
  have hs := scattering_nonneg q v w
  rw [Real.norm_of_nonneg (mul_nonneg hs (hb w).1)]
  exact mul_le_of_le_one_right hs (hb w).2

theorem grazing_meas (c : ℝ) : Measurable (grazingBound c) := by
  unfold grazingBound
  apply Measurable.ite
  · exact measurableSet_singleton _
  · exact measurable_const
  · exact measurable_const.min (measurable_const.div (show Measurable (fun z : ℝ => |z|) from continuous_abs.measurable))

theorem grazing_bounds {c : ℝ} (hc : 0 ≤ c) (z : ℝ) : grazingBound c z ∈ Icc (0:ℝ) 1 := by
  unfold grazingBound
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨le_min zero_le_one (div_nonneg hc (abs_nonneg _)),min_le_left _ _⟩

theorem grazing_even (c z : ℝ) : grazingBound c (-z) = grazingBound c z := by
  simp [grazingBound]

end
end Column.Slab
