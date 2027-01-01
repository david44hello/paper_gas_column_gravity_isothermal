-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalWall
public import Column.ThermalRate
public import Column.ThermalPair
public import Column.PastSpace
public import Column.IsolatedLimit

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {m q α : ℝ}

theorem thermal_flight (hm : 0 < m) (a y z d : ℝ) :
    onFlight m (fixed (cloud m 1 1 0)) a y z d := by
  have he : ray (fixed (cloud m 1 1 0)) a y z d =
      fun _ => barometric m 1 1 (shell a y z) := by
    funext s
    simp only [ray,value,fixed,cloud,sub_zero,energy_flight zero_lt_one]
  have hM : value (fixed (cloud m 1 1 0)) a d =
      fun s => background m (height 1 a s) := by
    funext s v
    simp only [value,fixed,cloud,sub_zero,background]
  intro l r _ _ _ _
  rw [he,hM]
  refine ⟨contDiffOn_const.absolutelyContinuousOnInterval,?_⟩
  filter_upwards with s
  intro _
  obtain ⟨hf,hc⟩ := thermal_pair m (height 1 a s) (vel a y z s) (thermal_rate hm _ _)
  refine ⟨hf,?_⟩
  rw [hc]
  exact hasDerivAt_const _ _

theorem thermal_linear (hm : 0 < m) (α : ℝ) : Linear m α (fixed (cloud m 1 1 0)) := by
  refine ⟨(cloud_meas _ _ _ _).comp measurable_snd,?_⟩
  filter_upwards with a
  intro _
  filter_upwards with y
  filter_upwards with z
  filter_upwards with d
  exact ⟨thermal_wall hm α a y z d,thermal_flight hm a y z d⟩

theorem thermal_decay (hm : 0 < m) (hq : 0 < q) :
    decayBound q (fixed (cloud m 1 1 0)) := by
  obtain ⟨C,hC,he⟩ := gaussian_envelope zero_lt_one zero_lt_one hm hq
  refine ⟨C,hC.le,fun t _ => ?_⟩
  filter_upwards [Shape.space_pos] with z hz
  rw [fixed,abs_of_nonneg (cloud_nonneg zero_lt_one zero_lt_one hm _ _)]
  simp only [cloud,sub_zero]
  convert he _ hz z.2 using 2
  rw [show 1 + 2 * energy 1 z.1 z.2 = 1+2*1*z.1+‖z.2‖^2 by unfold energy; ring]

theorem thermal_mass (hm : 0 < m) :
    massLaw m (fixed (cloud m 1 1 0)) := by
  have he := (cloud_integral zero_lt_one zero_lt_one hm
    (cloud_mass_zero zero_lt_one hm zero_lt_one)).2
  exact Eventually.of_forall fun _ _ => he

/-- This nonzero solution of the unrestricted linearized problem has
positive mass. The cascade class imposes zero mass. -/
theorem thermal_witness (hm : 0 < m) (α : ℝ) (hq : 5 < q) :
    ∃ u, Linear m α u ∧ decayBound q u ∧ massLaw m u ∧
      ∀ t, 0 < ∫ z, u t z ∂space := by
  refine ⟨_,thermal_linear hm α,thermal_decay hm (by linarith),thermal_mass hm,fun _ => ?_⟩
  exact hm.trans_eq (cloud_integral zero_lt_one zero_lt_one hm
    (cloud_mass_zero zero_lt_one hm zero_lt_one)).2.symm

end
end Column.Ancient
