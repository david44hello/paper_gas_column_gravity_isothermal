-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.OddEnergy

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {a m q r : ℝ} {F : C(Site,ℝ)}

theorem mode.transport_unit (h : mode a m q r F) (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (x : ℝ) (w : Direction) : |transport a m F x w| ≤ 1 :=
  (transport_bound ha hm _ _ _).trans_eq h.1

theorem mode.mass_relation (h : mode a m q 1 F) (ha : a ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 5 ≤ q) : avg (sourceAt F) = 4/(q-2)*avg (transport a m F) := by
  rw [(source_regular F).avg_height,(transport_regular ha hm F).avg_height,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he := gain_integral hq (transport_meas_direction ha hm F x) (h.transport_unit ha hm x)
  simpa only [h.gain ha hm (by linarith : 2 < q),one_mul] using he

private theorem mode.positive_slice (h : mode a m q 1 F) :
    ∃ v : Direction, 0 < ∫ x in Ioc (0:ℝ) 1, sourceAt F x v := by
  have hn : ∃ y, 0 < F y := by
    by_contra! hle
    have he : F = 0 := ContinuousMap.ext fun y => le_antisymm (hle y) (h.2.1 y)
    have hh := h.1
    rw [he,norm_zero] at hh
    exact zero_ne_one hh
  obtain ⟨⟨x,v⟩,hp⟩ := hn
  have he : clipped x.val = x := Subtype.ext (clip_eq x.property)
  have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0:ℝ)) (g := fun z => sourceAt F z v) zero_lt_one
    continuousOn_const (sourceAt_cont F v).continuousOn
    (fun z _ => h.2.1 _) ⟨x.val,x.property,by simpa [sourceAt,he] using hp⟩
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    integral_zero] at hh
  exact ⟨v,hh⟩

theorem mode.positive_mass (h : mode a m q 1 F) (ha : a ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 5 ≤ q) : 0 < avg (transport a m F) := by
  obtain ⟨v,hv⟩ := h.positive_slice
  have hb : (∫ x in Ioc (0:ℝ) 1, sourceAt F x v) ≤ 8*avg (transport a m F) := by
    have hr := transport_regular ha hm F
    rw [hr.avg_height,← integral_const_mul]
    refine integral_mono ((sourceAt_cont F v).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Integrable.const_mul hr.height_int _) (fun x => ?_)
    have hq' : 2 < q := by linarith
    have he := h.gain ha hm hq' x v
    rw [one_mul] at he
    change sourceAt F x v ≤ 8 * (∫ w, transport a m F x w ∂angular)
    rw [← he,← integral_const_mul]
    have hn := transport_nonneg ha hm h.2.1 x
    refine integral_mono (weighted_scattering hq' (hr.slice_meas x)
      (fun w => ⟨hn w,(le_abs_self _).trans (h.transport_unit ha hm x w)⟩))
      ((hr.slice_int x).const_mul 8) (fun w => ?_)
    exact mul_le_mul_of_nonneg_right
      ((scattering_anti (by linarith : 3 ≤ q) v w).trans (scattering_three v w)) (hn w)
  exact pos_of_mul_pos_right (hv.trans_le hb) (by norm_num)

theorem mode.energy_pos (h : mode a m q 1 F) (ha : a ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : q ∈ Ico (5:ℝ) 6) :
    0 < avg (transport a m F * (sourceAt F-transport a m F)) := by
  have hp := h.positive_mass ha hm hq.1
  have hl : 1 < 4/(q-2) := (lt_div_iff₀ (by linarith [hq.1] : 0 < q-2)).mpr
    (by linarith [hq.2])
  have hb := flux_balance ha hm F
  rw [h.mass_relation ha hm hq.1] at hb
  have hneg : flux (transport a m F 0) < 0 := by
    have hh := mul_pos hm (sub_pos.mpr (lt_mul_of_one_lt_left hp hl))
    linarith
  have hs := wall_positive ha (transport_meas_direction ha hm F 0)
    (fun w => ⟨transport_nonneg ha hm h.2.1 _ _,(le_abs_self _).trans
      (h.transport_unit ha hm 0 w)⟩) (fun w hw => transport_wall F hw) hneg
  apply pos_of_mul_pos_right (a := 2*m) _ (by positivity)
  rw [energy_balance ha hm F]
  exact neg_pos.mpr hs

theorem mode.pair_pos (h : mode a m q 1 F) (ha : a ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : q ∈ Ico (5:ℝ) 6) :
    0 < avg (turn (transport a m F) * (sourceAt F-transport a m F)) := by
  have hr := transport_regular ha hm F
  have hs := (source_regular F).sub hr
  refine (h.energy_pos ha hm hq).trans_le (avg_le (hr.mul hs) (hr.flip.mul hs) ?_)
  intro x
  have hb (v : Direction) : |sourceAt F x v| ≤ 1 := by
    rw [abs_of_nonneg (mode_bound h x v).1]
    exact (mode_bound h x v).2
  exact odd_energy hq.1 (hr.slice_meas x) ((source_regular F).slice_meas x)
    (h.transport_unit ha hm x) hb (fun v => by
      simpa only [one_mul] using h.gain ha hm (by linarith [hq.1] : 2 < q) x v)

end
end Column.Slab
