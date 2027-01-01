-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SpeedBox

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

theorem band_gate {A H : ℝ} (hA : 1 ≤ A) (hH : H ∈ Ioc (0:ℝ) A) :
    Integrable (gate A H) rays ∧ (∫ q, gate A H q ∂rays) ≤ 18*A^2*H^2 := by
  let B := speedBox (-3*A) (3*A) H
  let s := plus ⁻¹' B
  let F : Ray → ℝ := s.indicator (fun _ : Ray => 3*A)
  have hp : Measurable (fun q : Ray => point q 0) :=
    point_meas.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (gate A H) := measurable_fst.mul ((bandMark_meas A H).comp hp)
  have hB : MeasurableSet B := speedBox_meas _ _ _
  have hs : MeasurableSet s := plus_meas hB
  have hμ : rays s ≤ volume B := by
    refine (rays_le s).trans_eq ?_
    rw [← full_plus.map_eq,Measure.map_apply plus_meas hB]
  have hf : volume B < ⊤ := box_finite _ _ _
  have hi : Integrable F rays := (integrable_indicator_iff hs).mpr
    (integrableOn_const (hμ.trans_lt hf).ne)
  have hdom (q : Ray) : gate A H q ≤ F q := by
    by_cases h : point q 0 ∈ strip A H
    · have hz : point q 0 = (0,plus q) := by simp [point,height,plus,wallSpeed]
      obtain ⟨hb,hn⟩ := in_speedBox hA le_rfl (show ((0:ℝ),plus q) ∈ strip A H by rwa [← hz])
      rw [gate,bandMark,indicator_of_mem h,mul_one]
      unfold F
      rw [indicator_of_mem (show q ∈ s from hb)]
      exact (speed_le q).trans hn
    rw [gate,bandMark,indicator_of_notMem h,mul_zero]
    exact indicator_nonneg (fun _ _ => by linarith : ∀ _ ∈ s, (0:ℝ) ≤ 3*A) q
  have hg : Integrable (gate A H) rays := by
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [a_pos] with q hq
    rw [Real.norm_of_nonneg (show 0 ≤ gate A H q from
      mul_nonneg hq.le (bandMark_nonneg _ _ _))]
    exact hdom q
  refine ⟨hg,(integral_mono hg hi hdom).trans ?_⟩
  unfold F
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hf.ne hμ)
    (by linarith : 0 ≤ 3*A)) ?_
  rw [← measureReal_def,box_real (by linarith) hH.1.le]
  exact le_of_eq (by ring)

end
end Column.HTheorem
