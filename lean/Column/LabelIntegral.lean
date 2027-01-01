-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorTrack

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem labels_integral {F : MirrorLabel → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ j, F j ∂labels) =
      ∫⁻ a in Ioi (0:ℝ), ∫⁻ y : ℝ, ∫⁻ z : ℝ, ∫⁻ u in Ioo 0 (2*a),
        ENNReal.ofReal a * F ((a,y,z),u) := by
  let s : Set MirrorLabel := {j | j.2 ∈ Ioo 0 (duration j.1)}
  have hs : MeasurableSet s := by
    change MeasurableSet ({j : MirrorLabel | 0 < j.2} ∩
      {j : MirrorLabel | j.2 < duration j.1})
    apply MeasurableSet.inter
    · exact measurableSet_lt measurable_const measurable_snd
    · apply measurableSet_lt measurable_snd
      unfold duration
      fun_prop
  let w : MirrorLabel → ℝ≥0∞ := fun j => ENNReal.ofReal j.1.1
  have hw : Measurable w := by
    unfold w
    fun_prop
  let G := s.indicator (fun j => w j * F j)
  have hG : Measurable G := (hw.mul hm).indicator hs
  have hH : Measurable (fun q : Ray => ∫⁻ u : ℝ, G (q,u)) := by
    exact hG.lintegral_prod_right'
  calc
    (∫⁻ j, F j ∂labels) =
        ∫⁻ j in s, w j * F j ∂rays.prod volume := by
      change (∫⁻ j, F j ∂((rays.prod volume).restrict s).withDensity w) = _
      apply lintegral_withDensity_eq_lintegral_mul <;> assumption
    _ = ∫⁻ j, G j ∂rays.prod volume := by
      unfold G
      rw [lintegral_indicator hs]
    _ = _ := by
      rw [lintegral_prod _ hG.aemeasurable]
      unfold rays
      rw [lintegral_prod _ hH.aemeasurable]
      refine lintegral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp only
      have ha : Measurable (fun p : ℝ × ℝ => ∫⁻ u : ℝ, G ((a,p),u)) :=
        hH.comp (show Measurable (fun p : ℝ × ℝ => (a,p)) by fun_prop)
      rw [lintegral_prod _ ha.aemeasurable]
      refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
      refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Ioo 0 (2*a)
      · have hu' : ((a,y,z),u) ∈ s := hu
        simp only [G, Set.indicator_of_mem hu', Set.indicator_of_mem hu, w]
      · have hu' : ((a,y,z),u) ∉ s := hu
        simp only [G, Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]

end
end Column.Isolated
