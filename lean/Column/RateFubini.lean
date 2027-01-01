-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RateKernel

@[expose] public section
namespace Column.Rates
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section

theorem weighted_sections (H : ℝ → ℝ≥0∞) (hm : Measurable H) :
    (∫⁻ v : V, ∫⁻ s in Ioi (1+‖v‖^2), H s) =
      ∫⁻ s in Ioi (1:ℝ), volume {v : V | 1+‖v‖^2 < s} * H s := by
  let F : V → ℝ → ℝ≥0∞ := fun v => (Ioi (1 + ‖v‖ ^ 2)).indicator H
  have hc : Continuous (fun v : V => 1 + ‖v‖ ^ 2) := by
    fun_prop
  have hF : Measurable (Function.uncurry F) := by
    have ho : MeasurableSet {p : V × ℝ | 1 + ‖p.1‖ ^ 2 < p.2} :=
      (isOpen_lt (hc.comp continuous_fst) continuous_snd).measurableSet
    exact (hm.comp measurable_snd).indicator ho
  calc
    _ = ∫⁻ v : V, ∫⁻ s : ℝ, F v s := by
      refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [F, lintegral_indicator measurableSet_Ioi]
    _ = ∫⁻ s : ℝ, ∫⁻ v : V, F v s := by
      apply lintegral_lintegral_swap
      exact hF.aemeasurable
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae (Eventually.of_forall fun s => ?_)
      change (∫⁻ v : V, F v s) = _
      have hv : MeasurableSet {v : V | 1 + ‖v‖ ^ 2 < s} :=
        (isOpen_lt hc continuous_const).measurableSet
      have hsec : (fun v : V => F v s) =
          Set.indicator {v : V | 1 + ‖v‖ ^ 2 < s} (fun _ : V => H s) := by
        funext v
        by_cases h : 1 + ‖v‖ ^ 2 < s <;> simp [F, Set.indicator, h]
      rw [hsec, lintegral_indicator hv, lintegral_const,
        Measure.restrict_apply_univ]
      by_cases hs : 1 < s
      · simp [Set.indicator, hs, mul_comm]
      · have he : {v : V | 1 + ‖v‖ ^ 2 < s} = ∅ := by
          ext v
          have hle : s ≤ 1 + ‖v‖ ^ 2 :=
            (le_of_not_gt hs).trans (le_add_of_nonneg_right (sq_nonneg ‖v‖))
          simp [not_lt_of_ge hle]
        simp [Set.indicator, hs, he]

end
end Column.Rates
