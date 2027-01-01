-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapePower
public import Column.GeneralBounds

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

open Rates Versions
variable {g θ a p m Q q r t c : ℝ} {f : Gas}

theorem solution_at (hf : Solution f g θ a p) (t : ℝ) :
    Measurable (val f t) :=
  hf.measurable.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem product_bound (hf : Global f g θ a p) (ht : 0 ≤ t) {H : ℝ → ℝ} (hH : Measurable H)
    (hd : dominated f g θ m t H) : ∀ᵐ z ∂space,
      0 ≤ f t z.1 z.2 ∧ |errorAt f m g θ t z| ≤ H (energy g z.1 z.2) := by
  obtain ⟨F,hF,h⟩ := hf.borel
  have hh := h t ht
  have hprod : ∀ᵐ z ∂space, |val F t z - barometric m g θ (energy g z.1 z.2)| ≤
      H (energy g z.1 z.2) := by
    have hm : MeasurableSet {z : Point | |val F t z - barometric m g θ (energy g z.1 z.2)| ≤
        H (energy g z.1 z.2)} := by
      apply measurableSet_le
      · have := solution_at hF t
        unfold barometric energy
        fun_prop
      · exact hH.comp (by unfold energy; fun_prop)
    unfold space
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [pointwise_ae hh,hd] with x hx hdx hpos
    filter_upwards [hx hpos,hdx hpos] with v hv hdv
    simpa only [val,hv] using hdv
  filter_upwards [hh,hprod] with z hz hd'
  simpa only [errorAt,cloud,sub_zero,val,← show F t z.1 z.2 = f t z.1 z.2 from hz] using
    And.intro (hF.nonneg t z.1 z.2) hd'

theorem size_distance (hf : Global f g θ a p) (ht : 0 ≤ t) (m : ℝ) :
    size (errorAt f m g θ t) = comparison f g θ m t := by
  obtain ⟨F,hF,h⟩ := hf.borel
  have hh := h t ht
  rw [← comparison_eq hh]
  let d := fun z : Point => |val F t z - barometric m g θ (energy g z.1 z.2)|
  have hd : Measurable d := by
    have := solution_at hF t
    unfold d barometric energy
    fun_prop
  have he : size (errorAt f m g θ t) = ∫ z, d z ∂space := by
    apply integral_congr_ae
    filter_upwards [hh] with z hz
    simp only [d,val,errorAt,cloud,sub_zero,show F t z.1 z.2 = f t z.1 z.2 from hz]
  have hdm : Measurable (fun z => ENNReal.ofReal (d z)) := ENNReal.measurable_ofReal.comp hd
  rw [he,integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (show ∀ z, 0 ≤ d z from fun _ => abs_nonneg _)) hd.aestronglyMeasurable,
    space,lintegral_prod _ hdm.aemeasurable]
  rfl

end
end Column.Shape
