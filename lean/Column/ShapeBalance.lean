-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeTight

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

open Rates Versions
variable {g θ a p m Q q r t c : ℝ} {f : Gas}

theorem solution_mass (hf : Global f g θ a p) (ht : 0 ≤ t) :
    ∫ z, val f t z ∂space = (totalMass f t).toReal := by
  obtain ⟨F,hF,h⟩ := hf.borel
  have hh := h t ht
  have he : totalMass f t = totalMass F t := by
    unfold totalMass density
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (pointwise_ae hh)]
      with x hx he
    apply lintegral_congr_ae
    filter_upwards [he hx] with v hv
    rw [hv]
  have hm := solution_at hF t
  have hp : 0 ≤ᵐ[space] val F t := Eventually.of_forall (fun z => hF.nonneg _ _ _)
  have hdm : Measurable (fun z => ENNReal.ofReal (val F t z)) := ENNReal.measurable_ofReal.comp hm
  rw [integral_congr_ae hh.symm,integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable,
    space,lintegral_prod _ hdm.aemeasurable,he]
  rfl

theorem solution_integrable (hf : Global f g θ a p) (ht : 0 ≤ t)
    (hm : 0 < Slab.initialMass f) (hcons : totalMass f t = totalMass f 0) :
    Integrable (val f t) space := by
  by_contra hn
  have he := solution_mass hf ht
  rw [integral_undef hn,hcons] at he
  exact hm.ne he

theorem error_balance (hf : Global f g θ a p) (hm : 0 < Slab.initialMass f)
    (hcons : ∀ t, 0 ≤ t → totalMass f t = totalMass f 0)
    (hc : 0 < c) (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy g x v/θ)^(-p/2) ≤ f 0 x v) :
    Balanced (errorAt f (Slab.initialMass f) g θ) := by
  have hi := fun t ht => solution_integrable hf ht hm (hcons t ht)
  obtain ⟨hv,hv'⟩ := equilibrium_size hf.gravity hf.temp hm
  have hM : ∫ z, cloud (Slab.initialMass f) g θ 0 z ∂space = Slab.initialMass f := by
    simpa only [size,abs_of_nonneg (cloud_nonneg hf.gravity hf.temp hm 0 _)] using hv'
  obtain ⟨C,hC,hl⟩ := Versions.light_lower hf hm hc h₀
  constructor
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact (hi x hx).sub hv
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    change ∫ z, val f x z - cloud (Slab.initialMass f) g θ 0 z ∂space = 0
    rw [integral_sub (hi x hx) hv,solution_mass hf hx,hcons x hx,hM]
    exact sub_self _
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hx' : 0 < x := by linarith
    rw [size_distance hf hx'.le]
    exact lt_of_lt_of_le (by positivity) (hl x hx)

end
end Column.Shape
