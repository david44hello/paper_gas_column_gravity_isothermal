-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem
public import Column.ShapePower

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {m α q : ℝ} {u : History}

theorem Linear.regular (hu : Linear m α u) (hq : 5 < q) (hd : decayBound q u) :
    Regular u := by
  obtain ⟨C, _, hC⟩ := hd
  let g : Point → ℝ := fun z => C * Shape.weight 1 1 q z
  have hg : Integrable g space :=
    (Shape.weight_integrable (g := 1) (θ := 1) zero_lt_one zero_lt_one hq).const_mul C
  have hb : ∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space, ‖u t z‖ ≤ g z := by
    intro t ht
    simpa only [g, Shape.weight, div_one, Real.norm_eq_abs] using hC t ht
  have hg₀ : 0 ≤ᵐ[space] g := by
    filter_upwards [hb 0 le_rfl] with z hz
    exact (norm_nonneg (u 0 z)).trans hz
  have hslice : ∀ t : ℝ, t ≤ 0 → Integrable (u t) space := by
    intro t ht
    exact hg.mono' (hu.slice t).aestronglyMeasurable (hb t ht)
  refine ⟨hslice, ?_⟩
  intro x
  have : SFinite space := by
    unfold Stability.space
    infer_instance
  have : IsFiniteMeasure (clock x.width) := by
    unfold clock
    split <;> infer_instance
  have hm : StronglyMeasurable (fun t : ℝ => ∫ z in x.area, u t z ∂space) :=
    hu.measurable.stronglyMeasurable.integral_prod_right
  have htrans : Measurable (fun s : ℝ => s + x.stop.val) :=
    measurable_id.add measurable_const
  have hsp : StronglyMeasurable (spatial u x) :=
    hm.comp_measurable htrans
  have hconst : Integrable (fun _ : ℝ => ∫ z, g z ∂space) (clock x.width) :=
    integrable_const _
  refine hconst.mono' hsp.aestronglyMeasurable ?_
  filter_upwards [clock_past x] with s hs
  change ‖∫ z in x.area, u (s + x.stop.val) z ∂space‖ ≤ ∫ z, g z ∂space
  calc
    _ ≤ ∫ z in x.area, ‖u (s + x.stop.val) z‖ ∂space :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z in x.area, g z ∂space :=
      integral_mono_ae (hslice _ hs).norm.integrableOn hg.integrableOn
        (ae_restrict_of_ae (hb _ hs))
    _ ≤ ∫ z, g z ∂space :=
      setIntegral_le_integral hg hg₀

end
end Column.Ancient
