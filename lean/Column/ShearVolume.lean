-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Transport

@[expose] public section
namespace Column.Falling
open MeasureTheory Filter Set Real
open scoped ENNReal Topology ContDiff
noncomputable section

private def shearEquiv : Event ≃ᵐ Event where
  toFun := shear
  invFun := fun p => (p.1, p.2.1 - p.1 * p.2.2 0, p.2.2)
  left_inv := by
    rintro ⟨t, b, v⟩
    simp [shear]
  right_inv := by
    rintro ⟨t, x, v⟩
    simp [shear]
  measurable_toFun := by
    change Measurable (fun p : Event => (p.1, p.2.1 + p.1 * p.2.2 0, p.2.2))
    apply Continuous.measurable
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : Event => (p.1, p.2.1 - p.1 * p.2.2 0, p.2.2))
    apply Continuous.measurable
    fun_prop

theorem shear_preserving : MeasurePreserving shear volume volume := by
  have hm : Measurable shear := shearEquiv.measurable
  refine ⟨hm, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs]
  change ((volume : Measure ℝ).prod (volume : Measure Label)) (shear ⁻¹' s) =
    ((volume : Measure ℝ).prod (volume : Measure Label)) s
  rw [Measure.prod_apply (hs.preimage hm), Measure.prod_apply hs]
  refine lintegral_congr_ae (Eventually.of_forall fun t => ?_)
  have ht : Measurable (Prod.mk t : Label → Event) := by
    fun_prop
  change ((volume : Measure ℝ).prod (volume : Measure V))
      (Prod.mk t ⁻¹' (shear ⁻¹' s)) =
    ((volume : Measure ℝ).prod (volume : Measure V)) (Prod.mk t ⁻¹' s)
  rw [Measure.prod_apply_symm ((hs.preimage hm).preimage ht),
    Measure.prod_apply_symm (hs.preimage ht)]
  refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
  let u : Set ℝ := (fun b : ℝ => (t, b, v)) ⁻¹' s
  have hu : MeasurableSet u := by
    exact hs.preimage (show Measurable (fun b : ℝ => (t, b, v)) by fun_prop)
  have htranslate : MeasurePreserving (fun b : ℝ => b + t * v 0)
      volume volume := by
    apply measurePreserving_add_right
  change volume ((fun b : ℝ => b + t * v 0) ⁻¹' u) = volume u
  rw [← Measure.map_apply htranslate.measurable hu, htranslate.map_eq]

theorem shear_embedding : MeasurableEmbedding shear := by
  exact shearEquiv.measurableEmbedding

end
end Column.Falling
