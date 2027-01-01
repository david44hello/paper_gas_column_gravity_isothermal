-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FreeIntegral

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem sample_measurable (x : Site) (F : C(Site,ℂ)) :
    Measurable (fun y => F (previous x y)) :=
  F.continuous.measurable.comp (measurable_previous x)

private theorem sample_integrable {α m q : ℝ} (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) (F : C(Site,ℂ)) (x : Site) :
    Integrable (fun y => (density α m q x y : ℂ) * F (previous x y)) drawMeasure := by
  exact (as_source F).integrable ha hm hq x

theorem operator_from_integral {α m q : ℝ} (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hq : 2 < q) (hc : ∀ F : C(Site,ℂ), Continuous (fun x =>
      ∫ y, (density α m q x y : ℂ) * F (previous x y) ∂drawMeasure))
    (hb : ∀ F : C(Site,ℂ), ∀ x, ‖∫ y, (density α m q x y : ℂ) * F (previous x y) ∂drawMeasure‖ ≤
      (4/(q-2)/m) * ‖F‖) :
    ∃ A : Action Site, Represents drawMeasure previous (density α m q) A := by
  let L : C(Site,ℂ) →ₗ[ℂ] C(Site,ℂ) :=
    { toFun := fun F =>
        ⟨fun x => ∫ y, (density α m q x y : ℂ) * F (previous x y) ∂drawMeasure,
          hc F⟩
      map_add' := by
        intro F G
        apply ContinuousMap.ext
        intro x
        change (∫ y, (density α m q x y : ℂ) *
            (F (previous x y) + G (previous x y)) ∂drawMeasure) =
          (∫ y, (density α m q x y : ℂ) * F (previous x y) ∂drawMeasure) +
          (∫ y, (density α m q x y : ℂ) * G (previous x y) ∂drawMeasure)
        rw [← integral_add (sample_integrable ha hm hq F x)
          (sample_integrable ha hm hq G x)]
        exact integral_congr_ae (Eventually.of_forall fun y => mul_add _ _ _)
      map_smul' := by
        intro c F
        apply ContinuousMap.ext
        intro x
        change (∫ y, (density α m q x y : ℂ) *
            (c * F (previous x y)) ∂drawMeasure) =
          c * (∫ y, (density α m q x y : ℂ) * F (previous x y) ∂drawMeasure)
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _) }
  have hL : ∀ F : C(Site,ℂ), ‖L F‖ ≤ (4/(q-2)/m) * ‖F‖ := by
    intro F
    rw [ContinuousMap.norm_le_of_nonempty]
    exact hb F
  refine ⟨L.mkContinuous (4/(q-2)/m) hL, ?_⟩
  exact
    { sample := sample_measurable
      positive := fun x => Eventually.of_forall (density_nonneg ha.2 m q x)
      finite := density_integrable ha hm hq
      apply := fun F x => rfl }

end
end Column.Slab
