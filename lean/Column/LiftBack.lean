-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Physical
public import Mathlib.Tactic

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- A function vanishing almost everywhere has integral zero. -/
private lemma integral_zero_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (h : ∀ᵐ x ∂μ, f x = 0) : ∫⁻ x, f x ∂μ = 0 := by
  have h' : f =ᵐ[μ] fun _ => (0 : ℝ≥0∞) := h
  exact (lintegral_congr_ae h').trans lintegral_zero

/-- The indicator of the complement of a measurable set. -/
private lemma exists_test {P : ℝ × V → Prop} (hm : MeasurableSet {q | P q}) :
    ∃ F : ℝ × V → ℝ≥0∞, Measurable F ∧ (∀ q, P q → F q = 0) ∧
      (∀ q, F q = 0 → P q) := by
  refine ⟨Set.indicator ({q | P q}ᶜ) (fun _ => (1 : ℝ≥0∞)),
    measurable_const.indicator hm.compl, ?_, ?_⟩
  · intro q hq
    simp [Set.indicator, hq]
  · intro q hq
    by_contra hn
    simp [Set.indicator, hn] at hq

theorem lift_back {P : ℝ × V → Prop} (hm : MeasurableSet {q | P q})
    (h : ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ,
      u ∈ Ioo 0 (2*a) → P (height 1 a u, vel a y z u)) :
    ∀ᵐ z ∂Stability.space, P z := by
  obtain ⟨F, hF, hFP, hPF⟩ := exists_test hm
  have hflight : (∫⁻ a in Ioi (0:ℝ), ∫⁻ y : ℝ, ∫⁻ z : ℝ, ∫⁻ u in Ioo 0 (2*a),
      Column.lift 1 a F u y z) = 0 := by
    apply integral_zero_of_ae
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioi] with a ha ha0
    apply integral_zero_of_ae
    filter_upwards [ha (Set.mem_Ioi.mp ha0)] with y hy
    apply integral_zero_of_ae
    filter_upwards [hy] with z hz
    apply integral_zero_of_ae
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem measurableSet_Ioo] with u hu hu0
    change ENNReal.ofReal (a/1) * F (height 1 a u, vel a y z u) = 0
    rw [hFP _ (hu hu0), mul_zero]
  have hphys : (∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, F (x,v)) = 0 :=
    (Column.flight_integral (one_pos : (0:ℝ) < 1) hF).symm.trans hflight
  have hprod : ∫⁻ q, F q ∂Stability.space = 0 := by
    change ∫⁻ q, F q ∂((volume.restrict (Ioi (0:ℝ))).prod (volume : Measure V)) = 0
    exact (lintegral_prod F hF.aemeasurable).trans hphys
  have hzero := (lintegral_eq_zero_iff hF).1 hprod
  filter_upwards [hzero] with q hq
  exact hPF q hq

end
end Column.WallDecay
