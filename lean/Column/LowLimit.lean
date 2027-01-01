-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Tactic

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

theorem low_limit {v : State} (hv : Measurable v) (hm : mass v ≠ ⊤) :
    Tendsto (fun κ : ℝ => ∫⁻ z, (if κ ≤ (z.2 0)^2/2 + z.1 then 0
      else ENNReal.ofReal (v z)) ∂space) (𝓝[>] 0) (𝓝 0) := by
  -- The vertical energy is a measurable function on phase space.
  have hE : Measurable (fun z : Point => (z.2 0)^2/2 + z.1) := by
    have hc : Continuous (fun z : Point => (z.2 0)^2/2 + z.1) := by fun_prop
    exact hc.measurable
  -- Almost every point has positive height.
  have hpos : ∀ᵐ z : Point ∂space, 0 < z.1 :=
    (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ)))
      (ν := (volume : Measure V))).ae (ae_restrict_mem measurableSet_Ioi)
  have hfin : ∫⁻ z : Point, ENNReal.ofReal (v z) ∂space ≠ ⊤ := hm
  have hmeas : ∀ κ : ℝ, Measurable (fun z : Point =>
      (if κ ≤ (z.2 0)^2/2 + z.1 then (0:ℝ≥0∞) else ENNReal.ofReal (v z))) := by
    intro κ
    exact Measurable.ite (measurableSet_le measurable_const hE) measurable_const
      hv.ennreal_ofReal
  have hbound : ∀ (κ : ℝ) (z : Point),
      (if κ ≤ (z.2 0)^2/2 + z.1 then (0:ℝ≥0∞) else ENNReal.ofReal (v z)) ≤
        ENNReal.ofReal (v z) := by
    intro κ z
    split_ifs <;> simp
  -- At positive height the integrand vanishes for all small thresholds.
  have hlim : ∀ᵐ z : Point ∂space, Tendsto (fun κ : ℝ =>
      (if κ ≤ (z.2 0)^2/2 + z.1 then (0:ℝ≥0∞) else ENNReal.ofReal (v z)))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
    filter_upwards [hpos] with z hz
    have hzE : 0 < (z.2 0)^2/2 + z.1 :=
      add_pos_of_nonneg_of_pos (by positivity) hz
    have hev : ∀ᶠ κ : ℝ in 𝓝[>] (0:ℝ), κ ≤ (z.2 0)^2/2 + z.1 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hzE)] with κ hκ
      exact le_of_lt hκ
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with κ hκ
    exact (ite_eq_left hκ).symm
  have h : Tendsto (fun κ : ℝ => ∫⁻ z : Point,
      (if κ ≤ (z.2 0)^2/2 + z.1 then (0:ℝ≥0∞) else ENNReal.ofReal (v z)) ∂space)
      (𝓝[>] (0:ℝ)) (𝓝 (∫⁻ _z : Point, (0:ℝ≥0∞) ∂space)) :=
    tendsto_lintegral_filter_of_dominated_convergence
      (fun z : Point => ENNReal.ofReal (v z))
      (Eventually.of_forall hmeas)
      (Eventually.of_forall fun κ => Eventually.of_forall (hbound κ))
      hfin hlim
  have h0 : ∫⁻ _z : Point, (0:ℝ≥0∞) ∂space = 0 := lintegral_zero
  rw [h0] at h
  exact h

end
end Column.Isolated
