-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.DriftMoment
public import Column.MeanDerivative
public import Column.CloudTilt

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {g θ m : ℝ}

theorem cloud_nonneg (hg : 0 < g) (ht : 0 < θ) (hm : 0 < m) (w : V) (z : Point) :
    0 ≤ cloud m g θ w z := by
  unfold cloud barometric
  positivity

theorem cloud_integral (hg : 0 < g) (ht : 0 < θ) (hm : 0 < m)
    (hM : mass (cloud m g θ 0) = ENNReal.ofReal m) :
    Integrable (cloud m g θ 0) space ∧ (∫ z, cloud m g θ 0 z ∂space) = m := by
  have hn := Eventually.of_forall (f := ae space) (cloud_nonneg hg ht hm 0)
  have hi : Integrable (cloud m g θ 0) space := by
    refine ⟨(cloud_meas _ _ _ _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
    exact lt_of_eq_of_lt hM ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable]
  exact (congrArg ENNReal.toReal hM).trans (ENNReal.toReal_ofReal hm.le)

theorem zero_drift (hg : 0 < g) (ht : 0 < θ) (hm : 0 < m)
    (hM : ∀ s : ℝ, 0 < s → mass (cloud m g s 0) = ENNReal.ofReal m) :
    amount g (cloud m g θ 0) = ENNReal.ofReal (m*(5/2*θ)) := by
  obtain ⟨hi, hm'⟩ := cloud_integral hg ht hm (hM θ ht)
  have hpos := (Eventually.of_forall (f := ae space) (cloud_nonneg hg ht hm 0)).and (positive hg)
  have htilt (s : ℝ) (hs : s < 1) :
      Integrable (fun z => exp (s * E g z / θ) * cloud m g θ 0 z) space ∧
      (∫ z, exp (s * E g z / θ) * cloud m g θ 0 z ∂space) = m*(1-s)^(-(5:ℝ)/2) := by
    have hs' := div_pos ht (sub_pos.mpr hs)
    obtain ⟨hi',hm''⟩ := cloud_integral hg hs' hm (hM _ hs')
    simp_rw [cloud_tilt ht hs]
    refine ⟨hi'.const_mul _,?_⟩
    rw [integral_const_mul,hm'',mul_comm]
  obtain ⟨hfi,hfv⟩ := mean_from_tilt ht hi hm' hpos (E_meas _) htilt
  unfold amount
  rw [← ofReal_integral_eq_lintegral_ofReal hfi
    (hpos.mono fun _ hh => mul_nonneg hh.2 hh.1), hfv]

end
end Column.Isolated
