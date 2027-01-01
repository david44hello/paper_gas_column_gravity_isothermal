-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightWeight
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open scoped RealInnerProductSpace

private lemma projection_ne_zero_ae (v : Direction) :
    ∀ᵐ w ∂angular, inner ℝ v.val w.val ≠ 0 := by
  have hc : Continuous (fun w : Direction => inner ℝ v.val w.val) :=
    continuous_const.inner continuous_subtypeVal
  have hz : (volume.restrict (Ioc (-1 : ℝ) 1)) ({0} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton (0 : ℝ))]
    exact measure_mono_null inter_subset_left (measure_singleton (0 : ℝ))
  rw [ae_iff]
  simp only [ne_eq, not_not]
  change angular ((fun w : Direction => inner ℝ v.val w.val) ⁻¹' ({0} : Set ℝ)) = 0
  rw [← Measure.map_apply hc.measurable (measurableSet_singleton (0 : ℝ)),
    projection_law, smul_apply, hz, smul_zero]

private lemma scattering_tendsto_of_ne (q : ℝ) (v w : Direction)
    (hw : inner ℝ v.val w.val ≠ 0) :
    Tendsto (fun u : Direction => scattering q u w) (𝓝 v)
      (𝓝 (scattering q v w)) := by
  have hc : Continuous (fun u : Direction => inner ℝ u.val w.val) :=
    continuous_subtypeVal.inner continuous_const
  have ht : Tendsto (fun u : Direction => inner ℝ u.val w.val) (𝓝 v)
      (𝓝 (inner ℝ v.val w.val)) := hc.tendsto v
  rcases lt_or_gt_of_ne hw with hn | hp
  · have hv : scattering q v w = 0 := by
      simp only [scattering, ite_eq_right (not_lt.mpr hn.le)]
    rw [hv]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (Iio_mem_nhds hn)] with u hu
    have hu' : inner ℝ u.val w.val < 0 := hu
    simp only [scattering, ite_eq_right (not_lt.mpr hu'.le)]
  · have hv : scattering q v w =
        8 * exp (log (inner ℝ v.val w.val) * (q - 3)) := by
      simp only [scattering, ite_eq_left hp, Real.rpow_def_of_pos hp]
    have hprod : Tendsto
        (fun u : Direction => log (inner ℝ u.val w.val) * (q - 3))
        (𝓝 v) (𝓝 (log (inner ℝ v.val w.val) * (q - 3))) :=
      (ht.log hp.ne').mul tendsto_const_nhds
    have hexp : Tendsto
        (fun u : Direction => Real.exp (log (inner ℝ u.val w.val) * (q - 3)))
        (𝓝 v) (𝓝 (Real.exp (log (inner ℝ v.val w.val) * (q - 3)))) :=
      (Real.continuous_exp.tendsto _).comp hprod
    have hlim : Tendsto
        (fun u : Direction => 8 * exp (log (inner ℝ u.val w.val) * (q - 3)))
        (𝓝 v) (𝓝 (8 * exp (log (inner ℝ v.val w.val) * (q - 3)))) :=
      tendsto_const_nhds.mul hexp
    rw [hv]
    refine hlim.congr' ?_
    filter_upwards [ht.eventually (Ioi_mem_nhds hp)] with u hu
    have hu' : 0 < inner ℝ u.val w.val := hu
    simp only [scattering, ite_eq_left hu', Real.rpow_def_of_pos hu']

private lemma scattering_min_bound (q : ℝ) (u v w : Direction) :
    ‖min (scattering q u w) (scattering q v w)‖ ≤ scattering q v w := by
  rw [Real.norm_eq_abs, abs_of_nonneg
    (le_min (scattering_nonneg q u w) (scattering_nonneg q v w))]
  exact min_le_right _ _

private lemma scattering_min_integrable {q : ℝ} (hq : 2 < q) (u v : Direction) :
    Integrable (fun w => min (scattering q u w) (scattering q v w)) angular := by
  refine (scattering_integral hq v).1.mono' ?_ ?_
  · exact ((measurable_scattering q u).min
      (measurable_scattering q v)).aestronglyMeasurable
  · exact ae_of_all _ (fun w => scattering_min_bound q u v w)

private lemma scattering_min_tendsto {q : ℝ} (hq : 2 < q) (v : Direction) :
    Tendsto (fun u : Direction =>
      ∫ w, min (scattering q u w) (scattering q v w) ∂angular)
      (𝓝 v) (𝓝 (∫ w, scattering q v w ∂angular)) := by
  refine tendsto_integral_filter_of_dominated_convergence (scattering q v)
    ?_ ?_ (scattering_integral hq v).1 ?_
  · exact Eventually.of_forall fun u =>
      (scattering_min_integrable hq u v).aestronglyMeasurable
  · exact Eventually.of_forall fun u =>
      ae_of_all _ (fun w => scattering_min_bound q u v w)
  · filter_upwards [projection_ne_zero_ae v] with w hw
    have hc : Tendsto (fun _ : Direction => scattering q v w)
        (𝓝 v) (𝓝 (scattering q v w)) := tendsto_const_nhds
    simpa only [min_self] using (scattering_tendsto_of_ne q v w hw).min hc

private lemma abs_sub_min_identity (a b : ℝ) :
    |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring

private lemma scattering_L1_eq {q : ℝ} (hq : 2 < q) (u v : Direction) :
    (∫ w, |scattering q u w - scattering q v w| ∂angular) =
      2 * ((∫ w, scattering q v w ∂angular) -
        ∫ w, min (scattering q u w) (scattering q v w) ∂angular) := by
  obtain ⟨hu, heu⟩ := scattering_integral hq u
  obtain ⟨hv, hev⟩ := scattering_integral hq v
  have hsum : Integrable (fun w => scattering q u w + scattering q v w) angular :=
    hu.add hv
  have hmin : Integrable
      (fun w => 2 * min (scattering q u w) (scattering q v w)) angular :=
    (scattering_min_integrable hq u v).const_mul (2 : ℝ)
  calc
    _ = ∫ w, scattering q u w + scattering q v w -
          2 * min (scattering q u w) (scattering q v w) ∂angular := by
      apply integral_congr_ae
      exact ae_of_all _ fun w => abs_sub_min_identity _ _
    _ = _ := by
      rw [integral_sub hsum hmin, integral_add hu hv, integral_const_mul, heu, hev]
      ring

theorem scattering_L1 {q : ℝ} (hq : 2 < q) (v : Direction) :
    Tendsto (fun u : Direction => ∫ w, |scattering q u w - scattering q v w| ∂angular)
      (𝓝 v) (𝓝 0) := by
  have hm := scattering_min_tendsto hq v
  have hc : Tendsto (fun _ : Direction => ∫ w, scattering q v w ∂angular)
      (𝓝 v) (𝓝 (∫ w, scattering q v w ∂angular)) := tendsto_const_nhds
  simp_rw [scattering_L1_eq hq]
  simpa only [sub_self, mul_zero] using (hc.sub hm).const_mul (2 : ℝ)

end
end Column.Slab
