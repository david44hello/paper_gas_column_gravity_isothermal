-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorInvariants
public import Column.WrapTime
public import Column.LabelIntegral

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Mirror

theorem orbit_meas : Measurable (Function.uncurry orbit) := by
  have hp : Measurable (fun z : ℝ × MirrorLabel => duration z.2.1) := by
    unfold duration
    fun_prop
  exact point_meas.comp (measurable_snd.fst.prodMk
    (wrap_meas.comp (hp.prodMk (measurable_snd.snd.add measurable_fst))))

theorem orbit_at (t : ℝ) : Measurable (orbit t) :=
  orbit_meas.comp (measurable_const.prodMk measurable_id)

theorem label_pos : ∀ᵐ j ∂labels, 0 < j.1.1 := by
  unfold labels
  apply ae_iff.mpr
  apply withDensity_absolutelyContinuous
  exact ae_iff.mp (ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae a_pos))

/-- Rotation by any amount in the phase of a fixed flight preserves
length. The Jacobian of the takeoff parametrization is the takeoff speed. -/
theorem orbit_integral (t : ℝ) {F : Point → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ j, F (orbit t j) ∂labels) = ∫⁻ z, F z ∂space := by
  rw [labels_integral (F := fun j => F (orbit t j)) (hm.comp (orbit_at t)),space,lintegral_prod F hm.aemeasurable,
    ← flight_integral zero_lt_one hm]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro a ha
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro z
  have hq : Measurable (point (a,y,z)) :=
    point_meas.comp (measurable_const.prodMk measurable_id)
  have h := wrap_average (show 0 < 2*a from mul_pos two_pos ha) t
    (measurable_const (a := ENNReal.ofReal a) |>.mul (hm.comp hq))
  simpa only [lift,div_one,orbit,point,duration,Pi.mul_apply,Function.comp_apply] using h

theorem orbit_measure (t : ℝ) : MeasurePreserving (orbit t) labels space := by
  refine ⟨orbit_at t,Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply (orbit_at t) hS]
  have h := orbit_integral t ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS)
  have he : (fun j => S.indicator (fun _ => (1 : ℝ≥0∞)) (orbit t j)) =
      (orbit t ⁻¹' S).indicator (fun _ => 1) := by
    funext j
    by_cases hx : orbit t j ∈ S
    · rw [indicator_of_mem hx,indicator_of_mem (show j ∈ orbit t ⁻¹' S from hx)]
    rw [indicator_of_notMem hx,indicator_of_notMem (show j ∉ orbit t ⁻¹' S from hx)]
  rw [he,lintegral_indicator (hS.preimage (orbit_at t)),lintegral_indicator hS] at h
  simpa using h

end
end Column.Isolated
