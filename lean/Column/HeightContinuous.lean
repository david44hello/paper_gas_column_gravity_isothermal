-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TransportData
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma horizontal_path (x : Site) (w : Direction) (hw : w.val 0 = 0)
    (s : ℝ) :
    contacts x (w,s) = 0 ∧ previous x (w,s) = (x.1,w) := by
  have hx : x.1.val ∈ Icc (0 : ℝ) 1 := x.1.property
  have hc : contacts x (w,s) = 0 := by
    simp [contacts, phase, hw, Nat.ceil_eq_zero]
    linarith [hx.1, hx.2]
  exact ⟨hc,by simp [previous,hw]⟩

private lemma transport_horizontal {a m : ℝ} (hm : 0 < m)
    (F : C(Site,ℝ)) (w : Direction) (hw : w.val 0 = 0) (x : ℝ) :
    transport a m F x w = sourceAt F x w := by
  have hflight (s : ℝ) :
      flightWeight a m (clipped x,w) w s *
        F (previous (clipped x,w) (w,s)) =
      exp (-m*s) * F (clipped x,w) := by
    obtain ⟨hc, hp⟩ := horizontal_path (clipped x,w) w hw s
    rw [flightWeight, hc, pow_zero, one_mul, hp]
  unfold transport sourceAt
  simp_rw [hflight]
  rw [integral_mul_const, flight_tail hm 0, mul_zero, exp_zero,
    ← mul_assoc, one_div, mul_inv_cancel₀ hm.ne', one_mul]

private lemma along_cont_height {a m : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (F : C(Site,ℝ)) (w : Direction) (hw : w.val 0 ≠ 0) :
    Continuous (fun x : ℝ => along a m (liftSource F) (clipped x,w) w) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let B : ℝ → ℝ := fun z =>
    (1-exp (-m*(|(clipped z).val-(clipped x).val|/|w.val 0|)))*(2*‖F‖/m)
  have hval : Continuous (fun z : ℝ => (clipped z).val) :=
    continuous_subtypeVal.comp clipped_cont
  have hB : Continuous B := by
    unfold B
    exact (continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul ((hval.sub continuous_const).abs.div_const
        |w.val 0|)))).mul continuous_const
  have hzero : B x = 0 := by
    simp [B]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs : {z | B z < ε} ∈ 𝓝 x := by
    apply (isOpen_lt hB continuous_const).mem_nhds
    change B x < ε
    rwa [hzero]
  filter_upwards [hs] with z hz
  change B z < ε at hz
  rw [dist_eq_norm]
  exact lt_of_le_of_lt
    ((liftSource_source F).height_bound ha hm (clipped x,w) (clipped z,w) w hw) hz

theorem transport_cont {a m : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (F : C(Site,ℝ)) (w : Direction) : Continuous (fun x : ℝ => transport a m F x w) := by
  by_cases hw : w.val 0 = 0
  · simp_rw [transport_horizontal (a := a) hm F w hw]
    exact sourceAt_cont F w
  · simp_rw [transport_re ha hm F]
    exact continuous_const.mul
      (Complex.continuous_re.comp (along_cont_height ha hm F w hw))

theorem transport_joint {a m : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (F : C(Site,ℝ)) : Measurable (Function.uncurry (transport a m F)) := by
  exact measurable_uncurry_of_continuous_of_measurable (u := transport a m F)
    (transport_cont ha hm F) (transport_meas_direction ha hm F)

end
end Column.Slab
