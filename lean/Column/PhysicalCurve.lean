-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SurvivalScalar
public import Column.ThinInterpolation

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {B : Operators} {α m q : ℝ}

theorem survival_estimates (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (x : Site) :
    ∀ᵐ w ∂angular, 1-α/(1-exp (-2*m)) ≤ survival α m x w ∧
      survival α m x w < 1 ∧ survival α m x w ≤ grazingBound (2*m/α) (w.val 0) := by
  filter_upwards [ae_vertical] with w hw
  obtain ⟨hd,hD⟩ := hit_bounds x hw
  have H : 1-α/(1-exp (-2*m)) ≤ survival α m x w ∧
      survival α m x w < 1 ∧ survival α m x w ≤ m*hitPeriod w/α := by
    rw [survival_exact ha hm x hw]
    exact survival_scalar ha hm hd hD
  rw [grazingBound,ite_eq_right hw]
  refine ⟨H.1,H.2.1,le_min H.2.1.le (H.2.2.trans_eq ?_)⟩
  unfold hitPeriod
  ring

theorem realizes.upper (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) : physicalRadius B α m q < 4/(q-2) :=
  h.strict_upper ha hm hq fun x => (survival_estimates ha hm x).mono fun _ hw => hw.2.1

theorem realizes.lower (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q) :
    4/(q-2)*(1-α/(1-exp (-2*m))) ≤ physicalRadius B α m q :=
  h.row_lower ha hm hq fun x => (survival_estimates ha hm x).mono fun _ hw => hw.1

theorem realizes.right (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) :
    physicalRadius B α m 6 < 1 := by
  have he := h.upper ha hm (by norm_num : (2:ℝ) < 6)
  norm_num at he
  exact he

theorem realizes.curve (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) :
    Curve (physicalRadius B α m) :=
  ⟨fun _ hq => h.pos ha hm hq,h.convex ha hm,h.decreasing ha hm,h.left_bound ha hm,
    h.right ha hm⟩

theorem realizes.grazing_le (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q)
    {c : ℝ} (hc : ∀ v, (∫ w, scattering q v w * grazingBound (2*m/α) (w.val 0) ∂angular) ≤ c) :
    physicalRadius B α m q ≤ c :=
  h.row_upper ha hm hq (fun x => (survival_estimates ha hm x).mono fun _ hw => hw.2.2) hc

theorem realizes.three_bound (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) :
    physicalRadius B α m 3 ≤
      8 * ∫ w : Direction, grazingBound (2*m/α) (w.val 0) ∂angular := by
  let _ := Column.angular_prob
  have ha' := ha.1
  have hb := grazing_bounds (by positivity : 0 ≤ 2*m/α)
  have hg : Measurable (fun w : Direction => grazingBound (2*m/α) (w.val 0)) :=
    (grazing_meas _).comp (show Measurable (fun w : Direction => w.val 0) by fun_prop)
  have hi : Integrable (fun w : Direction => grazingBound (2*m/α) (w.val 0)) angular := by
    refine (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (hb _).1]
    exact (hb _).2
  have hq : (2:ℝ) < 3 := by norm_num
  apply h.grazing_le ha hm hq
  intro v
  rw [← integral_const_mul]
  apply integral_mono (weighted_scattering hq hg (fun w => hb _)) (hi.const_mul _)
  intro w
  exact mul_le_mul_of_nonneg_right (scattering_three _ _) (hb _).1

end
end Column.Slab
