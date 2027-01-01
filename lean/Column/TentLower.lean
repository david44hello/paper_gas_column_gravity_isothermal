-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.AngularLaw
public import Column.KernelConvex

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {B : Operators} {α m q a b A : ℝ}

theorem tent_integrable (h : realizes B) (hα : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hq : 2 < q) (ha : 0 ≤ a) (ha' : a < 1/2) (x : Site) :
    Integrable (fun y => density α m q x y * tent a (previous x y)) drawMeasure := by
  have hi := (h α hα m hm q hq).finite x
  refine (hi.mul_const (1/2-a)).mono' (hi.aestronglyMeasurable.mul
    ((tent_cont a).measurable.comp (measurable_previous x)).aestronglyMeasurable) ?_
  filter_upwards with y
  have hn := density_nonneg hα.2 m q x y
  rw [Real.norm_of_nonneg (mul_nonneg hn (show 0 ≤ tent a (previous x y) from le_max_left _ _))]
  exact mul_le_mul_of_nonneg_left ((tent_peak ha ha').1 _) hn

theorem realizes.test (h : realizes B) (hα : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hq : 2 < q) (ha : 0 ≤ a) (ha' : a < 1/2) {c : ℝ}
    (hs : ∀ x, c * tent a x ≤ ∫ y, density α m q x y * tent a (previous x y) ∂drawMeasure) :
    c ≤ rad (B α m q) := by
  rcases le_total c 0 with hc|hc
  · exact hc.trans (rad_nonneg _)
  have hw := sub_pos.mpr ha'
  obtain ⟨h₁,x,hx⟩ := tent_peak ha ha'
  apply (h α hα m hm q hq).test_lower hc (fun y => tent a y / (1/2-a))
  · exact fun y => (div_le_one hw).mpr (h₁ y)
  · exact ⟨x,by rw [hx,div_self hw.ne']⟩
  · intro y
    simp only [← mul_div_assoc]
    exact (tent_integrable h hα hm hq ha ha' y).div_const _
  · intro y
    simp only [← mul_div_assoc, integral_div]
    exact div_le_div_of_nonneg_right (hs y) hw.le

theorem realizes.shift_bound (h : realizes B) (hα : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) (hb : 0 < b)
    (hA : b+2*((q-2)*b) ≤ A) (hW : 2*A < 1/2-(q-2)*b) :
    4/(q-2)*(1-exp (-m*b))*(1-A/(1/2-(q-2)*b-A)) ≤ physicalRadius B α m q := by
  obtain ⟨d,hd,ht,hd'⟩ := flight_mean hm hb
  let a := (q-2)*d
  have hq' := sub_pos.mpr hq
  have ha : 0 ≤ a := mul_nonneg hq'.le hd.1
  have ha' : a ≤ (q-2)*b := mul_le_mul_of_nonneg_left hd.2 hq'.le
  have hA' : 0 ≤ A := by linarith
  have haw : a < 1/2 := by linarith
  let L := 1-A/(1/2-a-A)
  have hle : 1-A/(1/2-(q-2)*b-A) ≤ L := by
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left hA' (by linarith) (by linarith)
  have hp : 0 < 1-exp (-m*b) := sub_pos.mpr (exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hm) hb))
  rw [physicalRadius_eq _ _ _ hm]
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4/(q-2)*(1-exp (-m*b)))).trans ?_
  rw [show 4/(q-2)*(1-exp (-m*b))*L = m * (4/(q-2)*((1-exp (-m*b))/m)*L) by
    field_simp]
  refine mul_le_mul_of_nonneg_left (h.test hα hm hq ha haw ?_) hm.le
  intro x
  obtain ⟨p,hp'⟩ := tent_step ha hα.2 hb.le (show b+2*a ≤ A by linarith)
    (by linarith) x
  obtain ⟨hk,hk'⟩ := scattering_integral hq x.2
  obtain ⟨hi,he⟩ := jump_mean hm hq hk hk' (scattering_vector hq _) ht hd'
    (rfl : a = (q-2)*d) (L*tent a x) p
  have hI := tent_integrable h hα hm hq ha haw x
  rw [mul_assoc _ L,← he]
  refine le_trans ?_ (integral_mono_measure (shortDraw_le b) ?_ hI)
  · apply integral_mono_ae hi (hI.mono_measure (shortDraw_le b))
    filter_upwards [shortDraw_length b] with y hy
    exact hp' m q y.1 y.2 hy
  · filter_upwards with y
    exact mul_nonneg (density_nonneg hα.2 _ _ _ _) (le_max_left _ _)

end
end Column.Slab
