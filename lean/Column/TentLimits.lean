-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TentLower

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {B : Operators} {α m q : ℝ}

/-- Fix a sufficiently short interval of normalized flight times.
Its spectral lower coefficient can approach the full angular mass. -/
theorem realizes.short_coeff (h : realizes B) (hq : 2 < q)
    {c : ℝ} (hc : c < 4/(q-2)) :
    ∃ b : ℝ, 0 < b ∧ ∀ α ∈ Ioc (0:ℝ) 1, ∀ m : ℝ, 0 < m →
      c*(1-exp (-m*b)) ≤ physicalRadius B α m q := by
  let A := fun b : ℝ => b+2*((q-2)*b)
  let C := fun b : ℝ => 4/(q-2)*(1-A b/(1/2-(q-2)*b-A b))
  have ha : Continuous A := by unfold A; fun_prop
  have hc' : ContinuousAt C 0 := by
    unfold C
    fun_prop (disch := norm_num [A])
  have ht : ∀ᶠ b in 𝓝[>] (0:ℝ), c < C b := by
    exact mem_nhdsWithin_of_mem_nhds (hc'.eventually (lt_mem_nhds (by simpa [C,A] using hc)))
  have hw : ∀ᶠ b in 𝓝[>] (0:ℝ), 2*A b < 1/2-(q-2)*b := by
    refine mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds ?_ ?_)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · norm_num [A]
  obtain ⟨b,hb,hc'',hw'⟩ := (eventually_mem_nhdsWithin.and (ht.and hw)).exists
  refine ⟨b,hb,fun α hα m hm => ?_⟩
  have hp := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (show 0 < b from hb))
  refine (mul_le_mul_of_nonneg_right hc''.le (sub_nonneg.mpr hp.le)).trans ?_
  unfold C
  rw [mul_right_comm]
  exact h.shift_bound hα hm hq hb le_rfl hw'

theorem realizes.pos (h : realizes B) (hα : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q) :
    0 < physicalRadius B α m q := by
  obtain ⟨c,hc,hc'⟩ := exists_between (div_pos (by norm_num : (0:ℝ)<4) (sub_pos.mpr hq))
  obtain ⟨b,hb,h'⟩ := h.short_coeff hq hc'
  exact (mul_pos hc (sub_pos.mpr (exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hm) hb)))).trans_le (h' α hα m hm)

theorem realizes.normalized_pos (h : realizes B) (hα : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) : 0 < rad (B α m q) := by
  have hp := h.pos hα hm hq
  rw [physicalRadius_eq _ _ _ hm] at hp
  exact pos_of_mul_pos_right hp hm.le

theorem realizes.thick (h : realizes B) (hq : q ∈ Ioo (2:ℝ) 6) :
    ∀ᶠ m in atTop, ∀ α ∈ Ioc (0:ℝ) 1, 1 < physicalRadius B α m q := by
  have he : 1 < 4/(q-2) := (lt_div_iff₀ (sub_pos.mpr hq.1)).mpr (by linarith [hq.2])
  obtain ⟨c,hc,hc'⟩ := exists_between he
  obtain ⟨b,hb,h'⟩ := h.short_coeff hq.1 hc'
  have ht : Tendsto (fun m : ℝ => exp (-m*b)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hb)
  have hc'' : Tendsto (fun m : ℝ => c*(1-exp (-m*b))) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub ht).const_mul c
  filter_upwards [hc''.eventually (lt_mem_nhds hc),eventually_gt_atTop (0:ℝ)] with m hx hm α hα
  exact hx.trans_le (h' α hα m hm)

theorem realizes.left_bound (h : realizes B) (hα : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Ioc (2:ℝ) 3, c/(q-2) ≤ physicalRadius B α m q := by
  have he : 0 < 1-exp (-m*(1/20)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (by norm_num)))
  refine ⟨2*(1-exp (-m*(1/20))),by positivity,fun q hq => ?_⟩
  have h₂ := sub_pos.mpr hq.1
  have h₃ := hq.2
  have hA : (1:ℝ)/20+2*((q-2)*(1/20)) ≤ 3/20 := by linarith
  have hW : 2*(3/20) < 1/2-(q-2)*(1/20) := by linarith
  refine le_trans ?_ (h.shift_bound hα hm hq.1 (by norm_num) hA hW)
  have hl : 1/2 ≤ 1-(3/20)/(1/2-(q-2)*(1/20)-3/20) := by
    have hd : 0 < 1/2-(q-2)*(1/20)-3/20 := by linarith
    rw [le_sub_comm,div_le_iff₀ hd]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 4/(q-2)*(1-exp (-m*(1/20))) by positivity))
  apply le_of_eq
  ring

theorem realizes.convex (h : realizes B) (hα : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) :
    ConvexOn ℝ (Ioi 2) (fun u => log (physicalRadius B α m u)) :=
  h.log_curve hα hm fun _ hu => h.normalized_pos hα hm hu

theorem realizes.mass_cont (h : realizes B) (hα : α ∈ Ioc (0:ℝ) 1) (hq : 2 < q) (hm : 0 < m) :
    ContinuousAt (fun t => physicalRadius B α t q) m :=
  h.cont_mass hα hq (fun _ ht => h.normalized_pos hα ht hq) hm

end
end Column.Slab
