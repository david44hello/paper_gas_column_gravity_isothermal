-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightStraight
public import Column.ShiftTest
public import Column.KernelOrder
public import Column.FlightExp

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def jump (a : ℝ) (v : Direction) (y : Draw) : ℝ :=
  a*v.val 0 - (y.2+a)*y.1.val 0

theorem jump_le {a b : ℝ} (ha : 0 ≤ a) (v w : Direction) {s : ℝ}
    (hs : s ∈ Ioc (0:ℝ) b) : |jump a v (w,s)| ≤ b+2*a := by
  apply (abs_sub _ _).trans
  dsimp only
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (add_nonneg hs.1.le ha)]
  linarith only [hs.2,mul_le_of_le_one_right ha (vertical_le v),
    mul_le_of_le_one_right (add_nonneg hs.1.le ha) (vertical_le w)]

private theorem straight_lower {a α : ℝ} (ha : 0 ≤ a) (hα : α ≤ 1)
    (x : Site) (w : Direction) {s : ℝ} (hs : 0 < s) :
    max 0 (1/2-a-|x.1.val-1/2-a*x.2.val 0+jump a x.2 (w,s)|) ≤
      (1-α)^contacts x (w,s) * tent a (previous x (w,s)) := by
  rw [show x.1.val-1/2-a*x.2.val 0+jump a x.2 (w,s) =
      (x.1.val-s*w.val 0)-1/2-a*w.val 0 by unfold jump; dsimp; ring]
  by_cases h : x.1.val - s*w.val 0 ∈ Ioo (0:ℝ) 1
  · obtain ⟨hc,hp,hw⟩ := previous_straight x w hs h
    rw [hc,pow_zero,one_mul,tent,hp,hw]
  · have hn : 0 ≤ (1-α)^contacts x (w,s) * tent a (previous x (w,s)) :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr hα) _) (le_max_left _ _)
    apply max_le hn
    apply le_trans _ hn
    have hm : |a*w.val 0| ≤ a := by
      rw [abs_mul,abs_of_nonneg ha]
      exact mul_le_of_le_one_right ha (vertical_le w)
    rcases le_or_gt (x.1.val-s*w.val 0) 0 with hl|hl
    · linarith only [(abs_le.mp hm).1,hl,neg_le_abs (x.1.val-s*w.val 0-1/2-a*w.val 0)]
    · have hg : 1 ≤ x.1.val-s*w.val 0 := le_of_not_gt fun h' => h ⟨hl,h'⟩
      linarith only [(abs_le.mp hm).2,hg,le_abs_self (x.1.val-s*w.val 0-1/2-a*w.val 0)]

theorem tent_step {a α A b : ℝ} (ha : 0 ≤ a) (hα : α ≤ 1) (hb : 0 ≤ b)
    (hA : b+2*a ≤ A) (hW : 2*A < 1/2-a) (x : Site) :
    ∃ p : ℝ, ∀ m q : ℝ, ∀ w : Direction, ∀ s ∈ Ioc (0:ℝ) b,
      scattering q x.2 w * exp (-m*s) *
        ((1-A/(1/2-a-A))*tent a x + p*jump a x.2 (w,s)) ≤
      density α m q x (w,s) * tent a (previous x (w,s)) := by
  obtain ⟨p,hp⟩ := tent_support (by linarith : 0 ≤ A) hW (x.1.val-1/2-a*x.2.val 0)
  refine ⟨p,fun m q w s hs => ?_⟩
  have h := (hp _ ((jump_le ha x.2 w hs).trans hA)).trans (straight_lower ha hα x w hs.1)
  refine (mul_le_mul_of_nonneg_left h
    (mul_nonneg (scattering_nonneg q x.2 w) (exp_pos (-m*s)).le)).trans_eq ?_
  unfold density
  dsimp only
  ring

end
end Column.Slab
