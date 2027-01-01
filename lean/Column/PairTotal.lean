-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PairBefore
public import Column.PairExchange
public import Column.PairMarginal
public import Column.PairWeight
public import Column.PairMeas

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {M D : V → ℝ}

theorem one_side (hM : Measurable M) (hD : Measurable D)
    (iM : Integrable (momentOne M)) (iD : Integrable (momentOne D)) :
    Integrable (part M D) ∧ (∫ v, part M D v) = 0 ∧
      (∫ v, ‖part M D v‖) ≤ 2 * ((∫ v, momentOne M v) * ∫ v, momentOne D v) := by
  obtain ⟨hi,hh⟩ := before_bound hM hD iM iD
  obtain ⟨hj,he,hn⟩ := mixed_exchange hM hD hi
  obtain ⟨hk,hz,hb⟩ := part_bound hi hj he hn
  exact ⟨hk,hz,hb.trans (mul_le_mul_of_nonneg_left hh (by norm_num))⟩

theorem both_sides (hM : Measurable M) (hD : Measurable D)
    (iM : Integrable (momentOne M)) (iD : Integrable (momentOne D)) :
    Integrable (collision M D) ∧ (∫ v, collision M D v) = 0 ∧
      (∫ v, ‖collision M D v‖) ≤ 4 * (∫ v, momentOne M v) * ∫ v, momentOne D v := by
  obtain ⟨hi,he,hb⟩ := one_side hM hD iM iD
  obtain ⟨hj,hf,hc⟩ := one_side hD hM iD iM
  have hs : collision M D = part M D + part D M := funext (part_sum M D)
  rw [hs]
  refine ⟨hi.add hj,?_,?_⟩
  · rw [integral_add' hi hj,he,hf,zero_add]
  have hle := integral_mono (hi.add hj).norm (hi.norm.add hj.norm)
    (fun v => norm_add_le (part M D v) (part D M v))
  rw [integral_add' hi.norm hj.norm] at hle
  exact hle.trans ((add_le_add hb hc).trans_eq (by ring))

theorem background_moment {m : ℝ} (hm : 0 < m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, Integrable (momentOne (background m x)) ∧
      (∫ v, momentOne (background m x) v) = A * exp (-x) := by
  obtain ⟨C,hC,hb⟩ := gaussian_weight
    (show 0 < m * (2*π)^(-(3:ℝ)/2) by positivity) zero_lt_one (show (0:ℝ) < 6 by norm_num)
  have hM : Measurable (background m 0) := by unfold background energy barometric; fun_prop
  have hi : Integrable (momentOne (background m 0)) := by
    apply (decay_moment (show (4:ℝ) < 6 by norm_num) hC.le hM ?_).1
    filter_upwards with v
    have he := hb (‖v‖^2/2) (by positivity)
    rw [show 1+2*(‖v‖^2/2) = 1+‖v‖^2 by ring] at he
    have hn : 0 ≤ background m 0 v := by unfold background barometric; positivity
    rw [abs_of_nonneg hn]
    simpa only [background,barometric,energy,mul_one,div_one,mul_zero,add_zero,neg_one_mul]
      using he
  refine ⟨∫ v, momentOne (background m 0) v,
    integral_nonneg (momentOne_nonneg (background m 0)),fun x => ?_⟩
  have hmx : momentOne (background m x) = fun v => momentOne (background m 0) v * exp (-x) := by
    funext v
    have hn (y : ℝ) : 0 ≤ background m y v := by unfold background barometric; positivity
    rw [momentOne,momentOne,abs_of_nonneg (hn x),abs_of_nonneg (hn 0)]
    simp only [background,barometric,energy,mul_one,div_one,one_mul,add_zero,
      neg_add,Real.exp_add,mul_assoc]
  rw [hmx]
  exact ⟨hi.mul_const _,integral_mul_const _ _⟩

end
end Column.Ancient
