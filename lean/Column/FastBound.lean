-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FastWindow

@[expose] public section
namespace Column.Weights
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {l b c m : ℝ} {f : Gas}

theorem absorbs_power (hl : 0 < l) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → r^(7:ℝ) * exp (-b*r^l) ≤ C := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7/l) b hb
  obtain ⟨X,hX⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds one_pos))
  have hx : 0 < max 1 X := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h7 : 0 < 7/l := by positivity
  refine ⟨max 1 ((max 1 X)^(7/l)),by positivity,?_⟩
  intro r hr
  have hr0 : 0 < r := by linarith
  rw [show r^(7:ℝ) = (r^l)^(7/l) by
    rw [← Real.rpow_mul hr0.le,mul_div_cancel₀ _ hl.ne']]
  rcases le_total X (r^l) with he|he
  · exact (hX _ he).le.trans (le_max_left _ _)
  have hq := Real.rpow_le_rpow (Real.rpow_nonneg hr0.le l)
    (he.trans (le_max_right (1:ℝ) X)) h7.le
  exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (by positivity)))).trans
      (hq.trans (le_max_right _ _))

theorem fast_finite (hl : 0 < l) (hb : 0 < b) (hc : 0 < c)
    (h : tailBound f m l (8*b)) :
    finiteOn f m (fastWeight l b c) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨C,hC,hc'⟩ := absorbs_power hl (show 0 < 7*b by positivity)
  let u := l/(1+l)
  have hu : 0 < u := by unfold u; positivity
  intro t ht
  refine ⟨A * exp (b*(1+c*t)^u) * C,by positivity,?_⟩
  intro s hs
  filter_upwards [radius_ge,ha s hs.1] with z hz he
  let r := radius z
  have hr : 0 < r := one_pos.trans_le hz
  have hs0 := hs.1
  have hx : (1+c*s)^u ≤ (1+c*t)^u :=
    Real.rpow_le_rpow (by positivity) (by nlinarith [hs.2]) hu.le
  have hd : max (r^l) ((1+c*s)^u) ≤ r^l+(1+c*t)^u :=
    max_le (le_add_of_nonneg_right (by positivity)) (hx.trans
      (le_add_of_nonneg_left (by positivity)))
  have hw : fastWeight l b c s r ≤ r^(7:ℝ) * exp (b*(r^l+(1+c*t)^u)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hb.le))
      (by positivity)
  refine (mul_le_mul hw he (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc' r hz) (by positivity))
  change r^(7:ℝ) * exp (b*(r^l+(1+c*t)^u)) * (A * exp (-(8*b)*r^l)) ≤ _
  rw [mul_mul_mul_comm,← exp_add,show b*(r^l+(1+c*t)^u)+ -(8*b)*r^l =
    b*(1+c*t)^u+ -(7*b)*r^l by ring,exp_add]
  exact le_of_eq (by ring)

end
end Column.Weights
