-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.UniformWeight

@[expose] public section
namespace Column.Weights
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Rates
variable {f : Gas} {m q p c : ℝ}

theorem power_slow (hc : 0 < c) (hq : 0 ≤ q) (hp : q < p) :
    slow (powerWeight p q c) q := by
  intro R hR
  have hr : 0 < R := by linarith
  let D := R^q*(2*R)^(p-q)
  have hd : 1 ≤ D :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hR hq)
      (Real.one_le_rpow (by linarith) (sub_nonneg.mpr hp.le))
  have hd' : (2:ℝ)^(p-q) ≤ D :=
    (Real.rpow_le_rpow (by norm_num) (show (2:ℝ) ≤ 2*R by linarith)
      (sub_nonneg.mpr hp.le)).trans (le_mul_of_one_le_left (by positivity)
        (Real.one_le_rpow hR hq))
  refine ⟨D,hd,fun T hT => ?_⟩
  filter_upwards [eventually_ge_atTop (2*T)] with t ht
  have ht' : 0 < t := by linarith
  refine ⟨(1+c*t)^(p-q),by positivity,?_,?_⟩
  · intro r hr'
    have hr0 : 0 < r := by linarith [hr'.1]
    have hbig : r+(1+c*t) ≤ 2*R*(1+c*t) := by
      nlinarith only [hr'.2,hR,mul_nonneg (show 0 ≤ 2*R-1 by linarith)
        (mul_pos hc ht').le]
    have hh := Real.rpow_le_rpow (by positivity) hbig (sub_nonneg.mpr hp.le)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hh
    unfold D powerWeight
    rw [mul_assoc (R^q)]
    exact mul_le_mul (Real.rpow_le_rpow hr0.le hr'.2 hq) hh (by positivity) (by positivity)
  intro s hs r hr'
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hr0 : 0 < r := by linarith
  have hsmall : 1+c*t ≤ 2*(r+(1+c*s)) := by
    nlinarith [mul_le_mul_of_nonneg_left (show t ≤ 2*s by linarith [hs.1]) hc.le]
  have hh := Real.rpow_le_rpow (by positivity) hsmall (sub_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hh
  unfold powerWeight
  rw [mul_left_comm D, mul_comm _ (r^q)]
  exact mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_right hd' (by positivity))) (by positivity)

theorem power_finite (hc : 0 < c) (hp : q < p)
    (h : ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ᵐ z ∂space, radius z ^ p * error f m s z ≤ B) :
    finiteOn f m (powerWeight p q c) := by
  obtain ⟨B,hB,hb⟩ := h
  intro t ht
  refine ⟨(2+c*t)^(p-q)*B,by positivity,?_⟩
  intro s hs
  filter_upwards [radius_ge,hb s hs.1] with z hz he
  have hr : 0 < radius z := by linarith
  have hs' := hs.1
  have hsmall : radius z+(1+c*s) ≤ radius z*(2+c*t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (mul_nonneg hc.le ht),
      mul_le_mul_of_nonneg_left hs.2 hc.le]
  have hh := Real.rpow_le_rpow (by positivity) hsmall (sub_nonneg.mpr hp.le)
  rw [Real.mul_rpow hr.le (by positivity)] at hh
  have hw : powerWeight p q c s (radius z) ≤ (2+c*t)^(p-q)*radius z^p := by
    refine (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hr.le q)).trans_eq ?_
    rw [← mul_assoc,← Real.rpow_add hr,add_sub_cancel, mul_comm]
  exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left he (by positivity)))

end
end Column.Weights
