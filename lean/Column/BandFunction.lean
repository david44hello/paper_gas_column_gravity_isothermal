-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def bandLog (b K y : ℝ) := log (1+y/b)-log (1+exp (-K)*y/b)

def bandSlope (b K y : ℝ) := 1/(b+y)-exp (-K)/(b+exp (-K)*y)

theorem band_deriv {b K y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    HasDerivAt (bandLog b K) (bandSlope b K y) y := by
  have h₁ : HasDerivAt (fun x : ℝ => 1+x/b) (1/b) y :=
    ((hasDerivAt_id' y).div_const b).const_add 1
  have h₂ : HasDerivAt (fun x : ℝ => 1+exp (-K)*x/b) (exp (-K)/b) y := by
    simpa only [mul_one] using
      (((hasDerivAt_id' y).const_mul (exp (-K))).div_const b).const_add (1 : ℝ)
  have hdiv (a x : ℝ) (hx : 0 ≤ x) :
      a/b/(1+x/b) = a/(b+x) := by
    have hp : 0 < 1+x/b := by positivity
    have hq : 0 < b+x := by positivity
    field_simp
  have hp : 0 < 1+y/b := by positivity
  have hq : 0 < 1+exp (-K)*y/b := by positivity
  unfold bandSlope
  rw [← hdiv 1 y hy, ← hdiv (exp (-K)) (exp (-K)*y) (by positivity)]
  exact (h₁.log hp.ne').sub (h₂.log hq.ne')

theorem band_values {b K y : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hy : 0 ≤ y) :
    0 ≤ bandLog b K y ∧ bandLog b K y ≤ K ∧ bandLog b K y ≤ y/b ∧
    0 ≤ bandSlope b K y ∧ bandSlope b K y ≤ 1/b ∧ bandSlope b K y * y ≤ 1 := by
  have he : exp (-K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hey : exp (-K)*y ≤ y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he hy
  have hp : 0 < 1+y/b := by positivity
  have hq : 0 < 1+exp (-K)*y/b := by positivity
  have hby : 0 < b+y := by positivity
  have hbe : 0 < b+exp (-K)*y := by positivity
  have hs : bandSlope b K y ≤ 1/(b+y) := by
    unfold bandSlope
    exact sub_le_self _ (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bandLog
    apply sub_nonneg.mpr
    exact Real.log_le_log hq
      (add_le_add le_rfl (div_le_div_of_nonneg_right hey hb.le))
  · have hmul : exp (-K)*(1+y/b) ≤ 1+exp (-K)*y/b := by
      calc
        _ = exp (-K)+exp (-K)*y/b := by ring
        _ ≤ _ := add_le_add he le_rfl
    have hl := Real.log_le_log (mul_pos (Real.exp_pos (-K)) hp) hmul
    rw [Real.log_mul (Real.exp_pos (-K)).ne' hp.ne', Real.log_exp] at hl
    unfold bandLog
    linarith only [hl]
  · have hl : 0 ≤ log (1+exp (-K)*y/b) := by
      apply Real.log_nonneg
      exact le_add_of_nonneg_right (by positivity)
    have hu := Real.log_le_sub_one_of_pos hp
    unfold bandLog
    linarith only [hl, hu]
  · unfold bandSlope
    apply sub_nonneg.mpr
    rw [div_le_div_iff₀ hbe hby]
    linarith only [mul_le_mul_of_nonneg_right he hb.le]
  · apply hs.trans
    rw [div_le_div_iff₀ hby hb]
    linarith only [hy]
  · calc
      bandSlope b K y * y ≤ 1/(b+y)*y :=
        mul_le_mul_of_nonneg_right hs hy
      _ = y/(b+y) := by ring
      _ ≤ 1 := by
        rw [div_le_iff₀ hby]
        linarith only [hb]

theorem band_floor {b K y : ℝ} (hb : 0 < b) (h : exp K*b ≤ y) :
    K-log 2 ≤ bandLog b K y := by
  have hy : 0 < y := lt_of_lt_of_le (mul_pos (Real.exp_pos K) hb) h
  have hmin : 1 ≤ exp (-K)*y/b := by
    rw [le_div_iff₀ hb, one_mul]
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-K)).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
    exact hm
  have hbound : 1+exp (-K)*y/b ≤ 2*(exp (-K)*(1+y/b)) := by
    calc
      _ ≤ 2*(exp (-K)+exp (-K)*y/b) := by
        linarith only [hmin, Real.exp_pos (-K)]
      _ = _ := by ring
  have hp : 0 < 1+y/b := by positivity
  have hq : 0 < 1+exp (-K)*y/b := by positivity
  have hl := Real.log_le_log hq hbound
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (mul_pos (Real.exp_pos (-K)) hp).ne',
      Real.log_mul (Real.exp_pos (-K)).ne' hp.ne', Real.log_exp] at hl
  unfold bandLog
  linarith only [hl]

private lemma bandLog_mono {b K y z : ℝ} (hb : 0 < b) (hK : 0 ≤ K)
    (hy : 0 ≤ y) (hyz : y ≤ z) :
    bandLog b K y ≤ bandLog b K z := by
  have hz := hy.trans hyz
  have he : exp (-K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp : 0 < 1+y/b := by positivity
  have hq : 0 < 1+exp (-K)*y/b := by positivity
  have hr : 0 < 1+z/b := by positivity
  have hs : 0 < 1+exp (-K)*z/b := by positivity
  unfold bandLog
  rw [← Real.log_div hp.ne' hq.ne', ← Real.log_div hr.ne' hs.ne']
  apply Real.log_le_log (div_pos hp hq)
  rw [div_le_div_iff₀ hq hs]
  have hm : y/b ≤ z/b := div_le_div_of_nonneg_right hyz hb.le
  have hd := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hm)
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hd]

theorem band_reflect {b K y z c : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hy : 0 ≤ y)
    (hc : c ∈ Ioc (0:ℝ) 1) (hz : c*y ≤ z) :
    bandLog b K y + log c ≤ bandLog b K z := by
  have hc₀ : 0 < c := hc.1
  have hcy : 0 ≤ c*y := mul_nonneg hc₀.le hy
  have hcy' : c*y ≤ y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc.2 hy
  calc
    bandLog b K y + log c ≤ bandLog b K (c*y) := by
      have hnum : (1+y/b)*c ≤ 1+c*y/b := by
        calc
          _ = c+c*y/b := by ring
          _ ≤ _ := add_le_add hc.2 le_rfl
      have hp : 0 < 1+y/b := by positivity
      have hn := Real.log_le_log (mul_pos hp hc₀) hnum
      rw [Real.log_mul hp.ne' hc₀.ne'] at hn
      have hden : 1+exp (-K)*(c*y)/b ≤ 1+exp (-K)*y/b := by
        exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcy' (Real.exp_pos (-K)).le) hb.le)
      have hq : 0 < 1+exp (-K)*(c*y)/b := by positivity
      have hd := Real.log_le_log hq hden
      unfold bandLog
      linarith only [hn, hd]
    _ ≤ bandLog b K z := bandLog_mono hb hK hcy hz

end
end Column.HTheorem
