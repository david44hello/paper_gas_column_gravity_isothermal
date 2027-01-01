-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Tactic

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {x y : ℝ}

theorem density_nn (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ relativeDensity x y := by
  unfold relativeDensity
  rcases hx.eq_or_lt with hz|hp
  · simp [← hz,hy.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hy hp)
  rw [← inv_div x y,Real.log_inv,inv_div] at h
  have hh := (le_sub_iff_add_le.mp h)
  have he := (le_div_iff₀ hp).mp hh
  linarith

theorem density_le {C : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hC : 1 ≤ C) (hc : log (x/y) ≤ C ∨ x ≤ y) :
    relativeDensity x y ≤ C * |x-y| := by
  unfold relativeDensity
  rcases le_or_gt x y with h|h
  · have hl : log (x/y) ≤ 0 :=
      Real.log_nonpos (div_nonneg hx hy.le) ((div_le_one hy).mpr h)
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hx hl,
      mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr h)]
  have hp := hy.trans h
  have hb := hc.resolve_right h.not_ge
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hy)
  have he := (le_div_iff₀ hy).mp (le_sub_iff_add_le.mp hl)
  rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
  linarith only [he,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h.le)]

def factor (m : ℝ) := m*(2*π)^(-(3:ℝ)/2)
def entropyCost (m S : ℝ) := 1 + |log S| + |log (factor m)|

theorem factor_pos {m : ℝ} (hm : 0 < m) : 0 < factor m := by
  unfold factor
  positivity

theorem cost_pos (m S : ℝ) : 0 < entropyCost m S := by
  unfold entropyCost
  positivity

theorem cost_bound {m S E : ℝ} (hm : 0 < m) (he : 0 ≤ E)
    (hx : 0 ≤ x) (hs : x ≤ S) :
    relativeDensity x (barometric m 1 1 E) ≤
      entropyCost m S * (1+2*E) * |x-barometric m 1 1 E| := by
  have hb : barometric m 1 1 E = factor m * exp (-E) := by simp [barometric,factor]
  have hC : 1+E+|log S|+|log (factor m)| ≤ entropyCost m S * (1+2*E) := by
    unfold entropyCost
    linarith only [he,mul_nonneg he (abs_nonneg (log S)),
      mul_nonneg he (abs_nonneg (log (factor m)))]
  have hp : 0 < barometric m 1 1 E := hb.symm ▸ mul_pos (factor_pos hm) (exp_pos _)
  refine density_le hx hp (by linarith [abs_nonneg (log S),abs_nonneg (log (factor m))]) ?_
  rcases le_or_gt x (barometric m 1 1 E) with h|h
  · exact Or.inr h
  have hx' := hp.trans h
  have hl := Real.log_le_log hx' hs
  left
  rw [Real.log_div hx'.ne' hp.ne',hb,Real.log_mul (factor_pos hm).ne' (exp_pos _).ne',Real.log_exp]
  linarith only [hC,hl,le_abs_self (log S),neg_le_abs (log (factor m))]

end
end Column.WallDecay
