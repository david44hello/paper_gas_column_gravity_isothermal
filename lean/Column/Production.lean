-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Exchange

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

theorem split_production {x y ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal |x-y| ≤ ENNReal.ofReal ε * ENNReal.ofReal x +
      ENNReal.ofReal (1 / log (1+ε)) * production x y := by
  have hone : 0 < 1 + ε := by linarith
  have hlog : 0 < log (1 + ε) := Real.log_pos (by linarith)
  have hc : 0 < 1 / log (1 + ε) := one_div_pos.mpr hlog
  by_cases heq : x = y
  · subst y
    simp [production]
  rw [production, ite_eq_right heq]
  by_cases hp : 0 < x ∧ 0 < y
  · rw [ite_eq_left hp]
    by_cases hsmall : |x - y| ≤ ε * x
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      rw [← ENNReal.ofReal_mul hε.le]
      exact ENNReal.ofReal_le_ofReal hsmall
    · have hlarge : ε * x < |x - y| := lt_of_not_ge hsmall
      have hbound (a b : ℝ) (ha : 0 < a) (hab : (1 + ε) * a ≤ b) :
          log (1 + ε) ≤ |log b - log a| := by
        have h := Real.log_le_log (mul_pos hone ha) hab
        rw [Real.log_mul hone.ne' ha.ne'] at h
        exact (le_sub_iff_add_le.mpr h).trans (le_abs_self _)
      have hsep : log (1 + ε) ≤ |log x - log y| := by
        rcases le_total y x with hyx | hxy
        · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hlarge
          apply hbound y x hp.2
          rw [add_mul, one_mul]
          linarith [mul_le_mul_of_nonneg_left hyx hε.le]
        · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hlarge
          rw [abs_sub_comm]
          apply hbound x y hp.1
          rw [add_mul, one_mul]
          linarith
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [← ENNReal.ofReal_mul hc.le]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog]
      exact mul_le_mul_of_nonneg_left hsep (abs_nonneg _)
  · have hc' : ENNReal.ofReal (1 / log (1 + ε)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hc).ne'
    rw [ite_eq_right hp, ENNReal.mul_top hc']
    simp

end
end Column.Mirror
