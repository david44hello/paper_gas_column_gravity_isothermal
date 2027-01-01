-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RateSplit
public import Column.RateLow
public import Column.RateTail

@[expose] public section
namespace Column.Rates
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

theorem scale_pos {t : ℝ} (ht : 2 ≤ t) (j r : ℝ) : 0 < scale j r t := by
  have ht' : 0 < t := by linarith
  have hl := Real.log_pos (show 1 < t by linarith)
  unfold scale
  split_ifs <;> positivity

theorem split_scale {t : ℝ} (ht : 2 ≤ t) (j r : ℝ) :
    t^(-r) * scale j 0 t = scale j r t := by
  have ht' : 0 < t := by linarith
  unfold scale
  split_ifs <;> simp [sub_eq_add_neg,Real.rpow_add ht',mul_comm]

theorem tail_scale {t : ℝ} (ht : 2 ≤ t) (j r : ℝ) :
    t^(j-r) ≤ (1 + 1 / log 2) * scale j r t := by
  have ht' : 0 < t := by linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hC : 1 ≤ 1 + 1 / log 2 := le_add_of_nonneg_right (by positivity)
  by_cases hj : j = 0
  · subst j
    simp only [scale,lt_self_iff_false,ite_false,ite_true,zero_sub]
    have hlt := Real.log_le_log (by norm_num : (0:ℝ) < 2) ht
    calc
      t^(-r) = 1/log 2 * (t^(-r) * log 2) := by field_simp
      _ ≤ _ := mul_le_mul (by linarith) (by gcongr) (by positivity) (by positivity)
  refine le_trans ?_ (le_mul_of_one_le_left (scale_pos ht j r).le hC)
  unfold scale
  split
  · exact le_rfl
  · rename_i h
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- Integrating the pointwise rate gives a logarithm precisely when j=0. -/
theorem radial_rate {j r : ℝ} (hr : 0 < r) (hj : j < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      (∫⁻ s in Ioi (1:ℝ), ENNReal.ofReal (radial j r t s)) ≤
        ENNReal.ofReal (C * scale j r t) := by
  obtain ⟨A,hA,ha⟩ := low_integral j
  obtain ⟨B,hB,hb⟩ := tail_integral hr hj
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨A + B * (1 + 1/log 2),by positivity,fun t ht => ?_⟩
  have ht' : 0 < t := by linarith
  have hs := scale_pos ht j 0
  refine (split_integral hr ht).trans
    ((add_le_add (mul_le_mul_right (ha t ht) _) (hb t ht)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul,mul_left_comm,split_scale ht,mul_assoc B]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (tail_scale ht j r) hB.le)

end
end Column.Rates
