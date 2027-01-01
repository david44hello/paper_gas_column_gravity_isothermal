-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Exchange

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

private lemma scalar_cost_ordered {x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hyx : y ≤ x) :
    2*a*|x-y| ≤ a^2*(x+y) + |x-y| * |log x - log y| := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at h
  have hgap : x - y ≤ x * |log x - log y| := by
    calc
      x - y ≤ x * (log x - log y) := by nlinarith only [h]
      _ ≤ x * |log x - log y| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hx.le
  have hsq := mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hyx)
  rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  calc
    2*a*(x-y) ≤ a^2*x + (x-y)*|log x - log y| := by
      apply (mul_le_mul_iff_right₀ hx).mp
      nlinarith only [hsq, sq_nonneg (a*x - (x-y))]
    _ ≤ a^2*(x+y) + (x-y)*|log x - log y| :=
      add_le_add
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy.le) (sq_nonneg a))
        le_rfl

theorem scalar_cost {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    ENNReal.ofReal (2*a) * ENNReal.ofReal |x-y| ≤
      ENNReal.ofReal (a^2) * (ENNReal.ofReal x + ENNReal.ofReal y) + production x y := by
  by_cases he : x = y
  · subst y
    simp [production]
  by_cases hp : 0 < x ∧ 0 < y
  · rw [production, ite_eq_right he, ite_eq_left hp,
        ← ENNReal.ofReal_add hx hy,
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha),
        ← ENNReal.ofReal_mul (sq_nonneg a),
        ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg a) (add_nonneg hx hy))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total y x with hyx | hxy
    · exact scalar_cost_ordered hp.1 hp.2 hyx
    · rw [abs_sub_comm x y, abs_sub_comm (log x) (log y), add_comm x y]
      exact scalar_cost_ordered hp.2 hp.1 hxy
  · simp [production, he, hp]

end
end Column.Mirror
