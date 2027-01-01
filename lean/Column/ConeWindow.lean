-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ConeHeight

@[expose] public section
namespace Column.ConeRate
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Rates
variable {Q A σ D ε : ℝ}

theorem lower_cut (hA : 0 < A) (hσ : 0 < σ) (hD : 0 < D) (Q : ℝ) :
    ∀ᶠ t : ℝ in atTop, A*(correction Q t)^σ ≤ D*sqrt (sqrt t) := by
  have ho := isLittleO_log_rpow_rpow_atTop σ (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [ho.bound (show 0 < D/(A*3^σ) by positivity),eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t ht ht2 ht1
  have ht0 : 0 < t := by linarith
  have hl : 0 < log t := by linarith
  have hq : log (1+t) ≤ 2*log t := by
    rw [← show log (t^2) = 2*log t by simp [Real.log_pow]]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hh : 0 ≤ correction Q t ∧ correction Q t ≤ 3*log t := by
    have h := Real.log_nonneg (show 1 ≤ 1+t by linarith)
    unfold correction
    split <;> constructor <;> linarith
  have hw := Real.rpow_le_rpow hh.1 hh.2 hσ.le
  rw [Real.mul_rpow (by norm_num) hl.le] at hw
  rw [show sqrt (sqrt t) = t^((1:ℝ)/4) by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ht0.le]
    norm_num]
  simp only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hl _),
    abs_of_pos (Real.rpow_pos_of_pos ht0 _)] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at ht
  exact (mul_le_mul_of_nonneg_left hw hA.le).trans
    ((show A*(3^σ*log t^σ) = log t^σ*(A*3^σ) by ring).le.trans ht)

theorem upper_cut (D : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, D*sqrt t ≤ ε*t := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (D/ε)),
    eventually_ge_atTop (0:ℝ)] with t ht ht0
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp ht) (sqrt_nonneg t)
  nlinarith only [hh,congrArg (fun x => ε*x) (Real.sq_sqrt ht0)]

end
end Column.ConeRate
