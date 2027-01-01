-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RateKernel

@[expose] public section
namespace Column.Rates
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section

private lemma low_integral_real (j t : ℝ) (ht : 2 ≤ t) :
    (∫⁻ s in Ioc (1:ℝ) (t^2), ENNReal.ofReal (s^(j/2-1))) =
      ENNReal.ofReal (∫ s in (1:ℝ)..(t^2), s^(j/2-1)) := by
  have ht2 : (1 : ℝ) ≤ t^2 := by
    nlinarith [sq_nonneg (t - 1)]
  have hc : ContinuousOn (fun s : ℝ => s^(j/2-1)) (Icc 1 (t^2)) := by
    refine continuousOn_id.rpow_const ?_
    intro s hs
    exact Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))
  have hi : IntegrableOn (fun s : ℝ => s^(j/2-1)) (Ioc 1 (t^2)) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (1:ℝ) (t^2))]
      (fun s : ℝ => s^(j/2-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Real.rpow_nonneg (le_trans zero_le_one hs.1.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    intervalIntegral.integral_of_le ht2]

private lemma low_integral_power (j t : ℝ) (hj : j ≠ 0) (ht : 2 ≤ t) :
    (∫ s in (1:ℝ)..(t^2), s^(j/2-1)) = (2/j) * (t^j - 1) := by
  have ht0 : 0 < t := by linarith
  have ht2 : (1 : ℝ) ≤ t^2 := by
    nlinarith [sq_nonneg (t - 1)]
  have h0 : (0 : ℝ) ∉ uIcc (1 : ℝ) (t^2) := by
    rw [uIcc_of_le ht2]
    exact fun h => (not_le_of_gt zero_lt_one) h.1
  have hj' : j/2 - 1 ≠ -1 := by
    intro h
    apply hj
    linarith
  have hp : (t^2)^(j/2) = t^j := by
    calc
      (t^2)^(j/2) = (t^(2 : ℝ))^(j/2) := by rw [Real.rpow_two]
      _ = t^((2 : ℝ) * (j/2)) := (Real.rpow_mul ht0.le _ _).symm
      _ = t^j := by rw [show (2 : ℝ) * (j/2) = j by ring]
  rw [integral_rpow (Or.inr ⟨hj', h0⟩), sub_add_cancel, hp,
    Real.one_rpow, div_eq_mul_inv, inv_div, mul_comm]

private lemma low_integral_log (t : ℝ) (ht : 2 ≤ t) :
    (∫ s in (1:ℝ)..(t^2), s^((0:ℝ)/2-1)) = 2 * log t := by
  have ht0 : 0 < t := by linarith
  simp only [zero_div, zero_sub, Real.rpow_neg_one]
  rw [integral_inv_of_pos zero_lt_one (pow_pos ht0 2)]
  simp [Real.log_pow]

theorem low_integral (j : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      (∫⁻ s in Ioc (1:ℝ) (t^2), ENNReal.ofReal (s^(j/2-1))) ≤
        ENNReal.ofReal (C * scale j 0 t) := by
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have hC : 2/j < 0 := div_neg_of_pos_of_neg (by norm_num) hj
    refine ⟨-(2/j), neg_pos.mpr hC, ?_⟩
    intro t ht
    rw [low_integral_real j t ht]
    apply ENNReal.ofReal_le_ofReal
    rw [low_integral_power j t hj.ne ht, scale, ite_eq_right (not_lt_of_ge hj.le),
      ite_eq_right hj.ne, neg_zero, Real.rpow_zero, mul_one]
    have ht0 : 0 ≤ t := by linarith
    have h : -1 ≤ t^j - 1 := by
      linarith [Real.rpow_nonneg ht0 j]
    simpa only [mul_neg_one] using mul_le_mul_of_nonpos_left h hC.le
  · subst j
    refine ⟨2, by norm_num, ?_⟩
    intro t ht
    rw [low_integral_real 0 t ht, low_integral_log t ht]
    simp [scale]
  · have hC : 0 < 2/j := div_pos (by norm_num) hj
    refine ⟨2/j, hC, ?_⟩
    intro t ht
    rw [low_integral_real j t ht]
    apply ENNReal.ofReal_le_ofReal
    rw [low_integral_power j t hj.ne' ht, scale, ite_eq_left hj, sub_zero]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hC.le

end
end Column.Rates
