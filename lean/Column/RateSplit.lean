-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RateKernel

@[expose] public section
namespace Column.Rates
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section

theorem split_integral {j r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 2 ≤ t) :
    (∫⁻ s in Ioi (1:ℝ), ENNReal.ofReal (radial j r t s)) ≤
      ENNReal.ofReal (t^(-r)) *
      (∫⁻ s in Ioc (1:ℝ) (t^2), ENNReal.ofReal (s^(j/2-1))) +
      ∫⁻ s in Ioi (t^2), ENNReal.ofReal (radial j r t s) := by
  have ht0 : 0 < t := by linarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 2)]
  have hsplit : Ioi (1 : ℝ) = Ioc 1 (t ^ 2) ∪ Ioi (t ^ 2) := by
    ext s
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hs
      rcases le_or_gt s (t ^ 2) with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr h
    · rintro (⟨hs, _⟩ | hs)
      · exact hs
      · exact lt_of_le_of_lt ht2 hs
  rw [hsplit]
  calc
    _ ≤ (∫⁻ s in Ioc (1 : ℝ) (t ^ 2), ENNReal.ofReal (radial j r t s)) +
        ∫⁻ s in Ioi (t ^ 2), ENNReal.ofReal (radial j r t s) := by
          apply lintegral_union_le
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 ≤ s := le_trans zero_le_one hs.1.le
      have hpow : (sqrt s + t) ^ (-r) ≤ t ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos ht0
          (le_add_of_nonneg_left (Real.sqrt_nonneg s)) (neg_nonpos.mpr hr.le)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le (-r))]
      apply ENNReal.ofReal_le_ofReal
      unfold radial
      rw [mul_comm (t ^ (-r))]
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hs0 _)

end
end Column.Rates
