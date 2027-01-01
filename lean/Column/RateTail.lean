-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RateKernel

@[expose] public section
namespace Column.Rates
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section

private theorem radial_tail_le {j r t s : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hs : 0 < s) :
    radial j r t s ≤ s ^ ((j-r)/2-1) := by
  unfold radial
  calc
    s ^ (j/2-1) * (sqrt s+t) ^ (-r)
        ≤ s ^ (j/2-1) * (sqrt s) ^ (-r) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hs.le _)
      exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hs)
        (le_add_of_nonneg_right ht.le) (neg_nonpos.mpr hr.le)
    _ = s ^ ((j-r)/2-1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
      congr 1
      ring

private theorem tail_rpow_integral {j r t : ℝ} (hj : j < r) (ht : 0 < t) :
    (∫ s in Ioi (t^2), s ^ ((j-r)/2-1)) = 2 / (r-j) * t^(j-r) := by
  have ha : (j-r)/2-1 < -1 := by linarith
  have ht2 : 0 < t^2 := by positivity
  have hd : 0 < r-j := sub_pos.mpr hj
  have hp : (t^2) ^ ((j-r)/2-1+1) = t ^ (j-r) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have hden : (j-r)/2-1+1 = -((r-j)/2) := by ring
  rw [integral_Ioi_rpow_of_lt ha ht2, hp, hden]
  field_simp

theorem tail_integral {j r : ℝ} (hr : 0 < r) (hj : j < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      (∫⁻ s in Ioi (t^2), ENNReal.ofReal (radial j r t s)) ≤
        ENNReal.ofReal (C * t^(j-r)) := by
  refine ⟨2 / (r-j), div_pos (by positivity) (sub_pos.mpr hj), ?_⟩
  intro t ht
  have ht0 : 0 < t := by linarith
  have ht2 : 0 < t^2 := by positivity
  have ha : (j-r)/2-1 < -1 := by linarith
  calc
    (∫⁻ s in Ioi (t^2), ENNReal.ofReal (radial j r t s))
        ≤ ∫⁻ s in Ioi (t^2), ENNReal.ofReal (s ^ ((j-r)/2-1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      apply ENNReal.ofReal_le_ofReal
      exact radial_tail_le hr ht0 (ht2.trans (mem_Ioi.mp hs))
    _ = ENNReal.ofReal (∫ s in Ioi (t^2), s ^ ((j-r)/2-1)) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal
      · exact integrableOn_Ioi_rpow_of_lt ha ht2
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact Real.rpow_nonneg (ht2.trans (mem_Ioi.mp hs)).le _
    _ = ENNReal.ofReal (2 / (r-j) * t^(j-r)) := by
      rw [tail_rpow_integral hj ht0]

end
end Column.Rates
