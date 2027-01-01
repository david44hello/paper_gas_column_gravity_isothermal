-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RateKernel

@[expose] public section
namespace Column.Rates
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {θ q r t E : ℝ}

theorem rescale_power {B u v a : ℝ} (hB : 0 < B) (hu : 0 < u) (h : u ≤ B*v)
    (hv : 0 < v) (ha : 0 ≤ a) :
    v^(-a) ≤ B^a * u^(-a) := by
  have h₁ := Real.rpow_le_rpow_of_nonpos hu h (neg_nonpos.mpr ha)
  rw [Real.mul_rpow hB.le hv.le,Real.rpow_neg hB.le] at h₁
  exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hB a)).mp h₁

theorem rescale (hθ : 0 < θ) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t) (he : 0 ≤ E) :
    profile θ q r t E ≤
      ((max 1 θ)^(q/2)*(max 1 θ)^r) * kernel q r (1+2*E) t := by
  let B := max 1 θ
  have hb : 1 ≤ B := le_max_left _ _
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have hc : 1+2*E ≤ B*(1+2*E/θ) := by
    rw [mul_add,mul_one]
    refine add_le_add hb ?_
    calc
      2*E = θ*(2*E/θ) := (mul_div_cancel₀ _ hθ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hd : sqrt (1+2*E) + t ≤ B*(sqrt (1+2*E/θ) + t) := by
    rw [mul_add]
    refine add_le_add ?_ (le_mul_of_one_le_left ht hb)
    refine (sqrt_le_sqrt hc).trans ?_
    rw [Real.sqrt_mul hb'.le]
    have hbb : sqrt B ≤ B := (Real.sqrt_le_iff).2 ⟨hb'.le,by nlinarith⟩
    exact mul_le_mul_of_nonneg_right hbb (Real.sqrt_nonneg _)
  unfold profile kernel
  simp only [neg_div]
  refine (mul_le_mul (rescale_power hb' (by positivity) hc (by positivity)
    (by positivity : 0 ≤ q/2))
    (rescale_power hb' (by positivity) hd (by positivity) hr) (by positivity)
    (by positivity)).trans ?_
  exact le_of_eq (by unfold B; ring)

end
end Column.Rates
