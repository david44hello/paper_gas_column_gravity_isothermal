-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.OddMajorant
public import Column.OddReduction
public import Column.WallSign

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

/-- The first angular moment controls all functions odd under vertical
reflection. The weights at a zero vertical component are immaterial. -/
theorem odd_energy {q : ℝ} (hq : 5 ≤ q) {f g : Direction → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ v, |f v| ≤ 1) (bg : ∀ v, |g v| ≤ 1)
    (he : ∀ v, angularGain q f v = g v) :
    (∫ v, f v*(g v-f v) ∂angular) ≤ ∫ v, f (reflected v)*(g v-f v) ∂angular := by
  let _ := Column.angular_prob
  let M := oddMajor q (skew f)
  have hm : Integrable (Function.uncurry M) (angular.prod angular) :=
    (odd_major_int hq (skew_meas hf) (skew_abs bf)).1
  have hr : (∫ v, (∫ w, M v w ∂angular) ∂angular) ≤ ∫ v, (skew f v)^2 ∂angular := by
    rw [show (∫ v, (∫ w, M v w ∂angular) ∂angular) =
      4/(q-1) * ∫ v, (skew f v)^2 ∂angular from
        (odd_major_int hq (skew_meas hf) (skew_abs bf)).2]
    exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _)
      ((div_le_one (by linarith : 0 < q-1)).mpr (by linarith))
  have h₁ : Integrable (fun v => ∫ w, M v w ∂angular) angular := hm.integral_prod_left
  have h₂ : Integrable (fun v => ∫ w, M w v ∂angular) angular := hm.integral_prod_right
  apply odd_reduction hf hg bf bg
  trans ∫ v, (∫ w, M v w ∂angular) + (∫ w, M w v ∂angular) ∂angular
  · apply integral_mono_ae (skew_pair_int hf hg bf bg) (h₁.add h₂)
    filter_upwards [ae_vertical,hm.prod_left_ae,hm.prod_right_ae] with v hv h₃ h₄
    have hi : Integrable (fun w => M v w) angular := h₄
    have hj : Integrable (fun w => M w v) angular := h₃
    have hsk : skew g v = ∫ w, oddKernel q v w * skew f w ∂angular := by
      simp only [skew,gain_odd hq hf bf,he]
    change 2*skew f v*skew g v ≤ (∫ w, M v w ∂angular) + (∫ w, M w v ∂angular)
    rw [hsk,← integral_const_mul,← integral_add hi hj]
    let L := fun w => 2*skew f v * (oddKernel q v w*skew f w)
    by_cases hL : Integrable L angular
    · apply integral_mono_ae hL (hi.add hj)
      filter_upwards [ae_vertical] with w hw
      change 2*skew f v*(oddKernel q v w*skew f w) ≤ M v w+M w v
      unfold M oddMajor
      rw [odd_symm q w v]
      refine le_trans (le_of_eq ?_) (odd_pair_bound (odd_sign hq v w) hv hw (skew f v) (skew f w))
      ring
    · change (∫ w, L w ∂angular) ≤ _
      rw [integral_undef hL]
      exact integral_nonneg fun w =>
        add_nonneg (odd_major_nonneg hq _ _ _) (odd_major_nonneg hq _ _ _)
  · rw [integral_add h₁ h₂,← integral_integral_swap hm,two_mul]
    exact add_le_add hr hr

end
end Column.Slab
