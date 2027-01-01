-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.AngularSymmetric

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def oddMajor (q : ℝ) (f : Direction → ℝ) (v w : Direction) :=
  (oddKernel q v w * w.val 0) * ((f v)^2 / v.val 0)

private lemma odd_ratio_nonneg {d u v : ℝ} (hs : 0 ≤ d*(u*v)) (a : ℝ) :
    0 ≤ (d*v)*(a^2/u) := by
  by_cases hu : u = 0
  · simp [hu]
  have he : (d*v)*(a^2/u) = d*(u*v)*(a^2/u^2) := by
    field_simp
  rw [he]
  exact mul_nonneg hs (div_nonneg (sq_nonneg a) (sq_nonneg u))

theorem odd_major_nonneg {q : ℝ} (hq : 5 ≤ q) (f : Direction → ℝ) (v w : Direction) :
    0 ≤ oddMajor q f v w := by
  exact odd_ratio_nonneg (odd_sign hq v w) (f v)

private lemma odd_major_meas (q : ℝ) {f : Direction → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (oddMajor q f)) := by
  have hz : Measurable (fun v : Direction => v.val 0) := by
    apply Continuous.measurable
    fun_prop
  have hr : Measurable (fun z : Direction × Direction => (reflected z.1, z.2)) :=
    (reflected_mp.measurable.comp measurable_fst).prodMk measurable_snd
  have hs := scattering_joint_meas q
  have hk : Measurable (fun z : Direction × Direction => oddKernel q z.1 z.2) := by
    unfold oddKernel
    exact (hs.sub (hs.comp hr)).div measurable_const
  change Measurable (fun z : Direction × Direction =>
    (oddKernel q z.1 z.2 * z.2.val 0) * ((f z.1)^2 / z.1.val 0))
  exact (hk.mul (hz.comp measurable_snd)).mul
    (((hf.comp measurable_fst).pow_const (2 : ℕ)).div (hz.comp measurable_fst))

private lemma odd_major_section {q : ℝ} (hq : 5 ≤ q)
    (f : Direction → ℝ) (v : Direction) :
    Integrable (oddMajor q f v) angular := by
  exact (odd_moment hq v).1.mul_const ((f v)^2 / v.val 0)

private lemma odd_major_row {q : ℝ} (hq : 5 ≤ q) (f : Direction → ℝ) :
    (fun v => ∫ w, oddMajor q f v w ∂angular) =ᵐ[angular]
      (fun v => 4/(q-1) * (f v)^2) := by
  filter_upwards [ae_vertical] with v hv
  simp only [oddMajor]
  rw [integral_mul_const, (odd_moment hq v).2, mul_assoc,
    mul_comm (v.val 0), div_mul_cancel₀ _ hv]

theorem odd_major_int {q : ℝ} (hq : 5 ≤ q) {f : Direction → ℝ}
    (hf : Measurable f) (bf : ∀ v, |f v| ≤ 1) :
    Integrable (Function.uncurry (oddMajor q f)) (angular.prod angular) ∧
    (∫ v, (∫ w, oddMajor q f v w ∂angular) ∂angular) =
      4/(q-1) * ∫ v, (f v)^2 ∂angular := by
  let _ := Column.angular_prob
  have hi : Integrable (fun v => (f v)^2) angular := by
    refine (integrable_const (μ := angular) (1 : ℝ)).mono'
      (hf.pow_const (2 : ℕ)).aestronglyMeasurable ?_
    refine ae_of_all _ fun v => ?_
    simpa only [Real.norm_eq_abs, abs_pow, one_pow] using
      pow_le_pow_left₀ (abs_nonneg (f v)) (bf v) 2
  have hrow := odd_major_row hq f
  constructor
  · rw [integrable_prod_iff (odd_major_meas q hf).aestronglyMeasurable]
    constructor
    · exact ae_of_all _ fun v => odd_major_section hq f v
    · change Integrable (fun v => ∫ w, ‖oddMajor q f v w‖ ∂angular) angular
      have hn (v w : Direction) : ‖oddMajor q f v w‖ = oddMajor q f v w := by
        rw [Real.norm_eq_abs, abs_of_nonneg (odd_major_nonneg hq f v w)]
      simp only [hn]
      exact (hi.const_mul (4/(q-1))).congr hrow.symm
  · rw [integral_congr_ae hrow, integral_const_mul]

end
end Column.Slab
