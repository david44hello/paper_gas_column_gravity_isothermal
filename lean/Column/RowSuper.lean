-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabOperator

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma weighted_row_bound {A : Action Site} {k : Site → Draw → ℝ}
    (h : Represents drawMeasure previous k A) {f : C(Site,ℂ)}
    (hf : ∀ x, 1 ≤ (f x).re) {c : ℝ} (hc : 0 ≤ c)
    (hcf : ∀ x, (A f x).re ≤ c * (f x).re) (n : ℕ) (x : Site) :
    row A n x ≤ c ^ n * (f x).re := by
  induction n generalizing x with
  | zero =>
      simpa only [row_zero, pow_zero, one_mul] using hf x
  | succ n ih =>
      let g : Draw → ℂ := fun y => (k x y : ℂ) * f (previous x y)
      have hg : Integrable g drawMeasure := h.int x f
      have hr : Integrable (fun y => (g y).re) drawMeasure :=
        Complex.reCLM.integrable_comp hg
      have he : (∫ y, (g y).re ∂drawMeasure) = (A f x).re := by
        rw [h.apply f x]
        exact Complex.reCLM.integral_comp_comm hg
      rw [h.row_next n x]
      calc
        _ ≤ ∫ y, c ^ n * (g y).re ∂drawMeasure := by
          refine integral_mono_ae (h.row_integrable n x) (hr.const_mul (c ^ n)) ?_
          filter_upwards [h.positive x] with y hy
          change k x y * row A n (previous x y) ≤ c ^ n * (g y).re
          simp only [g, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rw [mul_left_comm (c ^ n)]
          exact mul_le_mul_of_nonneg_left (ih (previous x y)) hy
        _ = c ^ n * (A f x).re := by rw [integral_const_mul, he]
        _ ≤ c ^ n * (c * (f x).re) :=
          mul_le_mul_of_nonneg_left (hcf x) (pow_nonneg hc n)
        _ = c ^ (n + 1) * (f x).re := by rw [pow_succ, mul_assoc]

private lemma weighted_power_bound {A : Action Site} {k : Site → Draw → ℝ}
    (h : Represents drawMeasure previous k A) {f : C(Site,ℂ)}
    (hf : ∀ x, 1 ≤ (f x).re) {c : ℝ} (hc : 0 ≤ c)
    (hcf : ∀ x, (A f x).re ≤ c * (f x).re) (n : ℕ) :
    ‖A ^ n‖ ≤ c ^ n * ‖f‖ := by
  refine h.norm_le n (mul_nonneg (pow_nonneg hc n) (norm_nonneg f)) ?_
  intro x
  refine (weighted_row_bound h hf hc hcf n x).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm (f x)).trans (f.norm_coe_le_norm x)) (pow_nonneg hc n)

private lemma radius_of_power_bound {A : Action Site} {c M : ℝ}
    (hc : 0 ≤ c) (hM : 0 < M)
    (hb : ∀ n : ℕ, ‖A ^ n‖ ≤ c ^ n * M) : rad A ≤ c := by
  have hlim : Tendsto (fun n : ℕ => ‖A ^ n‖ ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (rad A)) := by
    simpa only [one_div] using rad_limit A
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) :=
    tendsto_const_nhds
  have hroot : Tendsto (fun n : ℕ => M ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using hconst.rpow hinv (Or.inl hM.ne')
  have hupper : Tendsto (fun n : ℕ => c * M ^ ((n : ℝ)⁻¹))
      atTop (𝓝 c) := by
    simpa only [mul_one] using hroot.const_mul c
  refine le_of_tendsto_of_tendsto hlim hupper ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnonneg : 0 ≤ ‖A ^ n‖ := norm_nonneg (A ^ n)
  have hh := Real.rpow_le_rpow hnonneg (hb n)
    (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  rw [Real.mul_rpow (pow_nonneg hc n) hM.le, ← Real.rpow_natCast_mul hc,
    mul_inv_cancel₀ hn', Real.rpow_one] at hh
  exact hh

theorem upper_by_weight {A : Action Site} {k : Site → Draw → ℝ}
    (h : Represents drawMeasure previous k A) {f : C(Site,ℂ)}
    (hf : ∀ x, 1 ≤ (f x).re) {c : ℝ} (hc : 0 ≤ c)
    (hcf : ∀ x, (A f x).re ≤ c * (f x).re) : rad A ≤ c := by
  let x₀ : Site :=
    (⟨0, le_rfl, zero_le_one⟩, Classical.choice (inferInstance : Nonempty Direction))
  have hpos : 0 < ‖f‖ := by
    calc
      0 < (1 : ℝ) := zero_lt_one
      _ ≤ (f x₀).re := hf x₀
      _ ≤ ‖f x₀‖ := Complex.re_le_norm _
      _ ≤ ‖f‖ := f.norm_coe_le_norm x₀
  exact radius_of_power_bound hc hpos (weighted_power_bound h hf hc hcf)

end
end Column.Slab
