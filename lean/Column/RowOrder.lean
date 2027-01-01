-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.IntegralAction

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace Y] {μ : Measure Y} {p : X → Y → X} {k l : X → Y → ℝ}
  {A B : Action X} {c : ℝ}

theorem row_le (A : Action X) (n : ℕ) (x : X) : row A n x ≤ ‖A^n‖ := by
  unfold row
  apply (Complex.re_le_norm _).trans
  apply (((A^n) 1).norm_coe_le_norm x).trans
  simpa only [norm_one,mul_one] using (A^n).le_opNorm (1 : C(X,ℂ))

theorem Represents.norm_le (h : Represents μ p k A) (n : ℕ)
    (hc : 0 ≤ c) (hb : ∀ x, row A n x ≤ c) : ‖A^n‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro F
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  exact (h.power_point n F x).trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

theorem Represents.rad_le (h : Represents μ p k A) (hc : 0 ≤ c)
    (hb : ∀ x, (∫ y, k x y ∂μ) ≤ c) : rad A ≤ c := by
  apply le_of_tendsto (rad_limit A)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hh : ‖A‖ ≤ c := by
    have h₁ : ‖A^1‖ ≤ c := by
      refine h.norm_le 1 hc fun x => ?_
      rw [h.row_next]
      simp only [row_zero,mul_one]
      exact hb x
    rwa [pow_one] at h₁
  have hh' := Real.rpow_le_rpow (norm_nonneg _) ((norm_pow_le A n).trans
    (pow_le_pow_left₀ (norm_nonneg _) hh n)) (show 0 ≤ 1/(n:ℝ) by positivity)
  rwa [← Real.rpow_natCast_mul hc,mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0),
    Real.rpow_one] at hh'

theorem Represents.rad_mono (ha : Represents μ p k A) (hb : Represents μ p l B)
    (hle : ∀ x, k x ≤ᵐ[μ] l x) : rad A ≤ rad B := by
  have hs (n : ℕ) (x : X) : row A n x ≤ row B n x := by
    induction n generalizing x with
    | zero => rw [row_zero,row_zero]
    | succ n ih =>
      rw [ha.row_next,hb.row_next]
      apply integral_mono_ae (ha.row_integrable n x) (hb.row_integrable n x)
      filter_upwards [hle x,hb.positive x] with y hy hy'
      exact mul_le_mul hy (ih _) (ha.row_nonneg _ _) hy'
  exact rad_order fun n => ha.norm_le n (norm_nonneg _) fun x => (hs n x).trans (row_le _ _ _)

theorem Represents.rad_ge (h : Represents μ p k A) (hc : 0 ≤ c)
    (hb : ∀ x, c ≤ ∫ y, k x y ∂μ) : c ≤ rad A := by
  have hs (n : ℕ) (x : X) : c^n ≤ row A n x := by
    induction n generalizing x with
    | zero => rw [pow_zero,row_zero]
    | succ n ih =>
      rw [h.row_next,pow_succ']
      refine (mul_le_mul_of_nonneg_right (hb x) (pow_nonneg hc n)).trans ?_
      rw [← integral_mul_const]
      apply integral_mono_ae ((h.finite x).mul_const _) (h.row_integrable n x)
      filter_upwards [h.positive x] with y hy
      exact mul_le_mul_of_nonneg_left (ih _) hy
  obtain ⟨x⟩ := ‹Nonempty X›
  exact rad_lower hc fun n => (hs n x).trans (row_le _ _ _)

end
end Column.Slab
