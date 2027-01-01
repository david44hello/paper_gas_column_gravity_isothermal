-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabGelfand
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace Y]
  {μ : Measure Y} {p : X → Y → X} {k : X → Y → ℝ} {A : Action X}

def row (A : Action X) (n : ℕ) (x : X) := ((A^n) 1 x).re

theorem row_zero (A : Action X) (x : X) : row A 0 x = 1 := by
  rw [row,pow_zero]
  rfl

theorem Represents.bound_integral (h : Represents μ p k A) (x : X) (F : C(X,ℂ)) :
    Integrable (fun y => k x y * ‖F (p x y)‖) μ := by
  refine ((h.finite x).mul_const ‖F‖).mono'
    ((h.finite x).aestronglyMeasurable.mul
      (h.sample x F).norm.aestronglyMeasurable) ?_
  filter_upwards [h.positive x] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg hy (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) hy

theorem Represents.int (h : Represents μ p k A) (x : X) (F : C(X,ℂ)) :
    Integrable (fun y => (k x y : ℂ) * F (p x y)) μ := by
  refine (h.bound_integral x F).mono'
    ((h.finite x).ofReal.aestronglyMeasurable.mul (h.sample x F).aestronglyMeasurable) ?_
  filter_upwards [h.positive x] with y hy
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hy]

theorem Represents.row_integrable (h : Represents μ p k A) (n : ℕ) (x : X) :
    Integrable (fun y => k x y * row A n (p x y)) μ := by
  have hi : Integrable (fun y => ((k x y : ℂ) * (A^n) 1 (p x y)).re) μ :=
    (h.int x ((A^n) 1)).re
  simpa only [row,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hi

theorem Represents.row_next (h : Represents μ p k A) (n : ℕ) (x : X) :
    row A (n+1) x = ∫ y, k x y * row A n (p x y) ∂μ := by
  rw [row,pow_succ']
  change (A ((A^n) 1) x).re = _
  rw [h.apply]
  refine (integral_re (h.int x ((A^n) 1))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  change ((k x y : ℂ) * (A^n) 1 (p x y)).re = _
  simp only [row,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem Represents.row_nonneg (h : Represents μ p k A) (n : ℕ) (x : X) :
    0 ≤ row A n x := by
  induction n generalizing x with
  | zero => rw [row_zero]; exact zero_le_one
  | succ n ih =>
    rw [h.row_next]
    apply integral_nonneg_of_ae
    filter_upwards [h.positive x] with y hy
    exact mul_nonneg hy (ih _)

theorem Represents.norm_image (h : Represents μ p k A) (x : X) (F : C(X,ℂ)) :
    ‖A F x‖ ≤ ∫ y, k x y * ‖F (p x y)‖ ∂μ := by
  rw [h.apply]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [h.positive x] with y hy
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hy]

theorem Represents.power_point (h : Represents μ p k A) (n : ℕ) (F : C(X,ℂ)) (x : X) :
    ‖(A^n) F x‖ ≤ row A n x * ‖F‖ := by
  induction n generalizing x with
  | zero =>
    rw [row_zero,pow_zero,one_mul]
    exact F.norm_coe_le_norm x
  | succ n ih =>
    rw [h.row_next,pow_succ',← integral_mul_const]
    refine (h.norm_image x ((A^n) F)).trans ?_
    refine integral_mono_ae (h.bound_integral _ _) ((h.row_integrable n x).mul_const _) ?_
    filter_upwards [h.positive x] with y hy
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _) hy

end
end Column.Slab
