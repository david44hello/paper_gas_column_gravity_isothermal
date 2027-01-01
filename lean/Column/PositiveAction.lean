-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabOperator

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem positive_action {A : Action Site} {k : Site → Draw → ℝ}
    (h : Represents drawMeasure previous k A) {f : C(Site,ℂ)}
    (hf : ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) (x : Site) :
    0 ≤ (A f x).re ∧ (A f x).im = 0 := by
  have hre :
      (∫ y, ((k x y : ℂ) * f (previous x y)).re ∂drawMeasure) =
        (∫ y, (k x y : ℂ) * f (previous x y) ∂drawMeasure).re := by
    exact integral_re (h.int x f)
  have him :
      (∫ y, ((k x y : ℂ) * f (previous x y)).im ∂drawMeasure) =
        (∫ y, (k x y : ℂ) * f (previous x y) ∂drawMeasure).im := by
    exact integral_im (h.int x f)
  rw [h.apply f x, ← hre, ← him]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [h.positive x] with y hy
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_nonneg hy (hf (previous x y)).1
  · have hz : ∀ z, (f z).im = 0 := fun z => (hf z).2
    simp [Complex.mul_im, hz]

theorem positive_power {A : Action Site} {k : Site → Draw → ℝ}
    (h : Represents drawMeasure previous k A) (n : ℕ) (x : Site) :
    0 ≤ ((A^n) (1 : C(Site,ℂ)) x).re ∧ ((A^n) (1 : C(Site,ℂ)) x).im = 0 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero]
    change 0 ≤ (1 : ℂ).re ∧ (1 : ℂ).im = 0
    simp
  | succ n ih =>
    rw [pow_succ']
    exact positive_action h (f := (A^n) (1 : C(Site,ℂ))) ih x

end
end Column.Slab
