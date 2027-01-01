-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma vertical_even_int {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ z ∈ Icc (-1:ℝ) 1, |f z| ≤ 1)
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb' : b ≤ 1) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  change Integrable f (volume.restrict (Ioc a b))
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc a b)) :=
    integrable_const _
  refine h1.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [Real.norm_eq_abs]
  exact hb z ⟨ha.trans hz.1.le, hz.2.trans hb'⟩

private lemma vertical_even_halves {f : ℝ → ℝ} (he : ∀ z, f (-z) = f z) :
    (∫ z in (-1:ℝ)..0, f z) = ∫ z in (0:ℝ)..1, f z := by
  calc
    _ = ∫ z in (0:ℝ)..1, f (-z) := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
    _ = _ := by simp only [he]

theorem vertical_even {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ z ∈ Icc (-1:ℝ) 1, |f z| ≤ 1) (he : ∀ z, f (-z) = f z) :
    (∫ w : Direction, f (w.val 0) ∂angular) = ∫ z in Ioc (0:ℝ) 1, f z := by
  have hv : Measurable (fun w : Direction => w.val 0) := by fun_prop
  have hl : IntervalIntegrable f volume (-1) 0 :=
    vertical_even_int hf hb le_rfl (by norm_num) zero_le_one
  have hr : IntervalIntegrable f volume 0 1 :=
    vertical_even_int hf hb (by norm_num) zero_le_one le_rfl
  calc
    _ = ∫ z, f z ∂Measure.map (fun w : Direction => w.val 0) angular :=
      (integral_map hv.aemeasurable hf.aestronglyMeasurable).symm
    _ = (1/2 : ℝ) * (∫ z in (-1:ℝ)..1, f z) := by
      rw [vertical_law, integral_smul_measure,
        ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),
        smul_eq_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    _ = _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,
        vertical_even_halves he,
        intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
      ring

end
end Column.Slab
