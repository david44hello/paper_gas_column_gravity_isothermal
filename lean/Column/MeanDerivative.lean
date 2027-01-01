-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

theorem mean_from_tilt {u r : State} {m θ : ℝ} (ht : 0 < θ)
    (hu : Integrable u space) (hm : (∫ z, u z ∂space) = m)
    (hpos : ∀ᵐ z ∂space, 0 ≤ u z ∧ 0 ≤ r z)
    (hr : Measurable r)
    (htilt : ∀ s : ℝ, s < 1 →
      Integrable (fun z => exp (s*r z/θ)*u z) space ∧
      (∫ z, exp (s*r z/θ)*u z ∂space) = m*(1-s)^(-(5:ℝ)/2)) :
    Integrable (fun z => r z*u z) space ∧
    (∫ z, r z*u z ∂space) = m*(5/2*θ) := by
  have hru : Integrable (fun z => r z*u z) space := by
    refine ((htilt (1/2) (by norm_num)).1.const_mul (2*θ)).mono'
      (hr.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    filter_upwards [hpos] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg hz.2 hz.1),← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hz.1
    have he : 1/2 * r z/θ ≤ exp (1/2*r z/θ) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have he' := (div_le_iff₀ ht).mp he
    linarith
  refine ⟨hru,?_⟩
  let K := ∫ z, r z*u z ∂space
  let A := fun s : ℝ => m*(1-s)^(-(5:ℝ)/2) - (m+s/θ*K)
  have hmin : IsLocalMin A 0 := by
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1)] with s hs
    have hineq : (∫ z, u z + s/θ*(r z*u z) ∂space) ≤
        (∫ z, exp (s*r z/θ)*u z ∂space) := by
      refine integral_mono_ae (hu.add (hru.const_mul _)) (htilt s hs).1 ?_
      filter_upwards [hpos] with z hz
      have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s*r z/θ)) hz.1
      rw [show (s*r z/θ+1)*u z = u z + s/θ*(r z*u z) by ring] at hl
      exact hl
    rw [integral_add hu (hru.const_mul _),integral_const_mul,hm,(htilt s hs).2] at hineq
    simpa [A,K] using sub_nonneg.mpr hineq
  have h₁ := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' (0:ℝ))).rpow_const
    (p := -(5:ℝ)/2) (by norm_num)
  have h₂ := (((hasDerivAt_id' (0:ℝ)).div_const θ).mul_const K).const_add m
  have hz := hmin.hasDerivAt_eq_zero ((h₁.const_mul m).sub h₂)
  simp [Pi.sub_apply] at hz
  change K = _
  field_simp at hz
  linarith

end
end Column.Isolated
