-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightWeight
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma grazing_split {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    (f g : ℝ → ℝ) (hf : Continuous f)
    (hfg : ∀ z ∈ Icc s 1, f z * (s / z) = g z) :
    (∫ z in Ioc (0:ℝ) 1, f z * grazingBound s z) =
      (∫ z in (0:ℝ)..s, f z) + (∫ z in s..(1:ℝ), g z) := by
  let F : ℝ → ℝ := fun z => f z * (s / max s z)
  have hmax : Continuous (fun z : ℝ => max s z) :=
    continuous_const.max continuous_id
  have hF : Continuous F := by
    exact hf.mul (continuous_const.div hmax
      (fun z => (lt_of_lt_of_le hs.1 (le_max_left s z)).ne'))
  have he : (∫ z in Ioc (0:ℝ) 1, f z * grazingBound s z) =
      ∫ z in (0:ℝ)..1, F z := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    change f z * grazingBound s z = f z * (s / max s z)
    rw [grazingBound, ite_eq_right hz.1.ne', abs_of_pos hz.1]
    rcases le_total z s with h | h
    · have hdiv : 1 ≤ s / z := (le_div_iff₀ hz.1).2 (by simpa using h)
      rw [min_eq_left hdiv, max_eq_left h, div_self hs.1.ne']
    · have hdiv : s / z ≤ 1 := (div_le_iff₀ hz.1).2 (by simpa using h)
      rw [min_eq_right hdiv, max_eq_right h]
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable 0 s) (hF.intervalIntegrable s 1)]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hs.1.le] at hz
    change f z * (s / max s z) = f z
    rw [max_eq_left hz.2, div_self hs.1.ne', mul_one]
  · apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hs.2] at hz
    change f z * (s / max s z) = g z
    rw [max_eq_right hz.1]
    exact hfg z hz

open intervalIntegral in
private lemma grazing_square_integral (s : ℝ) :
    (∫ z in (0:ℝ)..s, z^2) = s^3 / 3 := by
  rw [integral_pow]
  norm_num

open intervalIntegral in
private lemma grazing_linear_integral (s : ℝ) :
    (∫ z in s..(1:ℝ), z) = (1-s^2) / 2 := by
  have h : (∫ z in s..(1:ℝ), z^1) = (1-s^2) / 2 := by
    rw [integral_pow]
    norm_num
  simpa only [pow_one] using h

private lemma grazing_inv_integral {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    IntervalIntegrable (fun z : ℝ => z⁻¹) volume s 1 ∧
    (∫ z in s..(1:ℝ), z⁻¹) = log (1/s) := by
  have hne : ∀ z ∈ uIcc s 1, z ≠ (0 : ℝ) := by
    rw [uIcc_of_le hs.2]
    intro z hz
    exact (lt_of_lt_of_le hs.1 hz.1).ne'
  have hc : ContinuousOn (fun z : ℝ => z⁻¹) (uIcc s 1) :=
    continuousOn_id.inv₀ hne
  have hi : IntervalIntegrable (fun z : ℝ => z⁻¹) volume s 1 :=
    hc.intervalIntegrable
  refine ⟨hi, ?_⟩
  rw [Real.log_div one_ne_zero hs.1.ne']
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => Real.hasDerivAt_log (hne z hz)) hi

theorem grazing_integral {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    4*(∫ z in Ioc (0:ℝ) 1, z^2*grazingBound s z) = 2*s - 2/3*s^3 ∧
    2*(∫ z in Ioc (0:ℝ) 1, (1-z^2)*grazingBound s z) =
      s + 2*s*log (1/s) + 1/3*s^3 := by
  have hsq := grazing_split hs (fun z => z^2) (fun z => s*z)
    (by fun_prop) (by
      intro z hz
      have hz0 : 0 < z := lt_of_lt_of_le hs.1 hz.1
      field_simp)
  have hcomp := grazing_split hs (fun z => 1-z^2)
    (fun z => s*(z⁻¹-z)) (by fun_prop) (by
      intro z hz
      have hz0 : 0 < z := lt_of_lt_of_le hs.1 hz.1
      field_simp)
  obtain ⟨hinv, hlog⟩ := grazing_inv_integral hs
  have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 s :=
    continuous_const.intervalIntegrable _ _
  have hpow : IntervalIntegrable (fun z : ℝ => z^2) volume 0 s :=
    (show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable _ _
  have hid : IntervalIntegrable (fun z : ℝ => z) volume s 1 :=
    continuous_id.intervalIntegrable _ _
  constructor
  · rw [hsq, intervalIntegral.integral_const_mul,
      grazing_square_integral, grazing_linear_integral]
    ring
  · rw [hcomp, intervalIntegral.integral_sub hone hpow,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hinv hid,
      intervalIntegral.integral_const, smul_eq_mul,
      grazing_square_integral, grazing_linear_integral, hlog]
    ring

end
end Column.Slab
