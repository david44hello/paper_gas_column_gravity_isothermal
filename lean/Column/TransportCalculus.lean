-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TransportData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma leg_derivative_algebra (m u c a e d z : ℝ) (h : e*d = 1) :
    e * (-m * (1/u)) * (c + m*a) + e * (m * (-(d*z) * (-1/u))) =
      m * (z - e * (c + m*a)) / u := by
  calc
    _ = m * (e*d*z - e * (c + m*a)) / u := by ring
    _ = _ := by rw [h, one_mul]

theorem leg_derivative {m u b c : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hu : u ≠ 0) (x : ℝ) :
    let H := fun y : ℝ => exp (-m*((y-b)/u)) *
      (c+m*∫ t in (-(y-b)/u)..0, exp (-m*t)*f (b-t*u))
    HasDerivAt H (m*(f x-H x)/u) x := by
  let s := fun y : ℝ => -(y-b)/u
  let g := fun t : ℝ => exp (-m*t)*f (b-t*u)
  let J := fun z : ℝ => ∫ t in z..0, g t
  let E := fun y : ℝ => exp (-m*((y-b)/u))
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hJ : HasDerivAt J (-(g (s x))) (s x) := by
    exact intervalIntegral.integral_hasDerivAt_left
      (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hs : HasDerivAt s (-1/u) x := by
    exact ((hasDerivAt_id' x).sub_const b).neg.div_const u
  have hE : HasDerivAt E (E x * (-m * (1/u))) x := by
    exact ((((hasDerivAt_id' x).sub_const b).div_const u).const_mul (-m)).exp
  have harg : b - s x * u = x := by
    unfold s
    rw [div_mul_cancel₀ _ hu]
    ring
  have hgx : g (s x) = exp (-m*s x) * f x := by
    unfold g
    rw [harg]
  have hcancel : E x * exp (-m*s x) = 1 := by
    unfold E s
    rw [← Real.exp_add]
    have hz : -m * ((x-b)/u) + -m * (-(x-b)/u) = 0 := by ring
    rw [hz, Real.exp_zero]
  rw [hgx] at hJ
  change HasDerivAt (fun y => E y * (c + m * J (s y)))
    (m * (f x - E x * (c + m * J (s x))) / u) x
  rw [← leg_derivative_algebra m u c (J (s x)) (E x) (exp (-m*s x)) (f x) hcancel]
  exact hE.mul (((hJ.comp x hs).const_mul m).const_add c)

end
end Column.Slab
