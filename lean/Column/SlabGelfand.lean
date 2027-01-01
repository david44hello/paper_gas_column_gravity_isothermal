-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem rad_nonneg (A : Action X) : 0 ≤ rad A := ENNReal.toReal_nonneg

theorem rad_limit (A : Action X) :
    Tendsto (fun n : ℕ => ‖A^n‖ ^ (1/(n:ℝ))) atTop (𝓝 (rad A)) := by
  have htop : spectralRadius ℂ A ≠ ⊤ := by
    exact (spectrum.spectralRadius_eq_gelfandRadius A).trans_ne ENNReal.ofReal_ne_top
  have h := (ENNReal.tendsto_toReal htop).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A)
  apply h.congr'
  filter_upwards with n
  exact ENNReal.toReal_ofReal (by positivity)

theorem rad_order {A B : Action X} (h : ∀ n : ℕ, ‖A^n‖ ≤ ‖B^n‖) :
    rad A ≤ rad B := by
  exact le_of_tendsto_of_tendsto (rad_limit A) (rad_limit B)
    (Eventually.of_forall fun n => Real.rpow_le_rpow (norm_nonneg _) (h n) (by positivity))

theorem rad_lower {A : Action X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, c^n ≤ ‖A^n‖) : c ≤ rad A := by
  apply ge_of_tendsto (rad_limit A)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hh := Real.rpow_le_rpow (pow_nonneg hc n) (h n) (show 0 ≤ 1/(n:ℝ) by positivity)
  rwa [← Real.rpow_natCast_mul hc,mul_one_div_cancel hn',Real.rpow_one] at hh

theorem rad_log_bound {A B D : Action X} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ n : ℕ, ‖A^n‖ ≤ ‖B^n‖^x * ‖D^n‖^y) :
    rad A ≤ rad B ^ x * rad D ^ y := by
  apply le_of_tendsto_of_tendsto (rad_limit A)
    (((rad_limit B).rpow_const (Or.inr hx.le)).mul
      ((rad_limit D).rpow_const (Or.inr hy.le)))
  filter_upwards with n
  have hh := Real.rpow_le_rpow (norm_nonneg _) (h n) (show 0 ≤ 1/(n:ℝ) by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_mul (norm_nonneg _),mul_comm x,mul_comm y,Real.rpow_mul (norm_nonneg _),
    Real.rpow_mul (norm_nonneg _)] at hh
  exact hh

end
end Column.Slab
