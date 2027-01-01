-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem
public import Column.Equilibrium

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem thermal_pair (m x : ℝ) (v : V)
    (hi : Integrable (fun w => ‖v-w‖ * background m x w)) :
    FiniteTerms (background m x) (background m x) v ∧
      collision (background m x) (background m x) v = 0 := by
  let M := background m x
  have : IsProbabilityMeasure angular := angular_prob
  have hmix : mixed M M v = fun p : Pair => (‖v-p.1‖ * M p.1) * M v := by
    funext p
    unfold mixed
    rw [mul_assoc, mul_assoc ‖v-p.1‖ (M p.1) (M v), mul_comm (M p.1) (M v)]
    exact congrArg (fun a : ℝ => ‖v-p.1‖ * a)
      (detailed_balance m 1 1 0 x v p.1 p.2)
  have hint : Integrable (mixed M M v) pairs := by
    rw [hmix]
    exact hi.mul_prod (integrable_const (μ := angular) (M v))
  have hgain : (∫ p, mixed M M v p ∂pairs) = frequency M v * M v := by
    unfold pairs at hint ⊢
    rw [integral_prod _ hint]
    exact gain_eq_loss m 1 1 0 x v
  refine ⟨⟨hint, hint, hi⟩, ?_⟩
  change collision M M v = 0
  unfold collision
  rw [hgain]
  ring

end
end Column.Ancient
