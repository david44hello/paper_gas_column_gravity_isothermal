-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem
public import Column.Equilibrium
public import Column.Signed

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

abbrev Triple := V × Pair
def tripleMeasure : Measure Triple := (volume : Measure V).prod pairs

def before (M D : V → ℝ) (p : Triple) :=
  ‖p.1-p.2.1‖ * (M p.1 * D p.2.1)

def after (M D : V → ℝ) (p : Triple) := mixed M D p.1 p.2

def momentOne (D : V → ℝ) (v : V) := (1+‖v‖)* |D v|

def part (M D : V → ℝ) (v : V) :=
  (∫ p, mixed M D v p ∂pairs) - M v * frequency D v

theorem before_meas {M D : V → ℝ} (hM : Measurable M) (hD : Measurable D) :
    Measurable (before M D) :=
  (measurable_fst.sub measurable_snd.fst).norm.mul
    ((hM.comp measurable_fst).mul (hD.comp measurable_snd.fst))

theorem after_meas {M D : V → ℝ} (hM : Measurable M) (hD : Measurable D) :
    Measurable (after M D) := by
  unfold after mixed
  fun_prop

theorem part_sum (M D : V → ℝ) (v : V) :
    collision M D v = part M D v + part D M v := by
  unfold collision part
  ring

theorem momentOne_nonneg (D : V → ℝ) (v : V) : 0 ≤ momentOne D v :=
  mul_nonneg (by positivity) (abs_nonneg _)

end
end Column.Ancient
