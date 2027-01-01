-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.EnergyTails
public import Mathlib.Tactic

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

theorem tail_limit {u : State} {g : ℝ} (hu : Measurable u) (hfin : amount g u ≠ ⊤) :
    Tendsto (fun R => tail g R u) atTop (𝓝 0) := by
  let F (R : ℝ) (z : Point) := if R ≤ 1 + E g z then ENNReal.ofReal (E g z * u z) else 0
  have hle : ∀ᶠ R in (atTop : Filter ℝ), ∀ᵐ z ∂space, F R z ≤ ENNReal.ofReal (E g z * u z) := by
    exact Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => by
      unfold F
      split_ifs <;> simp))
  have hlim : ∀ᵐ z ∂space, Tendsto (fun R => F R z) atTop (𝓝 0) := by
    refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1+E g z)] with R hr
    simp [F,not_le.mpr hr]
  simpa only [tail,F,lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence
    (F := F) (f := fun _ => 0) _ (Eventually.of_forall fun R => tail_meas g R hu) hle hfin hlim

end
end Column.Isolated
