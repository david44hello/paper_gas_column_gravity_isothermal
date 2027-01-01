-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Mass
public import Column.EnergyLimit

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {g m e₀ θ : ℝ}

theorem cloud_mass_zero (hg : 0 < g) (hm : 0 < m) (ht : 0 < θ) :
    mass (cloud m g θ 0) = ENNReal.ofReal m := by
  have hm' : Measurable (fun z => ENNReal.ofReal (cloud m g θ 0 z)) :=
    ENNReal.measurable_ofReal.comp (cloud_meas _ _ _ _)
  rw [mass,space,lintegral_prod _ hm'.aemeasurable]
  simpa only [cloud,sub_zero,totalMass,density,equilibrium] using equilibrium_mass hg ht hm 0

/-- Total energy, including kinetic energy due to drift. -/
theorem energy_formula (hg : 0 < g) (hm : 0 < m) (ht : 0 < θ) (w : V) :
    amount g (cloud m g θ w) = ENNReal.ofReal (m*(‖w‖^2/2+5/2*θ)) := by
  exact drift_moment hg ht hm (cloud_mass_zero hg hm ht)
    (zero_drift hg ht hm (fun _ => cloud_mass_zero hg hm)) w

/-- Theorem 9.17. The two estimates give uniform control on both
high energies and sets of small phase volume. -/
theorem uniform_energy (hg : 0 < g) (_hm : 0 < m) (_he : 0 ≤ e₀)
    (h : Data f g m e₀) (hp : propagation f g) :
    tight f g ∧ noConcentration f g := by
  have ht := tails_uniform h hg hp
  exact ⟨ht,small_sets h ht⟩

/-- The temperature selected by the initial energy and the weighted
limit at all late times, for the given drift. -/
theorem isolated_limit (hg : 0 < g) (hm : 0 < m) (w : V) (h : Data f g m e₀)
    (hp : propagation f g) (hl : reachesFamily f m g w) :
    ∃ θ : ℝ, 0 < θ ∧ e₀ = m*(‖w‖^2/2+5/2*θ) ∧
      Tendsto (fun t => weighted g (val f t) (cloud m g θ w)) atTop (𝓝 0) := by
  exact full_limit h hg hm (fun _ => cloud_mass_zero hg hm)
    (tails_uniform h hg hp) hl

end
end Column.Isolated
