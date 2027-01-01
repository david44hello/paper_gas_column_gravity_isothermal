-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeLight
public import Column.ShapeHeavy
public import Column.SlabBounds
public import Column.IsolatedLimit

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

open Slab
variable {R : ℝ → ℝ → ℝ → ℝ} {f : Gas} {m g θ a : ℝ}

theorem equilibrium_size (hg : 0 < g) (ht : 0 < θ) (hm : 0 < m) :
    Integrable (cloud m g θ 0) space ∧ size (cloud m g θ 0) = m := by
  have hn := cloud_nonneg hg ht hm 0
  have hmeas := cloud_meas m g θ 0
  have he := cloud_mass_zero hg hm ht
  have hmass : ∫⁻ z, ENNReal.ofReal |cloud m g θ 0 z| ∂space = ENNReal.ofReal m := by
    simpa only [abs_of_nonneg (hn _)] using! (show mass (cloud m g θ 0) = ENNReal.ofReal m from he)
  constructor
  · refine ⟨hmeas.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs,hmass]
    exact ENNReal.ofReal_lt_top
  · rw [size,integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun _ => abs_nonneg _)) hmeas.aestronglyMeasurable.norm,
      hmass,ENNReal.toReal_ofReal hm.le]

/-- Theorem 1.8(i) given late balance, local compactness and rigidity
up to a multiple, and tightness only of the normalized deficit. -/
theorem column_light (hg : 0 < g) (ht : 0 < θ) (hm : 0 < initialMass f)
    (hb : Balanced (errorAt f (initialMass f) g θ))
    (htail : localized atTop (fun t => deficit (normed (errorAt f (initialMass f) g θ t))))
    (hc : lightClusters (errorAt f (initialMass f) g θ) (cloud (initialMass f) g θ 0)) :
    onCompacts atTop (fun t => normed (errorAt f (initialMass f) g θ t))
      (fun z => -(1/(2*initialMass f)) * barometric (initialMass f) g θ (energy g z.1 z.2)) := by
  obtain ⟨hi,hs⟩ := equilibrium_size hg ht hm
  simpa only [cloud,sub_zero] using light_limit hb hi (cloud_nonneg hg ht hm 0) hs hm htail hc

/-- Normalization of the heavy limit for the given cascade. Construction
and the equation for the cascade remain separate. -/
theorem column_heavy {D : State} (hD : Integrable D space)
    (hb : Balanced (errorAt f (initialMass f) g θ))
    (htail : localized atTop (fun t => normed (errorAt f (initialMass f) g θ t)))
    (hc : heavyClusters (errorAt f (initialMass f) g θ) D) :
    Tendsto (fun t => size (normed (errorAt f (initialMass f) g θ t) - normed D)) atTop (𝓝 0) := by
  exact heavy_limit hb hD htail hc

end
end Column.Shape
