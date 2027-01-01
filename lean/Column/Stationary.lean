-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Classification
public import Column.PhysicalExample
public import Column.AlongLines

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section

/-- Every positive temperature and every horizontal drift give a member
of the family classified by Lemma 7.1. -/
theorem stationary {m θ : ℝ} (hm : 0 < m) (hθ : 0 < θ) (w : V) (hw : w 0 = 0) :
    ∃ f : Gas, AEMeasurable (sample f) volume ∧ distributional f ∧
      (∀ t z : ℝ, localLaw (f t z)) ∧
      (∀ t : ℝ, massAt f t = ENNReal.ofReal m) ∧
      ∀ t x : ℝ, ∀ v : V, f t (x+t^2/2) (fallingVelocity t v) =
        barometric m 1 θ (energy 1 x (v-w)) := by
  obtain ⟨f,hi,hc,hl,hM,hform⟩ := example_frame hm hθ w hw
  exact ⟨f,hi.aemeasurable,
    zero_distribution_of_constant hi shear_preserving shear_embedding hc,
    hl,hM,hform⟩

end
end Column.Falling
