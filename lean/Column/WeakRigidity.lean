-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FrameL1
public import Column.Separate
public import Column.Simultaneous
public import Column.Glue
public import Column.Average
public import Column.Unshear

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- For almost every path label the tests imply constancy on its entire
time interval inside the gas. The countable family of rational intervals
allows us to choose the same exceptional set for all the restrictions. -/
theorem ray_constancy {B : ℝ × Label → ℝ} (hi : Integrable B) (hw : weak B) :
    ∀ᵐ q : Label, ∃ C : ℝ, ∀ᵐ t : ℝ, active t q → B (t,q) = C := by
  have hp : Integrable B ((volume : Measure ℝ).prod (volume : Measure Label)) := hi
  apply glue_sections
  intro a b ha hab hb
  have hs := simultaneous hi (separate_tests hi hw ha hab hb)
  filter_upwards [hp.prod_left_ae, hs] with q hq htests hcorr
  exact constant_on hq hab (htests hcorr)

theorem free_of_weak {F : ℝ → ℝ → Cell} {m : ℝ} (hmeas : frameMeas F)
    (hw : weak (raysValue F))
    (hM : ∀ᵐ t ∂clock, frameMass t (F t) = ENNReal.ofReal m) :
    freeFlow F := by
  have hi := ray_integrable hmeas hM
  obtain ⟨G,hG,h⟩ := ray_average hi (ray_constancy hi hw)
  exact unshear hmeas hG h

/-- Lemma 7.1 in the falling frame, from the weak transport equation on
product tests and constant positive mass. No boundary law is used. -/
theorem weak_rigidity {F : ℝ → ℝ → Cell} {m : ℝ} (hm : 0 < m)
    (hmeas : frameMeas F) (hw : weak (raysValue F))
    (hM : ∀ᵐ t ∂clock, frameMass t (F t) = ENNReal.ofReal m) :
    ∃ (θ : ℝ) (w : V), 0 < θ ∧ w 0 = 0 ∧
      ∀ᵐ t ∂clock, ∀ᵐ x : ℝ, 0 < x → ∀ v : V,
        value (F t (x+t^2/2)) (fallingVelocity t v) =
        barometric m 1 θ (energy 1 x (v-w)) :=
  rigidity hm (free_of_weak hmeas hw hM) hM

end
end Column.Falling
