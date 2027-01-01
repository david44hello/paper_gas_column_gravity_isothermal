-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Temperature

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Characteristic form of Lemma 7.1. The local Maxwellian parameters may
vary with time and height, and cells of vacuum are allowed. In the original
coordinates there is just one barometric state, with horizontal drift. -/
theorem rigidity {F : ℝ → ℝ → Cell} {m : ℝ} (hm : 0 < m)
    (hf : freeFlow F)
    (hM : ∀ᵐ t ∂clock, frameMass t (F t) = ENNReal.ofReal m) :
    ∃ (θ : ℝ) (w : V), 0 < θ ∧ w 0 = 0 ∧
      ∀ᵐ t ∂clock, ∀ᵐ x : ℝ, 0 < x → ∀ v : V,
        value (F t (x+t^2/2)) (fallingVelocity t v) =
        barometric m 1 θ (energy 1 x (v-w)) := by
  obtain ⟨κ,M,hc,hform⟩ := global_form hf hm hM
  obtain ⟨ha,hb,hconst⟩ := mass_rigidity hc hform hM hm
  refine ⟨temperature M,center M,temperature_pos hc,?_,?_⟩
  · change M.b/(2*M.c) = 0
    rw [hb, zero_div]
  filter_upwards [hform] with t ht
  unfold baseForm inAir domain at ht
  have hh := (ae_restrict_iff' measurableSet_Ioi).mp ht
  filter_upwards [(measurePreserving_add_right volume (t^2/2)).quasiMeasurePreserving.ae hh]
    with x hx hxp v
  rw [hx (show t^2/2 < x+t^2/2 by linarith)]
  exact normalize hc ha hb hconst t x v

end
end Column.Falling
