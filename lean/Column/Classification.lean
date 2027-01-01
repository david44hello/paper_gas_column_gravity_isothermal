-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TestIntegral
public import Column.CellVersion
public import Column.PathTest
public import Column.ShearVolume

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section

theorem original_values {f : Gas} {F : ℝ → ℝ → Cell} (h : agrees f F) :
    ∀ᵐ t ∂clock, ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      f t (x+t^2/2) (fallingVelocity t v) =
        value (F t (x+t^2/2)) (fallingVelocity t v) := by
  unfold agrees at h
  filter_upwards [h] with t ht
  rw [inAir,domain,ae_restrict_iff' measurableSet_Ioi] at ht
  filter_upwards [(measurePreserving_add_right volume (t^2/2)).quasiMeasurePreserving.ae ht]
    with x hx hpos
  have he : fallingVelocity t = (fun v : V => v + !₂[t,0,0]) := by
    funext v
    ext i
    fin_cases i
    · rfl
    · exact (add_zero (v 1)).symm
    · exact (add_zero (v 2)).symm
  rw [he]
  exact (measurePreserving_add_right volume (!₂[t,0,0] : V)).quasiMeasurePreserving.ae
    (hx (show t^2/2 < x+t^2/2 by linarith))

/-- Lemma 7.1. Free transport, local Maxwellians or vacuum, and positive
constant mass determine a single equilibrium in the original frame. -/
theorem classification {f : Gas} {m : ℝ} (hm : 0 < m)
    (hmeas : AEMeasurable (sample f) volume) (hd : distributional f)
    (hl : ∀ᵐ t ∂clock, ∀ᵐ z ∂inAir t, localLaw (f t z))
    (hM : ∀ᵐ t ∂clock, massAt f t = ENNReal.ofReal m) :
    ∃ (θ : ℝ) (w : V), 0 < θ ∧ w 0 = 0 ∧
      ∀ᵐ t ∂clock, ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
        f t (x+t^2/2) (fallingVelocity t v) =
        barometric m 1 θ (energy 1 x (v-w)) := by
  obtain ⟨F,hF,h⟩ := cell_version hmeas hl
  have hmass : ∀ᵐ t ∂clock, frameMass t (F t) = ENNReal.ofReal m := by
    filter_upwards [agrees_mass h,hM] with t ht ht'
    exact ht.trans ht'
  have hi := ray_integrable hF hmass
  have hw : weak (raysValue F) := by
    intro a b ha hab hb φ hφ ht ψ hψ hk hs
    exact weak_test hmeas hF h hd hi shear_preserving shear_embedding
      hφ ht hψ hk (path_test ha hab hb hφ ht hψ hk hs)
  obtain ⟨θ,w,hθ,hw₀,hform⟩ := weak_rigidity hm hF hw hmass
  refine ⟨θ,w,hθ,hw₀,?_⟩
  filter_upwards [original_values h,hform] with t ht ht'
  filter_upwards [ht,ht'] with x hx hx' hpos
  filter_upwards [hx hpos] with v hv
  exact hv.trans (hx' hpos v)

end
end Column.Falling
