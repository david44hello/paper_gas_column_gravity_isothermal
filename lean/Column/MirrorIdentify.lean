-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FreeWindow

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Falling
variable {m M H : ℝ} {f G : Gas} {w : V} {T : ℕ → ℝ}

/-- Free motion and conservation of mass for the window limit follow
from the increment, count, entropy and convergence assumptions. -/
theorem identify_window (h : MirrorBounds f m M H w) (hm : 0 < m)
    (hi : increments f) (ht : Tendsto T atTop atTop)
    (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2))
    (hl : ∀ᵐ s ∂clock, ∀ᵐ y ∂inAir s, localLaw (G s y))
    (hc : Tendsto (fun n => ∫⁻ s, discrepancy (val f (T n-1+s)) (original G s) ∂clock)
      atTop (𝓝 0)) :
    ∃ θ : ℝ, ∃ u : V, 0 < θ ∧ u 0 = 0 ∧
      ∀ᵐ t ∂clock, ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
        G t (x+t^2/2) (fallingVelocity t v) =
          barometric m 1 θ (energy 1 x (v-u)) := by
  obtain ⟨⟨j,hj,hs⟩,hM⟩ := window_choice h ht hG hc
  obtain ⟨F,hF,ha⟩ := cell_version (frame_m hG).aemeasurable hl
  have hmass : ∀ᵐ t ∂clock, frameMass t (F t) = ENNReal.ofReal m := by
    filter_upwards [agrees_mass ha,hM] with t h₁ h₂
    exact h₁.trans h₂
  have hf := window_free h hi (ht.comp hj.tendsto_atTop) hG hs hF ha hmass
  obtain ⟨θ,u,hθ,hu,he⟩ := rigidity hm hf hmass
  refine ⟨θ,u,hθ,hu,?_⟩
  filter_upwards [original_values ha,he] with t ht ht'
  filter_upwards [ht,ht'] with x hx hx' hpos
  filter_upwards [hx hpos] with v hv
  exact hv.trans (hx' hpos v)

theorem mirror_subsequence (h : MirrorBounds f m M H w) (hm : 0 < m)
    (hi : increments f) (hc : localWindows f) (ht : Tendsto T atTop atTop) :
    ∃ (j : ℕ → ℕ) (θ : ℝ) (u : V), StrictMono j ∧ 0 < θ ∧ u 0 = 0 ∧
    Tendsto (fun n => discrepancy (val f (T (j n))) (cloud m 1 θ u)) atTop (𝓝 0) := by
  obtain ⟨j,G,hj,hG,hlocal,hwin⟩ := hc T ht
  obtain ⟨θ,u,hθ,hu,he⟩ := identify_window h hm hi (ht.comp hj.tendsto_atTop) hG hlocal hwin
  have hmass := (shift_mass m θ u).trans (cloud_mass_zero one_pos hm hθ)
  refine ⟨j,θ,u,hj,hθ,hu,at_endpoint h hm (mirror_path h.gas hi m hm)
    hθ hu hmass (ht.comp hj.tendsto_atTop) ?_⟩
  exact hwin.congr' (Eventually.of_forall fun _ => window_profile hG he _)

end
end Column.Isolated
