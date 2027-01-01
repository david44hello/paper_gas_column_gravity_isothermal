-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeScaling
public import Column.HeavyDirection

@[expose] public section
namespace Column.ReturnUnits
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Column.Units Versions WallDecay Slab Ancient
variable {G : Grid} {P Z : State} {m α q σ p g b : ℝ} {f : Gas}

/-- In the light and critical cases the normalized error approaches
the same profile on bounded physical regions. The hypotheses include analytic estimates
and compactness on open intervals for the rescaled gas. -/
theorem light_physical (hm : 0 < m) (he : q = qStar (slabRadius α m))
    (hl : m ≤ mCrit slabRadius α) (hb : 0 < b) (h : PhysicalData f g b m α p q)
    (hR : rigid m α q) :
    onCompacts atTop (fun t => normed (errorAt f m g (b^2) t))
      (fun z => -(1/(2*m)) * barometric m g (b^2) (energy g z.1 z.2)) := by
  have hg := h.global_bound.gravity
  have hu := light hm he hl (h.unit hb) hR
  have hh := restore_local hg hb hu
  simpa only [restore_target hg hb,restore_normed hg hb] using hh

/-- The same limit works for every eligible gas at fixed physical
parameters. Its conversion to unit variables is a stationary solution
of the signed Maxwell problem. One qualifying gas supplies the seed.
Assumes the comparison and gas estimates. The threshold is proved for the slab. -/
theorem heavy_physical (hm : 0 < m) (he : q = qStar (slabRadius α m))
    (hl : mCrit slabRadius α < m) (hg : 0 < g) (hb : 0 < b)
    (seed : ∃ F r, GasData F m α r q)
    (h : Comparison G P Z m α q σ) :
    ∃ D : State, size D = 1 ∧ (∫ z, D z ∂space) = 0 ∧
      Ancient.stationary m α q (expand g b D) ∧
      ∀ f p, PhysicalData f g b m α p q →
        Tendsto (fun t => size (normed (errorAt f m g (b^2) t) - D)) atTop (𝓝 0) := by
  obtain ⟨U,hn,hz',hs,hall⟩ := heavy_direction hm he hl seed h
  refine ⟨restore g b U,?_,?_,?_,fun f p hx => ?_⟩
  · rwa [restore_size hg hb]
  · rw [← expand_integral hg hb (restore g b U),expand_restore hg hb]
    exact hz'
  · rwa [expand_restore hg hb]
  exact restore_heavy hg hb (hall _ _ (hx.unit hb))

end
end Column.ReturnUnits
