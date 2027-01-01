-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Versions
public import Column.WallLimit

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Versions Stability
variable {f : Gas} {m α p : ℝ}

/-- Theorem 5.1 for measurable solutions given the global bound and
both late estimates on every agreeing Borel solution version. -/
theorem measurable_limit (hf : Global f 1 1 α p) (hm : 0 < m)
    (h : ∀ F : Gas, Solution F 1 1 α p → (∀ t : ℝ, 0 ≤ t → val F t =ᵐ[space] val f t) →
      flightGrowth F m ∧ meanFlux F m) :
    (∀ q : ℝ, q < p → Tendsto (fun t => supError f 1 1 m t q) atTop (𝓝 0)) ∧
      (7 < p → Tendsto (entropy f m) atTop (𝓝 0)) := by
  obtain ⟨F,hF,he⟩ := hf.borel
  obtain ⟨hg,ha⟩ := h F hF he
  obtain ⟨hs,hh⟩ := wall_limit hF hm hg ha
  constructor
  · intro q hq
    refine (hs q hq).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    apply essSup_congr_ae
    filter_upwards [he t ht] with z hz
    unfold val at hz
    unfold weightedError
    rw [hz]
  intro hp
  refine (hh hp).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  apply lintegral_congr_ae
  filter_upwards [he t ht] with z hz
  rw [hz]

end
end Column.WallDecay
