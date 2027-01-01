-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightPassage

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Rates Versions

variable {f : Gas} {m α p q : ℝ}

/-- Compactness in the open past is used only to select a Cauchy
subsequence. The limit, terminal trace, finite collision integrals,
linearized equation and signed wall condition follow. -/
theorem identify_limit (hf : Global f 1 1 α p) (hm : 0 < m)
    (hu : Pointwise f 1 1 m p q) (h : compactPast f m p q) :
    extraction (errorAt f m 1 1) m α p q := by
  have hq : q < p := by
    rcases le_or_gt 5 q with hq|hq
    · obtain ⟨r,hr,hr',_⟩ := hu.heavy hq
      exact hr.trans hr'
    exact hq.trans (by linarith [hf.power])
  obtain ⟨F,hF,he⟩ := hf.borel
  intro t ht
  obtain ⟨φ,hφ,hc⟩ := h t ht
  have ht' := ht.comp hφ.tendsto_atTop
  obtain ⟨r,C,hb⟩ := rescaled_bounded hf hu hF he ht' hc
  exact ⟨φ,_,hφ,linear_limit hm hF hq ht' hb,hb.cauchy.tracks_original hF he ht'⟩

end
end Column.Ancient
