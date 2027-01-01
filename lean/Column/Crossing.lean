-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- A continuous function whose every crossing of level one is locally
from below to above stays strictly above one after it reaches that level. -/
theorem crossing {r : ℝ → ℝ} (hr : ∀ x, 0 < x → ContinuousAt r x)
    (hd : ∀ x, 0 < x → r x = 1 → (∀ᶠ y in 𝓝[<] x, r y < 1) ∧
      (∀ᶠ y in 𝓝[>] x, 1 < r y))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (h : 1 ≤ r a) : 1 < r b := by
  have hf : ContinuousOn r (Icc a b) :=
    fun x hx => (hr x (ha.trans_le hx.1)).continuousWithinAt
  have hcl : IsClosed (r ⁻¹' Ici 1 ∩ Icc a b) := by
    rw [inter_comm]
    exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hge : Icc a b ⊆ r ⁻¹' Ici 1 := by
    refine hcl.Icc_subset_of_forall_mem_nhdsWithin h ?_
    rintro x ⟨h₁,h₂,_⟩
    have hx := ha.trans_le h₂
    rcases (show 1 ≤ r x from h₁).eq_or_lt with he|hl
    · exact (hd x hx he.symm).2.mono fun y hy => hy.le
    · exact mem_nhdsWithin_of_mem_nhds ((hr x hx).preimage_mem_nhds (Ici_mem_nhds hl))
  refine lt_of_le_of_ne (hge (right_mem_Icc.mpr hab.le)) ?_
  intro he
  obtain ⟨y,hs,hy,hya⟩ := (((hd b (ha.trans hab) he.symm).1).and
    (eventually_mem_nhdsWithin.and
      (show ∀ᶠ y in 𝓝[<] b, a < y from mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab)))).exists
  exact hs.not_ge (hge ⟨hya.le,le_of_lt hy⟩)

end
end Column.Slab
