-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MassThreshold

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {R : ℝ → ℝ → ℝ → ℝ} {a b m n q : ℝ}

/-- Bracket the root on each side by powers at which the radius is
strictly above and strictly below one. -/
theorem continuous_power (h : RadiusLaws R) (ha : a ∈ Ioc (0 : ℝ) 1) (hm : 0 < m) :
    ContinuousAt (fun x => qStar (R a x)) m := by
  obtain ⟨⟨hl,_⟩,_⟩ := (h.curve a ha m hm).root
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨q,hq,hq'⟩ := exists_between (max_lt hl hz)
    obtain ⟨h₂,hzq⟩ := max_lt_iff.mp hq
    have hr := ((h.curve a ha m hm).compare h₂).1.mp hq'
    filter_upwards [Ioi_mem_nhds hm,(h.mass_cont a ha q h₂ m hm).eventually (lt_mem_nhds hr)]
      with x hx hrx
    exact hzq.trans (((h.curve a ha x hx).compare h₂).1.mpr hrx)
  · intro z hz
    have h₂ := hl.trans hz
    have hr := ((h.curve a ha m hm).compare h₂).2.1.mp hz
    filter_upwards [Ioi_mem_nhds hm,(h.mass_cont a ha z h₂ m hm).eventually (gt_mem_nhds hr)]
      with x hx hrx
    exact ((h.curve a ha x hx).compare h₂).2.1.mpr hrx

theorem small_limit (h : RadiusLaws R) (ha : a ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun x => qStar (R a x)) (𝓝[>] 0) (𝓝 2) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact hz.trans (h.curve a ha x hx).root.1.1
  · intro z hz
    filter_upwards [eventually_mem_nhdsWithin,
      (h.small a ha z hz).eventually (gt_mem_nhds zero_lt_one)] with x hx hr
    exact ((h.curve a ha x hx).compare hz).2.1.mpr hr

theorem large_limit (h : RadiusLaws R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, ∀ u ∈ Ioc (0 : ℝ) 1, |qStar (R u x) - 6| < ε := by
  intro ε hε
  obtain ⟨q,hq,hq'⟩ := exists_between
    (show max (2:ℝ) (6-ε) < 6 from max_lt (by norm_num) (by linarith))
  obtain ⟨h₂,hlo⟩ := max_lt_iff.mp hq
  filter_upwards [eventually_gt_atTop (0:ℝ),h.thick q ⟨h₂,hq'⟩] with x hx hr
  intro u hu
  have hs := h.curve u hu x hx
  have hh := (hs.compare h₂).1.mpr
    (hr.trans_le (h.order x hx q h₂ hu (by norm_num) hu.2))
  rw [abs_lt]
  constructor <;> linarith [hs.root.1.2]

end
end Column.Slab
