-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RowExtrema

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {B : Operators} {α m q : ℝ}

/-- Interpolation with a single bounded angular kernel suffices even
when the angular weight diverges at the equator. -/
theorem realizes.thin_limit (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1)
    (hq : 2 < q)
    (hupper : ∀ u : ℝ, 2 < u → ∀ t : ℝ, 0 < t → physicalRadius B α t u ≤ 4/(u-2))
    (h₃ : Tendsto (fun t => physicalRadius B α t 3) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => physicalRadius B α t q) (𝓝[>] 0) (𝓝 0) := by
  have hn : ∀ᶠ t in 𝓝[>] 0, (0:ℝ) ≤ physicalRadius B α t q := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (h.pos ha ht hq).le
  rcases le_or_gt 3 q with hg|hg
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃ hn ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact h.decreasing ha ht (by norm_num : (3:ℝ) ∈ Ioi 2) hq hg
  obtain ⟨u,hu,hqu⟩ := exists_between hq
  let a := (3-q)/(3-u)
  let b := (q-u)/(3-u)
  have hd := sub_pos.mpr (hqu.trans hg)
  have ha' : 0 < a := div_pos (sub_pos.mpr hg) hd
  have hb' : 0 < b := div_pos (sub_pos.mpr hqu) hd
  have hab : a+b = 1 := by unfold a b; field_simp; ring
  have eq : a*u+b*3 = q := by unfold a b; field_simp; ring
  have ht : Tendsto (fun t => (4/(u-2))^a * (physicalRadius B α t 3)^b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hb'.ne',mul_zero] using
      (h₃.rpow_const (Or.inr hb'.le)).const_mul ((4/(u-2))^a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht hn ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht'
  have hp := h.pos ha ht' hu
  have hp' := h.pos ha ht' (by norm_num : (2:ℝ)<3)
  have hc := (h.convex ha ht').2 hu (show (3:ℝ) ∈ Ioi 2 by norm_num) ha'.le hb'.le hab
  simp only [smul_eq_mul,eq] at hc
  have he := Real.exp_le_exp.mpr hc
  rw [Real.exp_log (h.pos ha ht' hq),Real.exp_add,mul_comm a,mul_comm b,
    ← Real.rpow_def_of_pos hp,← Real.rpow_def_of_pos hp'] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hp.le (hupper _ hu t ht') ha'.le) (by positivity))

theorem scattering_three (v w : Direction) : scattering 3 v w ≤ 8 := by
  simp only [scattering]
  split <;> norm_num

end
end Column.Slab
