-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {r : ℝ → ℝ} {x y : ℝ}

theorem Curve.continuous (h : Curve r) : ContinuousOn r (Ioi 2) := by
  refine (Real.continuous_exp.comp_continuousOn (h.convex.continuousOn isOpen_Ioi)).congr ?_
  intro q hq
  exact (Real.exp_log (h.pos q hq)).symm

theorem Curve.left (h : Curve r) : ∃ q ∈ Ioo (2 : ℝ) 6, 1 < r q := by
  obtain ⟨c,hc,hb⟩ := h.left_bound
  obtain ⟨q,hq,hq'⟩ := exists_between
    (show (2:ℝ) < min 3 (2+c) from lt_min (by norm_num) (by linarith))
  obtain ⟨h₃,hc'⟩ := lt_min_iff.mp hq'
  exact ⟨q,⟨hq,by linarith⟩,lt_of_lt_of_le
    ((lt_div_iff₀ (sub_pos.mpr hq)).mpr (by linarith)) (hb q ⟨hq,h₃.le⟩)⟩

theorem Curve.root (h : Curve r) : qStar r ∈ Ioo (2 : ℝ) 6 ∧ r (qStar r) = 1 := by
  apply Classical.epsilon_spec (p := fun q => q ∈ Ioo (2 : ℝ) 6 ∧ r q = 1)
  obtain ⟨q,hq,hv⟩ := h.left
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hq.2.le
    (h.continuous.mono (show Icc q 6 ⊆ Ioi (2:ℝ) from fun _ hz => hq.1.trans_le hz.1))
    (show (1:ℝ) ∈ Icc (r 6) (r q) from ⟨h.right.le,hv.le⟩)
  refine ⟨x,⟨hq.1.trans_le hx.1,hx.2.lt_of_ne ?_⟩,he⟩
  rintro rfl
  exact h.right.ne he

theorem Curve.below (h : Curve r) (hx : 2 < x) (hxy : x < y) (he : r x ≤ 1) :
    r y < 1 := by
  rcases lt_or_ge y 6 with hy|hy
  · by_contra! hne
    have hs := h.convex.slope_mono_adjacent hx (show (6:ℝ) ∈ Ioi 2 by norm_num) hxy hy
    have hl := (Real.log_nonneg_iff (h.pos y (hx.trans hxy))).mpr hne
    have hu := (Real.log_nonpos_iff (h.pos x hx).le).mpr he
    have hn := Real.log_neg (h.pos 6 (by norm_num)) h.right
    exact (not_lt_of_ge ((div_nonneg (sub_nonneg.mpr (hu.trans hl))
      (sub_nonneg.mpr hxy.le)).trans hs)) (div_neg_of_neg_of_pos (by linarith) (by linarith))
  exact (h.decreasing (by norm_num : (6:ℝ) ∈ Ioi 2) (hx.trans hxy) hy).trans_lt h.right

theorem Curve.compare (h : Curve r) (hx : 2 < x) :
    (x < qStar r ↔ 1 < r x) ∧ (qStar r < x ↔ r x < 1) ∧ (x = qStar r ↔ r x = 1) := by
  obtain ⟨⟨hl,_⟩,he⟩ := h.root
  have h₁ : x < qStar r ↔ 1 < r x := by
    constructor
    · exact fun ht => lt_of_not_ge fun hn => (h.below hx ht hn).ne he
    · exact fun hv => lt_of_not_ge fun hn => (hv.trans_le (h.decreasing hl hx hn)).ne he.symm
  have h₂ : qStar r < x ↔ r x < 1 := by
    refine ⟨fun ht => h.below hl ht he.le, fun hv => lt_of_not_ge fun hn => ?_⟩
    exact (h.decreasing hx hl hn).trans_lt hv |>.ne <| he
  exact ⟨h₁,h₂,by rw [le_antisymm_iff, le_antisymm_iff (a := r x), ← not_lt, ← not_lt,
    ← not_lt, ← not_lt, h₁,h₂,and_comm]⟩

/-- The unique root and both strict comparisons, also beyond six. -/
theorem exponent (h : Curve r) :
    qStar r ∈ Ioo (2 : ℝ) 6 ∧ r (qStar r) = 1 ∧
    ∀ q, 2 < q → (q < qStar r ↔ 1 < r q) ∧ (qStar r < q ↔ r q < 1) ∧
      (q = qStar r ↔ r q = 1) := by
  exact ⟨h.root.1,h.root.2,fun _ hq => h.compare hq⟩

end
end Column.Slab
