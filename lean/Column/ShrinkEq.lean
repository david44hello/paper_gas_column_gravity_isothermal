-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Version

@[expose] public section
namespace Column.Versions
open MeasureTheory Filter Set Real Column.Stability
open scoped ENNReal Topology
noncomputable section

theorem shrink_congr {l r u : ℝ} (hlr : l < r) (hu : u ∈ Icc l r)
    {B F : ℝ → ℝ} (h : ∀ᵐ v : ℝ, v ∈ Ioo l r → B v = F v) (n : ℕ) :
    (∫ s in Ioo (0:ℝ) 1, B (shrink l r u n s)) =
      ∫ s in Ioo (0:ℝ) 1, F (shrink l r u n s) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hb : (r - l) / ((n : ℝ) + 1) ≠ 0 :=
    (div_pos (sub_pos.mpr hlr) hn).ne'
  have ha := Column.ae_affine h hb (u + (l - u) / ((n : ℝ) + 1))
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem measurableSet_Ioo]
    with s hs hsI
  have he : (r - l) / ((n : ℝ) + 1) * s +
      (u + (l - u) / ((n : ℝ) + 1)) = shrink l r u n s := by
    unfold shrink
    ring
  rw [he] at hs
  apply hs
  unfold shrink
  constructor
  · have hlow : l - u < (l + (r - l) * s - u) / ((n : ℝ) + 1) := by
      apply (lt_div_iff₀ hn).2
      linarith only [mul_nonneg (sub_nonneg.mpr hu.1) hn0,
        mul_pos (sub_pos.mpr hlr) hsI.1]
    linarith only [hlow]
  · have hhigh : (l + (r - l) * s - u) / ((n : ℝ) + 1) < r - u := by
      apply (div_lt_iff₀ hn).2
      linarith only [mul_nonneg (sub_nonneg.mpr hu.2) hn0,
        mul_pos (sub_pos.mpr hlr) (sub_pos.mpr hsI.2)]
    linarith only [hhigh]

end
end Column.Versions
