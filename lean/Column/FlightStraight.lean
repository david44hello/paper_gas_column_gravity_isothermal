-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabFlight

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem vertical_le (w : Direction) : |w.val 0| ≤ 1 := by
  have hw : ‖w.val‖ = 1 := by simp
  have h := Falling.realV_sq w.val
  rw [hw] at h
  nlinarith only [h, sq_abs (w.val 0), sq_nonneg (|w.val 0| - 1),
    sq_nonneg (w.val 1), sq_nonneg (w.val 2)]

private theorem fold_bounds {p : ℝ} (hp : p < 2) :
    p + 2 * (⌈-p/2⌉₊ : ℝ) ∈ Ico (0:ℝ) 2 := by
  constructor
  · linarith only [Nat.le_ceil (-p/2)]
  · cases hc : ⌈-p/2⌉₊ with
    | zero => simpa using hp
    | succ n =>
      have hn : (n : ℝ) < -p/2 := by
        apply lt_of_not_ge
        intro h
        have hle : ⌈-p/2⌉₊ ≤ n := Nat.ceil_le.mpr h
        rw [hc] at hle
        exact Nat.not_succ_le_self n hle
      rw [Nat.cast_succ]
      linarith only [hn]

theorem folded_range (x : Site) (w : Direction) {s : ℝ} (hs : 0 < s)
    (hw : w.val 0 ≠ 0) : folded x (w,s) ∈ Ico (0:ℝ) 2 := by
  have hp : phase x (w,s) < 2 := by
    have hd := mul_pos (abs_pos.mpr hw) hs
    change (if 0 < w.val 0 then x.1.val else 2-x.1.val) - |w.val 0| * s < 2
    split <;> linarith [x.1.property.1, x.1.property.2]
  unfold folded contacts
  exact fold_bounds hp

theorem previous_straight (x : Site) (w : Direction) {s : ℝ} (_hs : 0 < s)
    (h : x.1.val - s*w.val 0 ∈ Ioo (0:ℝ) 1) :
    contacts x (w,s) = 0 ∧ (previous x (w,s)).1.val = x.1.val - s*w.val 0 ∧
    (previous x (w,s)).2 = w := by
  let t := x.1.val - s*w.val 0
  have ht₀ : 0 < t := h.1
  have ht₁ : t < 1 := h.2
  have hphase : 0 ≤ phase x (w,s) ∧
      1 - |1 - phase x (w,s)| = t ∧ (phase x (w,s) ≤ 1 ↔ 0 < w.val 0) := by
    by_cases hw : 0 < w.val 0
    · have hp : phase x (w,s) = t := by
        simp only [phase, ite_eq_left hw, abs_of_pos hw, t]
        ring
      rw [hp, abs_of_nonneg (sub_nonneg.mpr ht₁.le)]
      exact ⟨ht₀.le, by ring, iff_of_true ht₁.le hw⟩
    · have hp : phase x (w,s) = 2 - t := by
        simp only [phase, ite_eq_right hw, abs_of_nonpos (le_of_not_gt hw), t]
        ring
      have hgt : 1 < 2 - t := by linarith only [ht₁]
      rw [hp, abs_of_nonpos (sub_nonpos.mpr hgt.le)]
      exact ⟨by linarith only [hgt], by ring, iff_of_false (not_le.mpr hgt) hw⟩
  have hc : contacts x (w,s) = 0 := by
    refine le_antisymm ?_ (Nat.zero_le _)
    unfold contacts
    rw [Nat.ceil_le, Nat.cast_zero]
    linarith only [hphase.1]
  refine ⟨hc, ?_⟩
  by_cases hz : w.val 0 = 0
  · simp [previous, hz]
  · have hf : folded x (w,s) = phase x (w,s) := by
      simp [folded, hc]
    simp only [previous, ite_eq_right hz]
    constructor
    · change (clipped (1 - |1 - folded x (w,s)|)).val = t
      rw [hf, hphase.2.1]
      change max 0 (min t 1) = t
      rw [min_eq_left ht₁.le, max_eq_right ht₀.le]
    · change (if (folded x (w,s) ≤ 1 ↔ 0 < w.val 0) then w else reflected w) = w
      rw [hf, ite_eq_left hphase.2.2]

end
end Column.Slab
