-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorDrift

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma wrap_shift_of_bounds {p x d : ℝ} (hp : 0 < p)
    (hlo : 0 < wrap p x + d) (hhi : wrap p x + d < p) :
    wrap p (x + d) = wrap p x + d := by
  unfold wrap at hlo hhi ⊢
  have hf : ⌊(x + d) / p⌋ = ⌊x / p⌋ := by
    apply Int.floor_eq_iff.mpr
    constructor
    · apply (le_div_iff₀ hp).mpr
      linarith only [hlo]
    · apply (div_lt_iff₀ hp).mpr
      linarith only [hhi]
  rw [hf]
  ring

private lemma freeArc_phase_bounds {a b : ℝ} (ha : 0 < a)
    (hb : 0 < height 1 a b) : 0 < b ∧ b < 2*a := by
  unfold height at hb
  rw [mul_one] at hb
  have hpos : 0 < b * (2*a-b) := by
    linarith only [hb]
  rcases mul_pos_iff.mp hpos with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨h₁, sub_pos.mp h₂⟩
  · exfalso
    linarith only [ha, h₁, h₂]

private lemma freeArc_drift_point (q : Ray) (u d : ℝ) :
    drift d (point q u) = point q (u+d) := by
  apply Prod.ext
  · change height 1 q.1 u + d * (q.1-u) - d^2/2 =
      height 1 q.1 (u+d)
    unfold height
    ring
  · ext i
    fin_cases i
    · change q.1-u-d = q.1-(u+d)
      ring
    · rfl
    · rfl

theorem orbit_drift {j : MirrorLabel} (ha : 0 < j.1.1) (s t : ℝ)
    (hx : 0 < (drift (t-s) (orbit s j)).1) :
    orbit t j = drift (t-s) (orbit s j) := by
  unfold orbit at hx ⊢
  rw [freeArc_drift_point] at hx ⊢
  obtain ⟨hlo, hhi⟩ := freeArc_phase_bounds ha hx
  have hp : 0 < duration j.1 := by
    unfold duration
    exact mul_pos (by norm_num) ha
  have hw : wrap (duration j.1) (j.2+s+(t-s)) =
      wrap (duration j.1) (j.2+s) + (t-s) :=
    wrap_shift_of_bounds hp hlo hhi
  rw [show j.2+t = j.2+s+(t-s) by ring, hw]

end
end Column.Isolated
