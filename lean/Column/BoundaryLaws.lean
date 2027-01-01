-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TransportData

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma boundary_ceil_step {x : ℝ} (hx : 0 < x) :
    ⌈x⌉₊ = ⌈x-1⌉₊ + 1 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [Nat.cast_add, Nat.cast_one]
    exact sub_le_iff_le_add.mp (Nat.le_ceil (x-1))
  · suffices h : ∀ n : ℕ, x ≤ (n : ℝ) → ⌈x-1⌉₊ + 1 ≤ n by
      exact h _ (Nat.le_ceil x)
    intro n hn
    cases n with
    | zero =>
      rw [Nat.cast_zero] at hn
      exact (hx.not_ge hn).elim
    | succ n =>
      rw [Nat.cast_succ] at hn
      exact Nat.succ_le_succ (Nat.ceil_le.mpr (sub_le_iff_le_add.mpr hn))

private lemma boundary_phases {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    {w : Direction} (hw : 0 < w.val 0) (s : ℝ) :
    phase (clipped x,w) (w,s) = x - s*w.val 0 ∧
    phase (clipped x,reflected w) (reflected w,s) = 2-x-s*w.val 0 := by
  constructor <;>
    simp [phase, clip_eq hx, hw, not_lt.mpr hw.le, abs_of_pos hw] <;> ring

private lemma boundary_previous {x s : ℝ} {w : Direction}
    (hw : 0 < w.val 0)
    (hf : folded (clipped x,w) (w,s) =
      folded (clipped x,reflected w) (reflected w,s)) :
    previous (clipped x,w) (w,s) =
      previous (clipped x,reflected w) (reflected w,s) := by
  have hn : -w.val 0 < 0 := neg_neg_of_pos hw
  simp only [previous, hf, reflected_vertical, reflected_twice,
    ite_eq_right hw.ne', ite_eq_right hn.ne,
    hw, not_lt.mpr hn.le, iff_true, iff_false]
  split_ifs <;> rfl

private lemma boundary_wall_contacts {w : Direction} (hw : 0 < w.val 0)
    {s : ℝ} (hs : 0 < s) :
    contacts (clipped 0,w) (w,s) =
      contacts (clipped 0,reflected w) (reflected w,s) + 1 := by
  have hz : (clipped 0).val = 0 := clip_eq ⟨le_rfl, zero_le_one⟩
  have hr : (reflected w).val 0 ≠ 0 := by
    rw [reflected_vertical]
    exact neg_ne_zero.mpr hw.ne'
  have hd : 0 < hitPeriod w :=
    div_pos zero_lt_two (abs_pos.mpr hw.ne')
  have hperiod : hitPeriod (reflected w) = hitPeriod w := by
    simp [hitPeriod]
  have hfirst : firstHit (clipped 0,w) w = 0 := by
    simp [firstHit, hw, hz]
  have href : firstHit (clipped 0,reflected w) (reflected w) =
      hitPeriod w := by
    simp [firstHit, hitPeriod, hz, not_lt.mpr hw.le]
  rw [contacts_eq _ hw.ne', contacts_eq _ hr, hperiod, hfirst, href,
    sub_zero, sub_div, div_self hd.ne']
  exact boundary_ceil_step (div_pos hs hd)

private lemma boundary_wall_previous {w : Direction} (hw : 0 < w.val 0)
    {s : ℝ} (hs : 0 < s) :
    previous (clipped 0,w) (w,s) =
      previous (clipped 0,reflected w) (reflected w,s) := by
  obtain ⟨hp, hq⟩ := boundary_phases
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) hw s
  have hc := boundary_wall_contacts hw hs
  apply boundary_previous hw
  simp only [folded, hp, hq, hc, Nat.cast_add, Nat.cast_one]
  ring

theorem transport_wall {a m : ℝ} (F : C(Site,ℝ)) {w : Direction} (hw : 0 < w.val 0) :
    transport a m F 0 w = (1-a)*transport a m F 0 (reflected w) := by
  unfold transport
  rw [mul_left_comm (1-a) m]
  apply congrArg (fun z : ℝ => m*z)
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs' : 0 < s := hs
  have hc := boundary_wall_contacts hw hs'
  have hp := boundary_wall_previous hw hs'
  simp only [flightWeight, hc, hp, pow_succ]
  ring

private lemma boundary_top_pos {a m : ℝ} (F : C(Site,ℝ))
    {w : Direction} (hw : 0 < w.val 0) :
    transport a m F 1 w = transport a m F 1 (reflected w) := by
  unfold transport
  apply congrArg (fun z : ℝ => m*z)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  obtain ⟨hp, hq⟩ := boundary_phases
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) hw s
  have he : phase (clipped 1,w) (w,s) =
      phase (clipped 1,reflected w) (reflected w,s) := by
    rw [hp, hq]
    ring
  have hc : contacts (clipped 1,w) (w,s) =
      contacts (clipped 1,reflected w) (reflected w,s) := by
    simp only [contacts, he]
  have hf : folded (clipped 1,w) (w,s) =
      folded (clipped 1,reflected w) (reflected w,s) := by
    simp only [folded, he, hc]
  have hprev := boundary_previous hw hf
  simp only [flightWeight, hc, hprev]

private lemma boundary_grazing {w : Direction} (hw : w.val 0 = 0) :
    reflected w = w := by
  rw [← flip_spin]
  apply Subtype.ext
  change flipVertical w.val = w.val
  simp [flip_form, hw]

theorem transport_top {a m : ℝ} (F : C(Site,ℝ)) (w : Direction) :
    transport a m F 1 w = transport a m F 1 (reflected w) := by
  rcases lt_trichotomy (w.val 0) 0 with hw | hw | hw
  · have hr : 0 < (reflected w).val 0 := by
      rw [reflected_vertical]
      exact neg_pos.mpr hw
    simpa only [reflected_twice] using
      (boundary_top_pos (a := a) (m := m) F hr).symm
  · rw [boundary_grazing hw]
  · exact boundary_top_pos F hw

end
end Column.Slab
