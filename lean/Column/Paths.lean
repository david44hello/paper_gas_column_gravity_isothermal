-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Attenuation

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p S a y z : ℝ}

def survival (g p S : ℝ) := exp (-charge p S / g)

def bounce (g α p S : ℝ) := survival g p S * (1-α)

theorem bounce_range (hf : BoundedSolution f g θ α p S) :
    bounce g α p S ∈ Icc (0 : ℝ) 1 := by
  have h₁ := hf.accommodation.1
  have h₂ := hf.accommodation.2
  have he : survival g p S ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (charge_nonneg hf.size.le)) hf.gravity.le)
  exact ⟨mul_nonneg (exp_pos _).le (sub_nonneg.mpr h₂),
    (mul_le_of_le_one_right (show 0 ≤ survival g p S from (exp_pos _).le) (show 1-α ≤ 1 by linarith)).trans he⟩

/-- The floor required on a single family of flights. -/
def FloorAt (f : Gas) (g a y z b : ℝ) : Prop :=
  ∀ᵐ u : ℝ, u ∈ Ioo 0 (2*a) → b ≤ onShell f g 0 a y z u

def Regular (f : Gas) (g θ α p S a y z : ℝ) : Prop :=
  ∀ᵐ d : ℝ, SliceOK f g p S a d ∧ Flight f g a y z d ∧ Wall f g θ α a y z d

theorem regular (hf : BoundedSolution f g θ α p S) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, Regular f g θ α p S a y z := by
  filter_upwards [regular_slices hf, hf.mild] with a hs hm ha
  filter_upwards [hm ha] with y hy
  filter_upwards [hy] with z hz
  exact hs.and hz

/-- An upper bound n on the number of wall contacts suffices. At each
step the exceptional departure times only undergo a translation. -/
theorem along_flights (hf : BoundedSolution f g θ α p S)
    (ha : 1 ≤ a) (hh : y^2+z^2 ≤ a^2) (hr : Regular f g θ α p S a y z)
    {b : ℝ} (hb : 0 ≤ b) (hi : FloorAt f g a y z b) (n : ℕ) :
    ∀ᵐ d : ℝ, d ≤ n*(2*a) → ∀ u ∈ Icc (0:ℝ) (2*a), 0 ≤ d+u →
      survival g p S * bounce g α p S ^ n * b ≤ traceVal f g a y z d u := by
  have ha' : 0 < a := by linarith
  induction n with
  | zero =>
    filter_upwards [hr, ae_reflect hi 0, show ∀ᵐ d : ℝ, d ≠ 0 by simp [ae_iff],
      show ∀ᵐ d : ℝ, d ≠ -(2*a) by simp [ae_iff]] with d hd h₀ h₁ h₂ hd₀ u hu hdu
    simp only [Nat.cast_zero, zero_mul] at hd₀
    have hu₀ : 0-d ∈ Ioo 0 (2*a) := ⟨by linarith [lt_of_le_of_ne hd₀ h₁],
      by linarith [lt_of_le_of_ne (show -(2*a) ≤ d by linarith [hu.2]) h₂.symm]⟩
    have ht : b ≤ traceVal f g a y z d (0-d) := by
      simpa [traceVal, slice, onShell] using h₀ hu₀
    rw [pow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans
      (survive_segment hf ha hh hd.1 hd.2.1 hu₀.1.le (by linarith) hu.2 (by linarith))
  | succ n ih =>
    filter_upwards [hr, ih, (measurePreserving_add_right volume (-(2*a))).quasiMeasurePreserving.ae ih]
      with d hd self prev hd₀ u hu hdu
    by_cases h : d ≤ 0
    · refine le_trans ?_ (self (h.trans (by positivity)) u hu hdu)
      apply mul_le_mul_of_nonneg_right _ hb
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (bounce_range hf).1 _) (bounce_range hf).2
    · have hd' : 0 < d := lt_of_not_ge h
      rw [Nat.cast_succ] at hd₀
      have pre := prev (by linarith) (2*a) ⟨by linarith, le_rfl⟩ (by linarith)
      rw [← sub_eq_add_neg] at pre
      have hw := survive_wall hf hd.2.2 hd'
      have hL := survive_segment hf ha hh hd.1 hd.2.1 le_rfl hu.1 hu.2 (by linarith)
      have temp := (mul_le_mul_of_nonneg_left pre
        (sub_nonneg.mpr hf.accommodation.2)).trans hw
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left temp (exp_pos _).le).trans hL)
      rw [pow_succ]
      unfold bounce survival
      exact le_of_eq (by ring)

theorem at_time (hf : BoundedSolution f g θ α p S)
    (ha : 1 ≤ a) (hh : y^2+z^2 ≤ a^2) (hr : Regular f g θ α p S a y z)
    {b : ℝ} (hb : 0 ≤ b) (hi : FloorAt f g a y z b) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ u : ℝ, u ∈ Ioo 0 (2*a) → g*t-u ≤ n*(2*a) →
      survival g p S * bounce g α p S ^ n * b ≤ onShell f g t a y z u := by
  filter_upwards [ae_reflect (along_flights hf ha hh hr hb hi n) (g*t)] with u hu h hd
  have hg := hf.gravity
  have hx := hu hd u ⟨h.1.le, h.2.le⟩ (by rw [sub_add_cancel]; positivity)
  simpa only [traceVal, slice, sub_add_cancel, mul_div_cancel_left₀ _ hg.ne', onShell] using hx

end
end Column
