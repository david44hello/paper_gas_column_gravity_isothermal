-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Exchange

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

private lemma speed_nonneg (p : Pair) : 0 ≤ speed p := by
  exact norm_nonneg _

private lemma after_sub (p : Pair) (σ : Direction) :
    (after p σ).1 - (after p σ).2 = speed p • σ.val := by
  dsimp only [after]
  calc
    _ = (speed p / 2) • σ.val + (speed p / 2) • σ.val := by
      abel
    _ = speed p • σ.val := by
      rw [← add_smul, show speed p / 2 + speed p / 2 = speed p by ring]

theorem after_speed (p : Pair) (σ : Direction) :
    speed (after p σ) = speed p := by
  have hu : ‖σ.val‖ = 1 := by
    have h : dist σ.val (0 : V) = 1 := σ.property
    simpa only [dist_zero_right] using h
  change ‖(after p σ).1 - (after p σ).2‖ = speed p
  rw [after_sub, norm_smul, hu, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (speed_nonneg p)]

private lemma vertical_diff_le_speed (p : Pair) :
    |p.1 0 - p.2 0| ≤ speed p := by
  rw [← Real.norm_eq_abs]
  change ‖(p.1 - p.2) 0‖ ≤ ‖p.1 - p.2‖
  apply PiLp.norm_apply_le

theorem gap_le_one (p : Pair) : gap p ≤ 1 := by
  unfold gap
  rcases (speed_nonneg p).eq_or_lt with h | h
  · simp [← h]
  · apply (div_le_iff₀ h).2
    rw [one_mul]
    exact vertical_diff_le_speed p

private lemma after_vertical_diff (p : Pair) (σ : Direction) :
    |(after p σ).1 0 - (after p σ).2 0| = speed p * |σ.val 0| := by
  change |((after p σ).1 - (after p σ).2) 0| = _
  rw [after_sub, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (speed_nonneg p)]

private lemma after_vertical_sum (p : Pair) (σ : Direction) :
    (after p σ).1 0 + (after p σ).2 0 = p.1 0 + p.2 0 := by
  simp only [after, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private lemma twice_max_abs (a b : ℝ) :
    2 * max |a| |b| = |a + b| + |a - b| := by
  apply le_antisymm
  · obtain ⟨hs₁, hs₂⟩ := abs_le.mp (le_refl |a + b|)
    obtain ⟨hd₁, hd₂⟩ := abs_le.mp (le_refl |a - b|)
    have hm : max |a| |b| ≤ (|a + b| + |a - b|) / 2 := by
      apply max_le
      · apply abs_le.mpr
        constructor <;> linarith
      · apply abs_le.mpr
        constructor <;> linarith
    linarith
  · obtain ⟨ha₁, ha₂⟩ := abs_le.mp (le_max_left |a| |b|)
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp (le_max_right |a| |b|)
    rcases le_total 0 (a + b) with hs | hs <;>
      rcases le_total 0 (a - b) with hd | hd
    · rw [abs_of_nonneg hs, abs_of_nonneg hd]
      linarith
    · rw [abs_of_nonneg hs, abs_of_nonpos hd]
      linarith
    · rw [abs_of_nonpos hs, abs_of_nonneg hd]
      linarith
    · rw [abs_of_nonpos hs, abs_of_nonpos hd]
      linarith

theorem angle_high {p : Pair} {σ : Direction} (hσ : 1/2 < |σ.val 0|)
    {g : ℝ} {q : Cell} (hg : 0 < g) (hx : 0 < q.2) :
    vertical g q p / 4 ≤ vertical g q (after p σ) := by
  have hd : |p.1 0 - p.2 0| ≤
      2 * |(after p σ).1 0 - (after p σ).2 0| := by
    rw [after_vertical_diff]
    linarith only [vertical_diff_le_speed p,
      mul_le_mul_of_nonneg_left hσ.le (speed_nonneg p)]
  have hm : max |p.1 0| |p.2 0| ≤
      2 * max |(after p σ).1 0| |(after p σ).2 0| := by
    have hpost := twice_max_abs ((after p σ).1 0) ((after p σ).2 0)
    rw [after_vertical_sum] at hpost
    linarith only [twice_max_abs (p.1 0) (p.2 0), hpost, hd,
      abs_nonneg (p.1 0 + p.2 0)]
  have hm0 : 0 ≤ max |p.1 0| |p.2 0| :=
    (abs_nonneg _).trans (le_max_left _ _)
  have hsq := pow_le_pow_left₀ hm0 hm 2
  rw [mul_pow] at hsq
  unfold vertical
  linarith only [hsq, mul_pos hg hx]

theorem angle_gap {p : Pair} {σ : Direction} (hσ : 1/2 < |σ.val 0|)
    (hp : 0 < speed p) : 1/2 ≤ gap (after p σ) := by
  unfold gap
  rw [after_speed, after_vertical_diff, le_div_iff₀ hp,
    mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hσ.le hp.le

end
end Column.Mirror
