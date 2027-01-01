-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay

private lemma density_change {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) :
    relativeDensity x a =
      relativeDensity x b + x * (log b - log a) + a - b := by
  unfold relativeDensity
  rcases hx.eq_or_lt with h | h
  · subst x
    ring
  · rw [Real.log_div h.ne' ha.ne', Real.log_div h.ne' hb.ne']
    ring

private lemma shifted_le {δ : ℝ} (hd : δ ≤ 1) (E y : ℝ) :
    shifted δ E y ≤ y + reference E := by
  unfold shifted
  exact add_le_add (le_refl y) (mul_le_of_le_one_left (ref_pos E).le hd)

theorem heat_initial {δ c E y : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1)
    (hc : 0 < c) (hy : 0 ≤ y) :
    heat δ E y ≤ relativeDensity y (c*reference E) + (|log c|+1)*y + reference E := by
  have hm := ref_pos E
  have hs := shifted_pos hd.1 hy E
  have hcm := mul_pos hc hm
  have hlog : reference E * (log (shifted δ E y) - log (reference E)) ≤ y := by
    have h := density_nn hm.le hs
    rw [relativeDensity, Real.log_div hm.ne' hs.ne'] at h
    have hle := shifted_le hd.2 E y
    linear_combination h + hle
  have hδ := (mul_le_mul_of_nonneg_left hlog hd.1.le).trans
    (mul_le_of_le_one_left hy hd.2)
  have hcost := mul_le_mul_of_nonneg_right (le_abs_self (log c)) hy
  have hnn := density_nn hy hs
  change (y + δ * reference E) * log (shifted δ E y / reference E) -
    shifted δ E y + reference E ≤ _
  rw [Real.log_div hs.ne' hm.ne', density_change hy hcm hs,
    Real.log_mul hc.ne' hm.ne']
  linear_combination hnn + hδ + hcost + hcm.le

theorem heat_moment {δ E y : ℝ} (hd : 0 < δ) (hy : 0 ≤ y) (hE : 0 ≤ E) :
    E/2*y ≤ heat δ E y + exp (-E/2) := by
  have hs := shifted_pos hd hy E
  have hm := ref_pos E
  have hb := Real.exp_pos (-E/2)
  have hnn := density_nn hs.le hb
  have hys : y ≤ shifted δ E y := by
    unfold shifted
    exact le_add_of_nonneg_right (mul_pos hd hm).le
  have hhalf : 0 ≤ E/2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hys hhalf
  have hM : log (reference E) = -E := Real.log_exp _
  rw [heat, density_change hs.le hm hb, hM, Real.log_exp]
  linear_combination hnn + hmul + hm.le

theorem heat_upper {δ E P y : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) (hy : 0 ≤ y)
    (hP : y ≤ P) (hE : 0 ≤ E) :
    heat δ E y ≤ (dom P δ + E + 1)*(y + reference E) := by
  have hs := shifted_pos hd.1 hy E
  have hb := slope_bound hd hy hP hE
  have hmul := mul_le_mul ((le_abs_self _).trans hb) (shifted_le hd.2 E y)
    hs.le ((abs_nonneg _).trans hb)
  change shifted δ E y * slope δ E y - shifted δ E y + reference E ≤ _
  linear_combination hmul + hs.le + hy

end
end Column.HTheorem
