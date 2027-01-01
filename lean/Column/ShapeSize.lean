-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeLocal

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

variable {u v : State}

theorem size_le (hu : Integrable u space) (hv : Integrable v space) :
    size u ≤ size (u-v) + size v := by
  unfold size
  rw [← integral_add (hu.sub hv).abs hv.abs]
  refine integral_mono hu.abs ((hu.sub hv).abs.add hv.abs) fun z => ?_
  simp only [Pi.sub_apply]
  exact abs_le.mpr ⟨by linarith [neg_le_abs (u z-v z),neg_le_abs (v z)],
    by linarith [le_abs_self (u z-v z),le_abs_self (v z)]⟩

theorem same_size {w : ℕ → State} {s : ℝ} (hv : Integrable v space)
    (hw : ∀ᶠ i in atTop, Integrable (w i) space)
    (hs : ∀ᶠ i in atTop, size (w i) = s)
    (ht : Tendsto (fun i => size (w i - v)) atTop (𝓝 0)) : size v = s := by
  refine tendsto_nhds_unique ?_ (show Tendsto (fun _ : ℕ => s) atTop (𝓝 s) from tendsto_const_nhds)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hw,hs,ht.eventually (gt_mem_nhds hε)] with n hn he h
  have h₁ := size_le hn hv
  have h₂ := size_le hv hn
  have heq : size (v - w n) = size (w n - v) := by
    unfold size
    simp only [Pi.sub_apply, abs_sub_comm (v _) (w n _)]
  change size (w n - v) < ε at h
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem size_normed (h : 0 < size u) : size (normed u) = 1 := by
  have he (z : Point) : |normed u z| = |u z| / size u := by
    rw [normed,abs_div,abs_of_pos h]
  simp only [size,he,integral_div]
  exact div_self h.ne'

theorem deficit_integrable (hu : Integrable u space) : Integrable (deficit u) space :=
  hu.neg.pos_part

theorem deficit_size (hu : Integrable u space) (hz : ∫ z, u z ∂space = 0) :
    2 * size (deficit u) = size u := by
  have he (z : Point) : 2*|deficit u z| = |u z| - u z := by
    rw [deficit,abs_of_nonneg (le_max_right _ _)]
    rcases le_total 0 (u z) with h|h
    · rw [abs_of_nonneg h,max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [abs_of_nonpos h,max_eq_left (neg_nonneg.mpr h)]
      ring
  unfold size
  rw [← integral_const_mul]
  simp_rw [he]
  rw [integral_sub hu.abs hu,hz,sub_zero]

theorem deficit_normed (hu : Integrable u space) (hp : 0 < size u) (hz : ∫ z, u z ∂space = 0) :
    size (deficit (normed u)) = 1/2 := by
  have he : ∫ z, normed u z ∂space = 0 := by unfold normed; rw [integral_div,hz,zero_div]
  have h := deficit_size (show Integrable (normed u) space from hu.div_const _) he
  rw [size_normed hp] at h
  linarith

end
end Column.Shape
