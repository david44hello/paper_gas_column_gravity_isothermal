-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TransportData

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma flux_zero_of_ae_odd {g : Direction → ℝ}
    (hi : Integrable g angular)
    (ho : ∀ᵐ w ∂angular, g (reflected w) = -g w) :
    (∫ w, g w ∂angular) = 0 := by
  have he : (∫ w, g w ∂angular) = -(∫ w, g w ∂angular) := by
    calc
      (∫ w, g w ∂angular) = ∫ w, g (reflected w) ∂angular :=
        (integral_reflected hi).symm
      _ = ∫ w, -g w ∂angular := integral_congr_ae ho
      _ = -(∫ w, g w ∂angular) := by rw [integral_neg]
  linarith only [he]

private lemma wall_pair_nonpos {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    {f : Direction → ℝ} (hb : ∀ w, f w ∈ Icc (0:ℝ) 1)
    (hw : ∀ w : Direction, 0 < w.val 0 → f w = (1-a)*f (reflected w))
    (w : Direction) :
    w.val 0 * f w + (reflected w).val 0 * f (reflected w) ≤ 0 := by
  have hle : ∀ z : Direction, 0 < z.val 0 → f z ≤ f (reflected z) := by
    intro z hz
    rw [hw z hz]
    exact mul_le_of_le_one_left (hb (reflected z)).1 (sub_le_self _ ha.1.le)
  rw [reflected_vertical, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  rcases lt_trichotomy (w.val 0) 0 with hn | hz | hp
  · have hr := hle (reflected w) (by
      rw [reflected_vertical]
      exact neg_pos.mpr hn)
    rw [reflected_twice] at hr
    exact mul_nonpos_of_nonpos_of_nonneg hn.le (sub_nonneg.mpr hr)
  · simp [hz]
  · exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (hle w hp))

theorem wall_positive {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) {f : Direction → ℝ}
    (hf : Measurable f) (hb : ∀ w, f w ∈ Icc (0:ℝ) 1)
    (hw : ∀ w : Direction, 0 < w.val 0 → f w = (1-a)*f (reflected w))
    (h : (∫ w : Direction, w.val 0 * f w ∂angular) < 0) :
    (∫ w : Direction, w.val 0 * (f w*f w) ∂angular) < 0 := by
  let u := fun w : Direction => w.val 0 * f w
  let v := fun w : Direction => w.val 0 * (f w * f w)
  have hu : Integrable u angular := by
    by_contra hn
    exact (ne_of_lt h) (integral_undef hn)
  have hv : Integrable v angular := by
    have hi : Integrable (fun w => u w * f w) angular := by
      refine hu.mono (hu.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
      filter_upwards with w
      change ‖u w * f w‖ ≤ ‖u w‖
      rw [norm_mul, Real.norm_eq_abs (f w), abs_of_nonneg (hb w).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb w).2
    simpa only [u, v, mul_assoc] using hi
  have hvr : Integrable (fun w => v (reflected w)) angular := by
    have hm : Integrable v (Measure.map reflected angular) := by
      rw [reflected_mp.map_eq]
      exact hv
    exact (integrable_map_measure hm.aestronglyMeasurable
      reflected_mp.measurable.aemeasurable).mp hm
  let D := fun w : Direction => -(v w + v (reflected w))
  have hD : Integrable D angular := (hv.add hvr).neg
  have hfac : ∀ w : Direction,
      D w = -(u w + u (reflected w)) * (f w + f (reflected w)) := by
    intro w
    simp only [D, v, u, reflected_vertical]
    ring
  have hpos : 0 ≤ᵐ[angular] D := by
    filter_upwards with w
    change 0 ≤ D w
    rw [hfac]
    exact mul_nonneg (neg_nonneg.mpr (wall_pair_nonpos ha hb hw w))
      (add_nonneg (hb w).1 (hb (reflected w)).1)
  apply lt_of_not_ge
  intro hnonneg
  change 0 ≤ (∫ w, v w ∂angular) at hnonneg
  have hz : (∫ w, D w ∂angular) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hpos)
    change (∫ w, -(v w + v (reflected w)) ∂angular) ≤ 0
    rw [integral_neg, integral_add hv hvr, integral_reflected hv]
    exact neg_nonpos.mpr (add_nonneg hnonneg hnonneg)
  have hae : D =ᵐ[angular] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hpos hD).mp hz
  apply (ne_of_lt h)
  apply flux_zero_of_ae_odd hu
  filter_upwards [hae] with w he
  change D w = 0 at he
  change u (reflected w) = -u w
  rw [hfac] at he
  rcases mul_eq_zero.mp he with he' | he'
  · linarith only [he']
  · have h0 : f w = 0 := by
      linarith only [he', (hb w).1, (hb (reflected w)).1]
    have h1 : f (reflected w) = 0 := by
      simpa only [h0, zero_add] using he'
    simp [u, h0, h1]

end
end Column.Slab
