-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Exhaustion

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

private lemma heat_le_on_cut {δ y P e b : ℝ}
    (hd : δ ∈ Ioc (0:ℝ) 1) (hy : 0 ≤ y) (hb : y ≤ P)
    (he : 0 ≤ e) (hc : e ≤ b) :
    ‖heat δ e y‖ ≤ (dom P δ + b + 1) * (y + reference e) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (heat_pos hd.1 hy e)]
  have hr := ref_pos e
  have hs := shifted_pos hd.1 hy e
  have hsum : shifted δ e y ≤ y + reference e := by
    unfold shifted
    linarith only [mul_le_mul_of_nonneg_right hd.2 hr.le]
  have hlog : |slope δ e y| ≤ dom P δ + b := by
    linarith only [slope_bound hd hy hb he, hc]
  have hdom : 0 ≤ dom P δ + b :=
    (abs_nonneg (slope δ e y)).trans hlog
  have hmul := mul_le_mul_of_nonneg_left
    ((le_abs_self (slope δ e y)).trans hlog) hs.le
  have hmajor := mul_le_mul_of_nonneg_right hsum hdom
  change shifted δ e y * slope δ e y - shifted δ e y + reference e ≤ _
  linarith only [hmul, hmajor, hs, hy]

theorem heat_input_bound {T α p P t : ℝ} {f : Gas}
    (hf : OnInterval T α p P f) (ht : t ∈ Icc (0:ℝ) T)
    (hp : 6 < p) (hm : Measurable (val f t)) :
    ∀ᵐ z ∂space, val f t z ≤ P := by
  have hset : MeasurableSet {z : Point | val f t z ≤ P} :=
    measurableSet_le hm measurable_const
  refine lift_back (P := fun z => val f t z ≤ P) hset ?_
  refine ae_physical (g := 1) (P := fun x v => f t x v ≤ P)
    zero_lt_one hset ?_
  filter_upwards [hf.bound t ht] with x hx
  intro hpos
  filter_upwards [hx hpos] with v hv
  have he : 0 ≤ energy 1 x v := by
    unfold energy
    positivity
  have hw : 1 ≤ (1 + 2 * energy 1 x v) ^ (p / 2) :=
    Real.one_le_rpow (by linarith) (by linarith)
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right hw (hf.nonneg t x v)).trans hv

theorem clipped_heat_int {T α p P δ : ℝ} {f : Gas} (hf : OnInterval T α p P f)
    (hp : 6 < p) (hP : 0 ≤ P) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hi : Integrable (fun z : Point => reference (energy 1 z.1 z.2)) space)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (b : ℕ) :
    Integrable (clippedField (b:ℝ) (ent δ f) t) space := by
  have hv : Measurable (val f t) := by
    have hm : Measurable (fun z : Point => ((t, z.1), z.2)) := by
      fun_prop
    exact hf.measurable.comp hm
  have hE : Measurable (fun z : Point => energy 1 z.1 z.2) :=
    E_meas 1
  have hent : Measurable (ent δ f t) := by
    have hm : Measurable (fun z : Point =>
        (δ, energy 1 z.1 z.2, val f t z)) :=
      measurable_const.prodMk (hE.prodMk hv)
    exact heat_meas.comp hm
  have hcut : MeasurableSet {z : Point | energy 1 z.1 z.2 ≤ (b:ℝ)} :=
    measurableSet_le hE measurable_const
  have hm : Measurable (clippedField (b:ℝ) (ent δ f) t) := by
    unfold clippedField
    exact Measurable.ite hcut hent measurable_const
  have hmajor : Integrable (fun z : Point =>
      (dom P δ + (b:ℝ) + 1) *
        (val f t z + reference (energy 1 z.1 z.2))) space :=
    (((first_moment_control hf ht hp hP).1).add hi).const_mul _
  have hb := heat_input_bound hf ht hp hv
  have he : ∀ᵐ z ∂space, 0 ≤ energy 1 z.1 z.2 :=
    Isolated.positive (g := 1) zero_lt_one
  refine hmajor.mono' hm.aestronglyMeasurable ?_
  filter_upwards [hb, he] with z hz hez
  have hn : 0 ≤ val f t z := hf.nonneg t z.1 z.2
  change ‖clippedField (b:ℝ) (ent δ f) t z‖ ≤
    (dom P δ + (b:ℝ) + 1) *
      (val f t z + reference (energy 1 z.1 z.2))
  unfold clippedField
  split
  · rename_i hc
    exact heat_le_on_cut hd hn hz hez hc
  · rw [norm_zero]
    have hr := ref_pos (energy 1 z.1 z.2)
    unfold dom
    positivity

end
end Column.HTheorem
