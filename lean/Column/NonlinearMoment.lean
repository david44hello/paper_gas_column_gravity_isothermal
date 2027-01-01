-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Spatial
public import Column.ShapePower

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma first_moment_pointwise {x p P y : ℝ} (v : V)
    (hx : 0 < x) (hP : 0 ≤ P)
    (hb : (1+2*x+‖v‖^2)^(p/2) * y ≤ P) :
    (1+‖v‖) * y ≤ 2*P * Shape.weight 1 1 (p-1) (x,v) := by
  let B : ℝ := 1+2*x+‖v‖^2
  have hB : 0 < B := by
    unfold B
    positivity
  have h₁ : 1 ≤ Real.sqrt B := by
    apply Real.le_sqrt_of_sq_le
    unfold B
    linarith [sq_nonneg ‖v‖]
  have h₂ : ‖v‖ ≤ Real.sqrt B := by
    apply Real.le_sqrt_of_sq_le
    unfold B
    linarith
  have hs : 1+‖v‖ ≤ 2 * B ^ ((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    linarith
  have hy : y ≤ P * B ^ (-(p/2)) := by
    rw [Real.rpow_neg hB.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hB _), mul_comm y]
    exact hb
  have hw : Shape.weight 1 1 (p-1) (x,v) = B ^ (-(p-1)/2) := by
    change (1+2*energy 1 x v/1)^(-(p-1)/2) = B ^ (-(p-1)/2)
    have he : 1+2*energy 1 x v/1 = B := by
      unfold energy B
      ring
    rw [he]
  calc
    (1+‖v‖) * y = y * (1+‖v‖) := mul_comm _ _
    _ ≤ (P * B ^ (-(p/2))) * (2 * B ^ ((1:ℝ)/2)) :=
      mul_le_mul hy hs (by positivity)
        (mul_nonneg hP (Real.rpow_nonneg hB.le _))
    _ = 2*P * (B ^ (-(p/2)) * B ^ ((1:ℝ)/2)) := by ring
    _ = 2*P * Shape.weight 1 1 (p-1) (x,v) := by
      rw [hw, ← Real.rpow_add hB,
        show -(p/2) + (1:ℝ)/2 = -(p-1)/2 by ring]

private lemma first_moment_ae {T α p P t : ℝ} {f : Gas}
    (hf : OnInterval T α p P f) (ht : t ∈ Icc (0:ℝ) T)
    (hP : 0 ≤ P) :
    ∀ᵐ z ∂space, (1+‖z.2‖) * val f t z ≤
      2*P * Shape.weight 1 1 (p-1) z := by
  have hl : Measurable (fun z : Point => 1+‖z.2‖) := by
    fun_prop
  have hm : Measurable (fun z : Point => (1+‖z.2‖) * val f t z) :=
    hl.mul (hf.at_time t)
  have hw : Measurable (fun z : Point =>
      2*P * Shape.weight 1 1 (p-1) z) := by
    unfold Shape.weight energy
    fun_prop
  have hpos : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 < x :=
    ae_restrict_mem measurableSet_Ioi
  unfold space
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm hw)).2
  filter_upwards [hf.fiber ht, hpos] with x hk hx
  filter_upwards [hk.bound] with v hv
  exact first_moment_pointwise v hx hP hv

theorem first_moment_control {T α p P t : ℝ} {f : Gas}
    (hf : OnInterval T α p P f) (ht : t ∈ Icc (0:ℝ) T)
    (hp : 6 < p) (hP : 0 ≤ P) :
    Integrable (val f t) space ∧
    Integrable (fun z : Point => (1+‖z.2‖) * val f t z) space ∧
    (∫ z, (1+‖z.2‖) * val f t z ∂space) ≤
      2*P * ∫ z, Shape.weight 1 1 (p-1) z ∂space := by
  have hw : Integrable (Shape.weight 1 1 (p-1)) space :=
    Shape.weight_integrable (by norm_num) (by norm_num) (by linarith)
  have hmajor : Integrable (fun z : Point =>
      2*P * Shape.weight 1 1 (p-1) z) space :=
    hw.const_mul (2*P)
  have hdom := first_moment_ae hf ht hP
  have hnonneg : ∀ z : Point, 0 ≤ val f t z :=
    fun z => hf.nonneg t z.1 z.2
  have hle : ∀ z : Point, val f t z ≤ (1+‖z.2‖) * val f t z := by
    intro z
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (hnonneg z))
  have hl : Measurable (fun z : Point => 1+‖z.2‖) := by
    fun_prop
  have hm : Measurable (fun z : Point => (1+‖z.2‖) * val f t z) :=
    hl.mul (hf.at_time t)
  have hi : Integrable (fun z : Point => (1+‖z.2‖) * val f t z) space := by
    refine hmajor.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hdom] with z hz
    change ‖(1+‖z.2‖) * val f t z‖ ≤ 2*P * Shape.weight 1 1 (p-1) z
    rw [Real.norm_of_nonneg ((hnonneg z).trans (hle z))]
    exact hz
  refine ⟨?_, hi, ?_⟩
  · refine hi.mono' (hf.at_time t).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (hnonneg z)]
    exact hle z
  · calc
      (∫ z, (1+‖z.2‖) * val f t z ∂space) ≤
          ∫ z, 2*P * Shape.weight 1 1 (p-1) z ∂space :=
        integral_mono_ae hi hmajor hdom
      _ = 2*P * ∫ z, Shape.weight 1 1 (p-1) z ∂space := by
        rw [integral_const_mul]

end
end Column.Ancient
