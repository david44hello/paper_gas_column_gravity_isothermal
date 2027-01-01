-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SegmentIntegral
public import Column.MassOperatorNorm

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma realLeg_zero_bound {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (F : C(Site,ℝ)) (hF : ‖F‖ ≤ 1) (x : ℝ) (w : Direction) (s : ℝ) :
    ‖realLeg a 0 F x w s‖ ≤ 1 := by
  have hw : ‖flightWeight a 0 (clipped x,w) w s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg ha.2 _ _ _ _)]
    simpa only [neg_zero, zero_mul, Real.exp_zero] using
      weight_le ha 0 (clipped x,w) w s
  have hf : ‖F (previous (clipped x,w) (w,s))‖ ≤ 1 :=
    (F.norm_coe_le_norm _).trans hF
  unfold realLeg
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hf).trans hw

private lemma realLeg_mass_change {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (m n : ℝ) (F : C(Site,ℝ)) (hF : ‖F‖ ≤ 1)
    (x : ℝ) (w : Direction) (s : ℝ) :
    ‖n * realLeg a n F x w s - m * realLeg a m F x w s‖ ≤
      |n*exp (-n*s)-m*exp (-m*s)| := by
  have he :
      n * realLeg a n F x w s - m * realLeg a m F x w s =
        (n*exp (-n*s)-m*exp (-m*s)) * realLeg a 0 F x w s := by
    simp only [realLeg, flightWeight, neg_zero, zero_mul, Real.exp_zero, mul_one]
    ring
  rw [he, norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (realLeg_zero_bound ha F hF x w s)

private lemma transport_mass_change {a m n : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hn : 0 < n) (F : C(Site,ℝ)) (hF : ‖F‖ ≤ 1)
    (x : ℝ) (w : Direction) :
    |transport a n F x w - transport a m F x w| ≤
      ∫ s in Ioi (0:ℝ), |n*exp (-n*s)-m*exp (-m*s)| := by
  have hn' : Integrable (fun s => n * realLeg a n F x w s)
      (volume.restrict (Ioi (0:ℝ))) :=
    Integrable.const_mul (realLeg_int ha hn F x w) n
  have hm' : Integrable (fun s => m * realLeg a m F x w s)
      (volume.restrict (Ioi (0:ℝ))) :=
    Integrable.const_mul (realLeg_int ha hm F x w) m
  have hb : Integrable (fun s : ℝ => |n*exp (-n*s)-m*exp (-m*s)|)
      (volume.restrict (Ioi (0:ℝ))) :=
    ((Integrable.const_mul (flight_int hn) n).sub
      (Integrable.const_mul (flight_int hm) m)).abs
  change |n * (∫ s in Ioi (0:ℝ), realLeg a n F x w s) -
    m * (∫ s in Ioi (0:ℝ), realLeg a m F x w s)| ≤ _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hn' hm',
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hb
    (Eventually.of_forall fun s => realLeg_mass_change ha m n F hF x w s)

private lemma transport_source_change {a m : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (F G : C(Site,ℝ)) (x : ℝ) (w : Direction) :
    |transport a m F x w - transport a m G x w| ≤ ‖F-G‖ := by
  change |m * (∫ s in Ioi (0:ℝ), realLeg a m F x w s) -
    m * (∫ s in Ioi (0:ℝ), realLeg a m G x w s)| ≤ _
  rw [← mul_sub, ← integral_sub (realLeg_int ha hm F x w)
    (realLeg_int ha hm G x w)]
  simpa only [transport, realLeg, sub_apply, mul_sub] using
    (transport_bound ha hm (F-G) x w)

theorem transport_change {a m n : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hn : 0 < n)
    (F G : C(Site,ℝ)) (hF : ‖F‖ ≤ 1) (x : ℝ) (w : Direction) :
    |transport a n F x w - transport a m G x w| ≤
      (∫ s in Ioi (0:ℝ), |n*exp (-n*s)-m*exp (-m*s)|) + ‖F-G‖ := by
  calc
    _ ≤ |transport a n F x w - transport a m F x w| +
        |transport a m F x w - transport a m G x w| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add (transport_mass_change ha hm hn F hF x w)
      (transport_source_change ha hm F G x w)

end
end Column.Slab
