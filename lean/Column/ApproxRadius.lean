-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PositiveMode
public import Column.MassOperatorNorm

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma transfer_change_point {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (m n q : ℝ) (x : Site) (y : Draw) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(n:ℂ) * ((density a n q x y : ℂ) * z) -
      (m:ℂ) * ((density a m q x y : ℂ) * z)‖ ≤
      scattering q x.2 y.1 * |n*exp (-n*y.2)-m*exp (-m*y.2)| := by
  have hp : 0 ≤ (1-a)^contacts x y :=
    pow_nonneg (sub_nonneg.mpr ha.2) _
  have hp' : (1-a)^contacts x y ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr ha.2) (sub_le_self 1 ha.1.le)
  have hs := scattering_nonneg q x.2 y.1
  have he : n * density a n q x y - m * density a m q x y =
      (scattering q x.2 y.1 * (n*exp (-n*y.2)-m*exp (-m*y.2))) *
        (1-a)^contacts x y := by
    simp only [density_eq, flightWeight]
    ring
  rw [← mul_assoc (n:ℂ), ← mul_assoc (m:ℂ), ← sub_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) hz).trans ?_
  rw [he, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hp]
  exact mul_le_of_le_one_right (mul_nonneg hs (abs_nonneg _)) hp'

private lemma transfer_change_int {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    Integrable (fun s : ℝ => |n*exp (-n*s)-m*exp (-m*s)|)
      (volume.restrict (Ioi 0)) := by
  have hi (t : ℝ) (ht : 0 < t) :
      Integrable (fun s : ℝ => t * exp (-t*s)) (volume.restrict (Ioi 0)) := by
    have h : Integrable (fun s : ℝ => exp (-t*s)) (volume.restrict (Ioi 0)) :=
      flight_int ht
    exact h.const_mul t
  exact ((hi n hn).sub (hi m hm)).abs

theorem transfer_change {a m n q : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hn : 0 < n) (hq : 2 < q) (F : C(Site,ℂ)) (hF : ‖F‖ ≤ 1) :
    ‖transfer a n q F - transfer a m q F‖ ≤
      4/(q-2) * ∫ s in Ioi (0:ℝ), |n*exp (-n*s)-m*exp (-m*s)| := by
  let _ := Column.angular_prob
  rw [ContinuousMap.norm_le_of_nonempty]
  intro x
  rw [sub_apply, transfer_apply ha hn hq, transfer_apply ha hm hq]
  let D := fun s : ℝ => |n*exp (-n*s)-m*exp (-m*s)|
  have hD : Integrable D (volume.restrict (Ioi 0)) :=
    transfer_change_int hm hn
  have hprod : Integrable (fun y : Draw => scattering q x.2 y.1 * D y.2)
      drawMeasure :=
    (scattering_integral hq x.2).1.mul_prod hD
  have he : (∫ y : Draw, scattering q x.2 y.1 * D y.2 ∂drawMeasure) =
      4/(q-2) * ∫ s in Ioi (0:ℝ), D s := by
    unfold drawMeasure
    rw [integral_prod_mul, (scattering_integral hq x.2).2]
  have hin := ((as_source F).integrable ha hn hq x).const_mul (n:ℂ)
  have him := ((as_source F).integrable ha hm hq x).const_mul (m:ℂ)
  change ‖(n:ℂ) * (∫ y, (density a n q x y : ℂ) * F (previous x y) ∂drawMeasure) -
    (m:ℂ) * (∫ y, (density a m q x y : ℂ) * F (previous x y) ∂drawMeasure)‖ ≤ _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hin him]
  refine le_trans ?_ he.le
  apply norm_integral_le_of_norm_le hprod
  refine Filter.Eventually.of_forall fun y => ?_
  exact transfer_change_point ha m n q x y (F (previous x y))
    (((as_source F).bound (previous x y)).trans hF)

end
end Column.Slab
