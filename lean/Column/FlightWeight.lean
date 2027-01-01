-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.AngularLaw

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def flightWeight (α m : ℝ) (x : Site) (w : Direction) (s : ℝ) :=
  (1-α)^contacts x (w,s) * exp (-m*s)

def survival (α m : ℝ) (x : Site) (w : Direction) :=
  m * ∫ s in Ioi (0:ℝ), flightWeight α m x w s

def grazingBound (c z : ℝ) : ℝ :=
  if z = 0 then 1 else min 1 (c/|z|)

theorem weight_meas (α m : ℝ) (x : Site) :
    Measurable (Function.uncurry (flightWeight α m x)) := by
  have hc : Measurable (fun n : ℕ => (1-α)^n) := measurable_of_countable _
  exact (hc.comp (measurable_contacts x)).mul
    (show Measurable (fun y : Draw => exp (-m*y.2)) by fun_prop)

theorem weight_nonneg {α : ℝ} (ha : α ≤ 1) (m : ℝ) (x : Site) (w : Direction) (s : ℝ) :
    0 ≤ flightWeight α m x w s := mul_nonneg (pow_nonneg (sub_nonneg.mpr ha) _) (exp_pos _).le

theorem weight_le {α : ℝ} (ha : α ∈ Ioc (0:ℝ) 1) (m : ℝ)
    (x : Site) (w : Direction) (s : ℝ) : flightWeight α m x w s ≤ exp (-m*s) :=
  mul_le_of_le_one_left (exp_pos _).le
    (pow_le_one₀ (sub_nonneg.mpr ha.2) (sub_le_self _ ha.1.le))

theorem weight_integrable {α m : ℝ} (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (x : Site) (w : Direction) : IntegrableOn (flightWeight α m x w) (Ioi 0) := by
  refine Integrable.mono' (flight_int hm)
    ((weight_meas α m x).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (weight_nonneg ha.2 _ _ _ _)]
  exact weight_le ha _ _ _ _

theorem survival_meas (α m : ℝ) (x : Site) : Measurable (survival α m x) := by
  apply measurable_const.mul
  exact (weight_meas α m x).stronglyMeasurable.integral_prod_right.measurable

theorem survival_bounds {α m : ℝ} (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (x : Site) (w : Direction) : survival α m x w ∈ Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg hm.le (integral_nonneg (weight_nonneg ha.2 m x w)),?_⟩
  have h := integral_mono (weight_integrable ha hm x w) (flight_int hm) (weight_le ha m x w)
  refine (mul_le_mul_of_nonneg_left h hm.le).trans_eq ?_
  rw [flight_tail hm,mul_zero,exp_zero,mul_one_div,div_self hm.ne']

theorem density_eq (α m q : ℝ) (x : Site) (y : Draw) :
    density α m q x y = scattering q x.2 y.1 * flightWeight α m x y.1 y.2 := mul_assoc _ _ _

theorem density_integrable {α m q : ℝ} (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q)
    (x : Site) : Integrable (density α m q x) drawMeasure := by
  refine ((scattering_integral hq x.2).1.mul_prod (flight_int hm)).mono'
    (measurable_density _ _ _ _).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (density_nonneg ha.2 _ _ _ _),density_eq]
  exact mul_le_mul_of_nonneg_left (weight_le ha _ _ _ _) (scattering_nonneg _ _ _)

theorem row_mass {α m q : ℝ} (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q)
    (x : Site) : m * (∫ y, density α m q x y ∂drawMeasure) =
      ∫ w, scattering q x.2 w * survival α m x w ∂angular := by
  let _ := Column.angular_prob
  rw [show (∫ y, density α m q x y ∂drawMeasure) = ∫ w, (∫ s in Ioi (0:ℝ),
        density α m q x (w,s)) ∂angular from integral_prod _ (density_integrable ha hm hq x),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [density_eq,integral_const_mul,survival,mul_left_comm m]

end
end Column.Slab
