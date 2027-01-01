-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PhysicalCurve

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

/-- A bounded measurable source. The estimate uses its supplied
pointwise bound, so null sets of inputs need no representative choice. -/
structure Source (F : Site → ℂ) (C : ℝ) : Prop where
  measurable : Measurable F
  nonneg : 0 ≤ C
  bound : ∀ x, ‖F x‖ ≤ C

def leg (α m : ℝ) (F : Site → ℂ) (x : Site) (w : Direction) (s : ℝ) : ℂ :=
  (flightWeight α m x w s : ℂ) * F (previous x (w,s))

def along (α m : ℝ) (F : Site → ℂ) (x : Site) (w : Direction) : ℂ :=
  ∫ s in Ioi (0:ℝ), leg α m F x w s

variable {α m q C : ℝ} {F : Site → ℂ}

theorem as_source (F : C(Site,ℂ)) : Source F ‖F‖ :=
  ⟨F.continuous.measurable,norm_nonneg _,F.norm_coe_le_norm⟩

theorem Source.meas_leg (h : Source F C) (α m : ℝ) (x : Site) :
    Measurable (Function.uncurry (leg α m F x)) :=
  (weight_meas α m x).complex_ofReal.mul (h.measurable.comp (measurable_previous x))

theorem Source.meas_along (h : Source F C) (α m : ℝ) (x : Site) :
    Measurable (along α m F x) :=
  (h.meas_leg α m x).stronglyMeasurable.integral_prod_right.measurable

theorem Source.norm_leg (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1)
    (m : ℝ) (x : Site) (w : Direction) (s : ℝ) :
    ‖leg α m F x w s‖ ≤ exp (-m*s)*C := by
  rw [leg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg ha.2 _ _ _ _)]
  exact mul_le_mul (weight_le ha _ _ _ _) (h.bound _) (norm_nonneg _) (exp_pos _).le

theorem Source.int_leg (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (x : Site) (w : Direction) :
    IntegrableOn (leg α m F x w) (Ioi 0) := by
  exact ((Integrable.mul_const (flight_int hm) C)).mono'
    (((h.meas_leg _ _ _).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (Eventually.of_forall (h.norm_leg ha _ _ _))

theorem Source.norm_along (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (x : Site) (w : Direction) : ‖along α m F x w‖ ≤ C/m := by
  refine (norm_integral_le_of_norm_le (Integrable.mul_const (flight_int hm) C)
    (Eventually.of_forall (h.norm_leg ha m x w))).trans_eq ?_
  rw [integral_mul_const,flight_tail hm,mul_zero,exp_zero]
  ring

theorem Source.integrable (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) (x : Site) :
    Integrable (fun y => (density α m q x y : ℂ) * F (previous x y)) drawMeasure := by
  refine ((density_integrable ha hm hq x).mul_const C).mono'
    (((measurable_density _ _ _ _).complex_ofReal.mul
      (h.measurable.comp (measurable_previous x))).aestronglyMeasurable) ?_
  filter_upwards with y
  have hn := density_nonneg ha.2 m q x y
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (h.bound _) hn

theorem Source.raw_eq (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) (x : Site) :
    raw α m q F x = ∫ w, (scattering q x.2 w : ℂ) * along α m F x w ∂angular := by
  let _ := Column.angular_prob
  unfold raw
  rw [drawMeasure,integral_prod _ (h.integrable ha hm hq x)]
  apply integral_congr_ae
  filter_upwards with w
  simp only [density_eq,Complex.ofReal_mul,mul_assoc,integral_const_mul,along,leg]

theorem Source.int_outer (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) (x : Site) (v : Direction) :
    Integrable (fun w => (scattering q v w : ℂ) * along α m F x w) angular := by
  refine ((scattering_integral hq v).1.mul_const (C/m)).mono'
    (((measurable_scattering _ _).complex_ofReal.mul (h.meas_along _ _ _)).aestronglyMeasurable) ?_
  filter_upwards with w
  have hn := scattering_nonneg q v w
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (h.norm_along ha hm _ _) hn

theorem Source.norm_raw (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) (x : Site) : ‖raw α m q F x‖ ≤ 4/(q-2)/m*C := by
  rw [h.raw_eq ha hm hq]
  obtain ⟨hi,he⟩ := scattering_integral hq x.2
  refine (norm_integral_le_of_norm_le (hi.mul_const (C/m)) ?_).trans_eq ?_
  · filter_upwards with w
    have hn := scattering_nonneg q x.2 w
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (h.norm_along ha hm _ _) hn
  · rw [integral_mul_const,he]
    ring

end
end Column.Slab
