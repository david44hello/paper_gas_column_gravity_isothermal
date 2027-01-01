-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.VerticalReflection

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

/-- L acting on a real continuous source at height x. Clipping
only specifies the extension used in interval integrals. -/
def transport (a m : ℝ) (F : C(Site,ℝ)) (x : ℝ) (w : Direction) :=
  m * ∫ s in Ioi (0:ℝ), flightWeight a m (clipped x,w) w s *
    F (previous (clipped x,w) (w,s))

def sourceAt (F : C(Site,ℝ)) (x : ℝ) (w : Direction) := F (clipped x,w)

def angularGain (q : ℝ) (f : Direction → ℝ) (v : Direction) :=
  ∫ w, scattering q v w * f w ∂angular

def liftSource (F : C(Site,ℝ)) : C(Site,ℂ) :=
  ⟨fun x => (F x : ℂ), by fun_prop⟩

def mode (a m q r : ℝ) (F : C(Site,ℝ)) : Prop :=
  ‖F‖ = 1 ∧ (∀ y, 0 ≤ F y) ∧
  transfer a m q (liftSource F) = (r:ℂ) • liftSource F

theorem clip_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (clipped x).val = x :=
  (congrArg (max (0:ℝ)) (min_eq_left hx.2)).trans (max_eq_right hx.1)

theorem clipped_cont : Continuous clipped := by
  unfold clipped
  fun_prop

theorem sourceAt_cont (F : C(Site,ℝ)) (w : Direction) : Continuous (fun x => sourceAt F x w) :=
  F.continuous.comp (clipped_cont.prodMk continuous_const)

theorem liftSource_source (F : C(Site,ℝ)) : Source (liftSource F) ‖F‖ := by
  refine ⟨(liftSource F).continuous.measurable,norm_nonneg _,fun x => ?_⟩
  change ‖(F x : ℂ)‖ ≤ ‖F‖
  rw [Complex.norm_real]
  exact F.norm_coe_le_norm _

variable {a m q r : ℝ} {F : C(Site,ℝ)}

theorem real_integral {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : Integrable f μ) : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (integral_re hf).symm

theorem transport_re (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (F : C(Site,ℝ))
    (x : ℝ) (w : Direction) :
    transport a m F x w = m * (along a m (liftSource F) (clipped x,w) w).re := by
  have hi := (liftSource_source F).int_leg ha hm (clipped x,w) w
  unfold transport along
  rw [real_integral hi]
  simp [leg,liftSource]

theorem transport_bound (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (F : C(Site,ℝ)) (x : ℝ) (w : Direction) :
    |transport a m F x w| ≤ ‖F‖ := by
  rw [transport_re ha hm,abs_mul,abs_of_pos hm]
  have h := (liftSource_source F).norm_along ha hm (clipped x,w) w
  exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h) hm.le).trans_eq
    (mul_div_cancel₀ _ hm.ne')

theorem transport_nonneg (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hf : ∀ y, 0 ≤ F y) (x : ℝ) (w : Direction) : 0 ≤ transport a m F x w :=
  mul_nonneg hm.le (integral_nonneg fun _ => mul_nonneg (weight_nonneg ha.2 _ _ _ _) (hf _))

theorem transport_meas_direction (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (F : C(Site,ℝ)) (x : ℝ) : Measurable (transport a m F x) := by
  have eq (w : Direction) :
      transport a m F x w = m * (along a m (liftSource F) (clipped x,
        Classical.choice (inferInstance : Nonempty Direction)) w).re := by
    rw [transport_re ha hm]
    rfl
  simp_rw [funext eq]
  exact measurable_const.mul (Complex.continuous_re.measurable.comp ((liftSource_source F).meas_along _ _ _))

theorem mode.gain (h : mode a m q r F) (ha : a ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) (x : ℝ) (v : Direction) :
    angularGain q (transport a m F x) v = r * sourceAt F x v := by
  let p : Site := (clipped x,v)
  have he := congrArg (fun G : C(Site,ℂ) => (G p).re) h.2.2
  change (transfer a m q (liftSource F) p).re = ((r:ℂ) * (F p:ℂ)).re at he
  rw [transfer_apply ha hm hq,(liftSource_source F).raw_eq ha hm hq] at he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  rw [real_integral ((liftSource_source F).int_outer ha hm hq p p.2),← integral_const_mul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with w
  rw [transport_re ha hm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    mul_left_comm]
  rfl

end
end Column.Slab
