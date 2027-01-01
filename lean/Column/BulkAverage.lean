-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ApproachInputs

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

abbrev SlabField := ℝ → Direction → ℝ

def slabVolume := (volume.restrict (Ioc (0:ℝ) 1)).prod angular

def avg (f : SlabField) : ℝ := ∫ p, f p.1 p.2 ∂slabVolume

def turn (f : SlabField) : SlabField := fun x v => f x (reflected v)

structure Regular (f : SlabField) : Prop where
  meas : Measurable (Function.uncurry f)
  bound : ∃ c : ℝ, ∀ x v, |f x v| ≤ c

variable {f g : SlabField}

theorem slab_volume_prob : IsProbabilityMeasure slabVolume := by
  let _ := Column.angular_prob
  constructor
  rw [slabVolume,Measure.prod_apply MeasurableSet.univ]
  simp [Real.volume_Ioc]

theorem Regular.int (h : Regular f) : Integrable (Function.uncurry f) slabVolume := by
  let _ := slab_volume_prob
  obtain ⟨c,hc⟩ := h.bound
  refine (integrable_const c).mono' h.meas.aestronglyMeasurable ?_
  filter_upwards with p
  exact (Real.norm_eq_abs _).le.trans (hc p.1 p.2)

theorem Regular.slice_meas (h : Regular f) (x : ℝ) : Measurable (f x) :=
  h.meas.comp (measurable_const.prodMk measurable_id)

theorem Regular.slice_int (h : Regular f) (x : ℝ) : Integrable (f x) angular := by
  let _ := Column.angular_prob
  obtain ⟨c,hc⟩ := h.bound
  refine (integrable_const c).mono' (h.slice_meas x).aestronglyMeasurable ?_
  exact Eventually.of_forall fun v => (Real.norm_eq_abs _).le.trans (hc x v)

theorem Regular.flip (h : Regular f) : Regular (turn f) := by
  obtain ⟨c,hc⟩ := h.bound
  exact ⟨h.meas.comp (measurable_fst.prodMk (reflected_mp.measurable.comp measurable_snd)),
    c,fun x v => hc x (reflected v)⟩

theorem Regular.sub (h : Regular f) (k : Regular g) : Regular (f-g) := by
  obtain ⟨c,hc⟩ := h.bound
  obtain ⟨d,hd⟩ := k.bound
  exact ⟨h.meas.sub k.meas,c+d,fun x v =>
    (abs_sub _ _).trans (add_le_add (hc x v) (hd x v))⟩

theorem Regular.mul (h : Regular f) (k : Regular g) : Regular (f*g) := by
  obtain ⟨c,hc⟩ := h.bound
  obtain ⟨d,hd⟩ := k.bound
  refine ⟨h.meas.mul k.meas,c*d,fun x v => ?_⟩
  change |f x v*g x v| ≤ c*d
  rw [abs_mul]
  exact mul_le_mul (hc _ _) (hd _ _) (abs_nonneg _) ((abs_nonneg _).trans (hc x v))

theorem Regular.avg_height (h : Regular f) :
    avg f = ∫ x in Ioc (0:ℝ) 1, ∫ v, f x v ∂angular := by
  let _ := Column.angular_prob
  exact integral_prod _ h.int

theorem Regular.avg_angle (h : Regular f) :
    avg f = ∫ v, (∫ x in Ioc (0:ℝ) 1, f x v) ∂angular := by
  let _ := Column.angular_prob
  exact integral_prod_symm _ h.int

theorem Regular.angle_int (h : Regular f) :
    Integrable (fun v => ∫ x in Ioc (0:ℝ) 1, f x v) angular := by
  let _ := Column.angular_prob
  exact Integrable.integral_prod_right h.int

theorem Regular.height_int (h : Regular f) :
    IntegrableOn (fun x => ∫ v, f x v ∂angular) (Ioc 0 1) := by
  let _ := Column.angular_prob
  exact Integrable.integral_prod_left h.int

theorem avg_sub (h : Regular f) (k : Regular g) : avg (f-g) = avg f - avg g :=
  integral_sub h.int k.int

theorem avg_nonneg (h : ∀ x v, 0 ≤ f x v) : 0 ≤ avg f :=
  integral_nonneg fun _ => h _ _

theorem avg_le (h : Regular f) (k : Regular g)
    (he : ∀ x, (∫ v, f x v ∂angular) ≤ ∫ v, g x v ∂angular) : avg f ≤ avg g := by
  rw [h.avg_height,k.avg_height]
  exact integral_mono h.height_int k.height_int he

theorem avg_swap (h : Regular f) (k : Regular g) : avg (turn f * g) = avg (f * turn g) := by
  rw [(h.flip.mul k).avg_height,(h.mul k.flip).avg_height]
  apply integral_congr_ae
  filter_upwards with x
  have e := integral_reflected ((h.mul k.flip).slice_int x)
  simpa only [Pi.mul_apply,turn,reflected_twice] using e

theorem source_regular (F : C(Site,ℝ)) : Regular (sourceAt F) := by
  refine ⟨F.continuous.measurable.comp
    ((clipped_cont.measurable.comp measurable_fst).prodMk measurable_snd),‖F‖,fun x v => ?_⟩
  exact (Real.norm_eq_abs _).ge.trans (F.norm_coe_le_norm (clipped x,v))

end
end Column.Slab
