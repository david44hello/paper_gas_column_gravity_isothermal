-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ConeMeasure
public import Column.ConeTail
public import Column.FlightSeries

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open scoped RealInnerProductSpace

theorem vertical_law :
    Measure.map (fun w : Direction => w.val 0) angular =
      ENNReal.ofReal (1/2) • volume.restrict (Ioc (-1:ℝ) 1) := by
  let _ := Column.angular_prob
  have hm : Measurable (fun w : Direction => w.val 0) := by fun_prop
  let _ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr Column.angular_prob
  apply law_from_caps
  · intro t
    rw [Measure.map_apply hm measurableSet_Iio,Measure.map_apply hm measurableSet_Ioi]
    have h := spin_preserving (LinearIsometryEquiv.neg ℝ : V ≃ₗᵢ[ℝ] V)
    rw [← h.measure_preimage (hm measurableSet_Iio).nullMeasurableSet]
    congr 1
    ext w
    change -w.val 0 < -t ↔ t < w.val 0
    exact neg_lt_neg_iff
  · intro t ht
    rw [Measure.map_apply hm measurableSet_Ioi]
    exact angular_tail ht

theorem projection_law (v : Direction) :
    Measure.map (fun w : Direction => inner ℝ v.val w.val) angular =
      ENNReal.ofReal (1/2) • volume.restrict (Ioc (-1:ℝ) 1) := by
  let e := EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  let U := (ℝ ∙ (v.val - e))ᗮ.reflection
  have he : U v.val = e := Submodule.reflection_sub (by simp [e,EuclideanSpace.single])
  have hg : (fun w : Direction => inner ℝ v.val w.val) =
      (fun w : Direction => w.val 0) ∘ spin U := by
    funext w
    rw [← U.inner_map_map,he]
    simp [e,spin,EuclideanSpace.inner_single_left]
  rw [hg,← Measure.map_map (by fun_prop) (spin_preserving U).measurable,
    (spin_preserving U).map_eq,vertical_law]

theorem scattering_integral {q : ℝ} (hq : 2 < q) (v : Direction) :
    Integrable (scattering q v) angular ∧ (∫ w, scattering q v w ∂angular) = 4/(q-2) :=
  projected_power (projection_law v) hq

theorem scattering_vector {q : ℝ} (hq : 2 < q) (v : Direction) :
    (∫ w, scattering q v w * w.val 0 ∂angular) = 4/(q-1)*v.val 0 := by
  let U := (ℝ ∙ v.val).reflection
  have h := scattering_vel_int (scattering_integral hq v).1
  have hh := scattering_integral (by linarith : 2 < q+1) v
  have hf : (fun w => scattering q v (spin U w) * (spin U w).val 0) =
      fun w => scattering (q+1) v w * (2*v.val 0) - scattering q v w * w.val 0 := by
    funext w
    obtain ⟨hi,hv⟩ := spin_about v w
    have ha : scattering q v (spin U w) = scattering q v w := by
      simp only [scattering,U,hi]
    rw [ha,hv,← scattering_raise]
    ring
  have he := spin_integral U h
  dsimp only at he
  rw [hf,integral_sub (hh.1.mul_const _) h,integral_mul_const,hh.2,
    show q+1-2=q-1 by ring] at he
  linarith

end
end Column.Slab
