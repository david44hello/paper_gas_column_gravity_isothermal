-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BulkAverage

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def flux (f : Direction → ℝ) : ℝ := ∫ v, v.val 0 * f v ∂angular

variable {f g : SlabField} {m n : ℝ}

theorem Regular.flux_int (h : Regular f) (x : ℝ) :
    Integrable (fun v => v.val 0 * f x v) angular := by
  refine (h.slice_int x).mono ((show Measurable (fun v : Direction => v.val 0) by fun_prop).mul
    (h.slice_meas x)).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_mul,Real.norm_eq_abs (v.val 0)]
  exact mul_le_of_le_one_left (norm_nonneg _) (vertical_le _)

theorem flux_difference (h : Regular f) :
    (∫ v, v.val 0 * (f 1 v-f 0 v) ∂angular) = flux (f 1)-flux (f 0) := by
  unfold flux
  simp_rw [mul_sub]
  exact integral_sub (h.flux_int 1) (h.flux_int 0)

theorem bulk_flux (h : Regular f) (k : Regular g)
    (hd : ∀ v : Direction, v.val 0 ≠ 0 →
      m * (∫ x in Ioc (0:ℝ) 1, g x v) = v.val 0 * (f 1 v-f 0 v)) :
    m * avg g = flux (f 1)-flux (f 0) := by
  rw [k.avg_angle,← integral_const_mul,← flux_difference h]
  apply integral_congr_ae
  exact ae_vertical.mono hd

theorem bulk_pair {u : SlabField} (h : Regular f) (k : Regular g) (hu : Regular u)
    (hd : ∀ v : Direction, v.val 0 ≠ 0 →
      m * (∫ x in Ioc (0:ℝ) 1, f x v) + n * (∫ x in Ioc (0:ℝ) 1, g x v) =
        v.val 0 * (u 1 v-u 0 v)) :
    m * avg f + n * avg g = flux (u 1)-flux (u 0) := by
  rw [h.avg_angle,k.avg_angle,← integral_const_mul,← integral_const_mul,← flux_difference hu,
    ← integral_add (h.angle_int.const_mul _) (k.angle_int.const_mul _)]
  apply integral_congr_ae
  exact ae_vertical.mono hd

theorem flux_flip_zero (h : Regular f) (x : ℝ)
    (he : ∀ v, f x (reflected v) = f x v) : flux (f x) = 0 := by
  have hs := integral_reflected (h.flux_int x)
  simp only [reflected_vertical,he,neg_mul,integral_neg] at hs
  unfold flux
  linarith

theorem flux_square (h : Regular f) (k : Regular g)
    (ht : ∀ v, f 1 (reflected v) = f 1 v)
    (hd : ∀ v : Direction, v.val 0 ≠ 0 →
      m*(∫ x in Ioc (0:ℝ) 1, g x v*f x v)+m*(∫ x in Ioc (0:ℝ) 1, f x v*g x v) =
      v.val 0 * (f 1 v*f 1 v - f 0 v*f 0 v)) :
    2*m*avg (f*g) = -flux ((f*f) 0) := by
  have he := bulk_pair (m := m) (n := m) (k.mul h) (h.mul k) (h.mul h) hd
  have hz := flux_flip_zero (h.mul h) 1 (by intro v; simp only [Pi.mul_apply,ht])
  rw [hz,mul_comm g f] at he
  linarith

end
end Column.Slab
