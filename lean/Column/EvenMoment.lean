-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightWeight

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma even_power_pair (t : ℝ) :
    (if 0 < t then 8 * t^((5 : ℝ)-3) else 0) +
      (if 0 < -t then 8 * (-t)^((5 : ℝ)-3) else 0) = 8 * t^2 := by
  simp only [show (5 : ℝ) - 3 = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, neg_sq]
  rcases lt_trichotomy t 0 with h | h | h
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left (neg_pos.mpr h), zero_add]
  · simp [h]
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr (neg_nonpos.mpr h.le)), add_zero]

theorem even_moment (v : Direction) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ 1) (he : ∀ z, f (-z) = f z) :
    (∫ w, scattering 5 v w * f (w.val 0) ∂angular) =
      4*(∫ w : Direction, (inner ℝ v.val w.val)^2 * f (w.val 0) ∂angular) := by
  let U : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ
  let g : Direction → ℝ := fun w => scattering 5 v w * f (w.val 0)
  have hz : Continuous (fun w : Direction => w.val 0) := by
    fun_prop
  have hInt (u : Direction) :
      Integrable (fun w : Direction => scattering 5 u w * f (w.val 0)) angular := by
    have hs := (scattering_integral (q := 5) (by norm_num) u).1
    refine hs.mono ?_ ?_
    · exact ((measurable_scattering 5 u).mul
        (hf.comp hz.measurable)).aestronglyMeasurable
    · filter_upwards with w
      change ‖scattering 5 u w * f (w.val 0)‖ ≤ ‖scattering 5 u w‖
      simp only [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb _)
  have hi : Integrable g angular := hInt v
  have hi' : Integrable (fun w => g (spin U w)) angular := by
    have hcomp : (fun w : Direction => g (spin U w)) =
        (fun w : Direction => scattering 5 (spin U v) w * f (w.val 0)) := by
      funext w
      have hw : (spin U w).val = -w.val := rfl
      have hv : (spin U v).val = -v.val := rfl
      have hw₀ : (spin U w).val 0 = -(w.val 0) := rfl
      dsimp only [g]
      rw [hw₀, he]
      simp only [scattering, hw, hv, inner_neg_right, inner_neg_left]
    rw [hcomp]
    exact hInt (spin U v)
  have hpair (w : Direction) :
      scattering 5 v w + scattering 5 v (spin U w) =
        8 * (inner ℝ v.val w.val)^2 := by
    have hw : (spin U w).val = -w.val := rfl
    simp only [scattering, hw, inner_neg_right]
    exact even_power_pair _
  have hsum :
      (∫ w, g w ∂angular) + (∫ w, g w ∂angular) =
        8 * (∫ w : Direction, (inner ℝ v.val w.val)^2 * f (w.val 0) ∂angular) := by
    calc
      _ = (∫ w, g w ∂angular) + (∫ w, g (spin U w) ∂angular) := by
        rw [spin_integral U hi]
      _ = ∫ w, g w + g (spin U w) ∂angular := (integral_add hi hi').symm
      _ = ∫ w : Direction, 8 * ((inner ℝ v.val w.val)^2 * f (w.val 0)) ∂angular := by
        apply integral_congr_ae
        filter_upwards with w
        have hw : (spin U w).val 0 = -(w.val 0) := rfl
        dsimp only [g]
        rw [hw, he, ← add_mul, hpair, mul_assoc]
      _ = _ := by rw [integral_const_mul]
  change (∫ w, g w ∂angular) = _
  linarith only [hsum]

end
end Column.Slab
