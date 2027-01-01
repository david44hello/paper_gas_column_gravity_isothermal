-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FreeIntegral
public import Column.DirectionalL1

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem phase_shift (x z : Site) {w : Direction} (hw : w.val 0 ≠ 0) (s : ℝ) :
    phase x (w,s+(x.1.val-z.1.val)/w.val 0) = phase z (w,s) := by
  simp only [phase]
  split
  next h => rw [abs_of_pos h]; field_simp; ring
  next h => rw [abs_of_nonpos (le_of_not_gt h)]; field_simp; ring

theorem leg_shift (α m : ℝ) (F : Site → ℂ) (x z : Site) {w : Direction}
    (hw : w.val 0 ≠ 0) (s : ℝ) :
    let d := (x.1.val-z.1.val)/w.val 0
    leg α m F x w (s+d) = (exp (-m*d) : ℂ) * leg α m F z w s := by
  intro d
  have hp : phase x (w,s+d) = phase z (w,s) := phase_shift x z hw s
  have hc : contacts x (w,s+d) = contacts z (w,s) := by simp only [contacts,hp]
  have hf : folded x (w,s+d) = folded z (w,s) := by simp only [folded,hp,hc]
  have he : previous x (w,s+d) = previous z (w,s) := by simp only [previous,hf,ite_eq_right hw]
  simp only [leg,flightWeight,he,hc,mul_add,exp_add,Complex.ofReal_mul]
  ring

theorem height_factor_bounds {m : ℝ} (hm : 0 < m) (d : ℝ) (w : Direction) :
    1-exp (-m*(|d|/|w.val 0|)) ∈ Icc (0:ℝ) 1 := by
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le)
      (div_nonneg (abs_nonneg _) (abs_nonneg _)))),sub_le_self _ (exp_pos _).le⟩

theorem height_factor_meas (m d : ℝ) :
    Measurable (fun w : Direction => 1-exp (-m*(|d|/|w.val 0|))) := by
  have hm : Measurable (fun w : Direction => |w.val 0|) := by
    exact (show Continuous (fun w : Direction => |w.val 0|) by fun_prop).measurable
  exact measurable_const.sub (measurable_const.mul (measurable_const.div hm)).exp

variable {α m q C : ℝ} {F : Site → ℂ}

theorem Source.angle_bound (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) (x : Site) (u v : Direction) :
    ‖(∫ w, (scattering q u w : ℂ) * along α m F x w ∂angular) -
      ∫ w, (scattering q v w : ℂ) * along α m F x w ∂angular‖ ≤
    (∫ w, |scattering q u w - scattering q v w| ∂angular) * (C/m) := by
  rw [← integral_sub (h.int_outer ha hm hq x u) (h.int_outer ha hm hq x v),← integral_mul_const]
  have hi : Integrable (fun w => |scattering q u w - scattering q v w|) angular :=
    ((scattering_integral hq u).1.sub (scattering_integral hq v).1).abs
  apply norm_integral_le_of_norm_le (hi.mul_const (C/m))
  filter_upwards with w
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.norm_along ha hm _ _) (abs_nonneg _)

end
end Column.Slab
