-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ModulusLimit
public import Column.IntegralOperator

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def variation (m q C : ℝ) (x z : Site) : ℝ :=
  (∫ w, |scattering q z.2 w - scattering q x.2 w| ∂angular) * (C/m) +
  (∫ w, scattering q x.2 w * (1-exp (-m*(|z.1.val-x.1.val|/|w.val 0|))) ∂angular) * (2*C/m)

variable {α m q C : ℝ} {F : Site → ℂ}

theorem variation_limit (hm : 0 < m) (hq : 2 < q) (C : ℝ) (x : Site) :
    Tendsto (variation m q C x) (𝓝 x) (𝓝 0) := by
  have ht : Tendsto (fun z : Site => z.1.val-x.1.val) (𝓝 x) (𝓝 0) := by
    have he : Continuous (fun z : Site => z.1.val-x.1.val) := by fun_prop
    simpa only [sub_self] using he.tendsto x
  have ha := (scattering_L1 hq x.2).comp (continuous_snd.tendsto x)
  have hb := (height_modulus hm hq x.2).comp ht
  have he := (ha.mul_const (C/m)).add (hb.mul_const (2*C/m))
  rw [zero_mul,zero_mul,zero_add] at he
  exact he

theorem Source.var_bound (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) (x z : Site)
    (hs : ∀ w : Direction, w.val 0 ≠ 0 →
      ‖along α m F z w - along α m F x w‖ ≤ (1-exp (-m*(|z.1.val-x.1.val|/|w.val 0|)))*(2*C/m)) :
    ‖raw α m q F z - raw α m q F x‖ ≤ variation m q C x z := by
  rw [h.raw_eq ha hm hq,h.raw_eq ha hm hq,variation]
  let T := ∫ w, (scattering q x.2 w : ℂ) * along α m F z w ∂angular
  refine (norm_sub_le_norm_sub_add_norm_sub _ T _).trans
    (add_le_add (h.angle_bound ha hm hq z z.2 x.2) ?_)
  unfold T
  have hi := weighted_scattering (v := x.2) hq (height_factor_meas m (z.1.val-x.1.val))
    (height_factor_bounds hm _)
  rw [← integral_sub (h.int_outer ha hm hq _ _) (h.int_outer ha hm hq _ _),← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const (2*C/m))
  filter_upwards [ae_vertical] with w hw
  have hn := scattering_nonneg q x.2 w
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs w hw) hn

end
end Column.Slab
