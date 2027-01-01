-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Boundary

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def changePsi (E : ℝ) (v : V) :=
  -2*v 0 + E*(exp (v 0)/(1+exp (v 0))^2)

def slope (E L r : ℝ) (v : V) :=
  changePsi E v - (L+v 0/r)*psi E v

def multiplier (E L r t : ℝ) (z : Point) :=
  damping L r t z.1 * psi E z.2

theorem bias_deriv (a u : ℝ) :
    HasDerivAt (fun s => wallBias (a-s))
      (exp (a-u)/(1+exp (a-u))^2) u := by
  have h := (((hasDerivAt_id' u).const_sub a).exp.const_add 1).inv
    (by positivity : 1+exp (a-u) ≠ 0)
  exact h.congr_deriv (by ring)

theorem psi_deriv (a y z E u : ℝ) :
    HasDerivAt (fun s => psi E (vel a y z s)) (changePsi E (vel a y z u)) u := by
  have h₁ : (fun s => psi E (vel a y z s)) =
      fun s => 1+((a-s)^2+y^2+z^2)+E*wallBias (a-s) := by
    funext s
    rw [psi_eq,uqA,vel_sq]
    rfl
  rw [h₁]
  have h₂ := (((((hasDerivAt_id' u).const_sub a).pow 2).add_const (y^2)).add_const (z^2)).const_add 1
  apply (h₂.add ((bias_deriv a u).const_mul E)).congr_deriv
  simp only [changePsi,vel,PiLp.toLp_apply,Matrix.cons_val_zero]
  ring

theorem damping_deriv (a d L r u : ℝ) :
    HasDerivAt (fun s => damping L r (d+s) (height 1 a s))
      (damping L r (d+u) (height 1 a u)*(-(L+(a-u)/r))) u := by
  have h := hasDerivAt_id' u
  have h₁ : HasDerivAt (height 1 a) (a-u) u := by
    unfold height
    apply ((h.mul (h.const_sub (2*a))).div_const (2*1)).congr_deriv
    ring
  have h₂ := (((h.const_add d).const_mul (-L)).sub (h₁.div_const r)).exp
  exact h₂.congr_deriv (by simp only [damping, Pi.sub_apply]; ring)

theorem test_deriv (E L r d : ℝ) (q : Ray) (u : ℝ) :
    HasDerivAt (fun s => multiplier E L r (d+s) (point q s))
      (damping L r (d+u) (point q u).1 * slope E L r (point q u).2) u := by
  apply ((damping_deriv q.1 d L r u).mul (psi_deriv q.1 q.2.1 q.2.2 E u)).congr_deriv
  unfold slope point
  dsimp only
  rw [show vel q.1 q.2.1 q.2.2 u 0 = q.1-u from rfl]
  ring

@[fun_prop] theorem change_meas (E : ℝ) : Measurable (changePsi E) := by
  unfold changePsi
  fun_prop

@[fun_prop] theorem slope_meas (E L r : ℝ) : Measurable (slope E L r) := by
  unfold slope
  fun_prop

theorem test_ac (E L r d : ℝ) (q : Ray) (l h : ℝ) :
    AbsolutelyContinuousOnInterval (fun u => multiplier E L r (d+u) (point q u)) l h := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  have he (u : ℝ) : multiplier E L r (d+u) (point q u) =
      exp (-L*(d+u)-height 1 q.1 u/r) *
      (1+((q.1-u)^2+q.2.1^2+q.2.2^2)+E*(1+exp (q.1-u))⁻¹) := by
    simp only [multiplier,damping,point,psi_eq,uqA,vel_sq,wallBias]
    rfl
  simp_rw [he]
  apply ContDiff.contDiffOn
  unfold height
  fun_prop (disch := intros; positivity)

theorem change_bound {E : ℝ} (hE : 0 ≤ E) (v : V) :
    |changePsi E v| ≤ (2+E)*uqA v := by
  have h : exp (v 0)/(1+exp (v 0))^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (v 0),sq_nonneg (exp (v 0))]
  unfold changePsi
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (by positivity : 0 ≤ E*(exp (v 0)/(1+exp (v 0))^2))]
  nlinarith [uq_first v,uq_norm_le v,mul_le_mul_of_nonneg_left h hE,uq_one v]

theorem slope_bound {E L r : ℝ} (hE : 0 ≤ E) (hL : 0 ≤ L) (hr : 1 ≤ r) (v : V) :
    |slope E L r v| ≤ ((2+E)+(L+1)*(1+E)) * (1+‖v‖)^3 := by
  have hr' : 0 < r := by linarith
  have h : |L+v 0/r| ≤ (L+1)*(1+‖v‖) := by
    apply le_trans (abs_add_le _ _)
    rw [abs_of_nonneg hL,abs_div,abs_of_pos hr']
    nlinarith [div_le_self (abs_nonneg (v 0)) hr,uq_first v,norm_nonneg v]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (psi_pos hE v)]
  have h₂ := (change_bound hE v).trans (mul_le_mul_of_nonneg_left (uq_A_three v) (by positivity))
  have h₃ := (psi_bounds hE v).2.trans (mul_le_mul_of_nonneg_left (uq_A_le v) (by positivity))
  refine (add_le_add h₂ (mul_le_mul h h₃ (psi_pos hE v).le (by positivity))).trans ?_
  exact le_of_eq (by ring)

end
end Column.Stability
