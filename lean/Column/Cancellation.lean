-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Control

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {k l : V → ℝ} {p P x E r : ℝ}

theorem vertical_error (hE : 0 ≤ E) (hr : 1 ≤ r) (v : V) :
    -(v 0/r) * psi E v ≤ (1+E)/r * (1+‖v‖)^3 := by
  have hv : -(v 0) ≤ 1+‖v‖ :=
    (neg_le_abs _).trans ((uq_first v).trans (le_add_of_nonneg_left zero_le_one))
  have hr' : 0 < r := by linarith
  have hw := (psi_bounds hE v).2.trans (mul_le_mul_of_nonneg_left (uq_A_le _) (by positivity))
  rw [← neg_div]
  exact (mul_le_mul (div_le_div_of_nonneg_right hv hr'.le) hw (psi_pos hE _).le
    (by positivity)).trans (le_of_eq (by ring))

theorem subtract_growth (hE : 0 ≤ E) (hr : 1 ≤ r) (p P : ℝ) (v : V) :
    slope E (growth E p P) r v ≤
      -uqK E p P * uqA v + (1+E)/r * (1+‖v‖)^3 := by
  have ht := (le_abs_self _).trans (change_bound hE v)
  have hA := mul_le_mul_of_nonneg_left (psi_bounds hE v).1 (growth_pos hE p P).le
  unfold slope
  have hv := vertical_error hE hr v
  unfold growth at *
  linarith only [hA,ht,hv]

theorem signed_control (hk : Fiber k p P x) (hl : Fiber l p P x)
    (hp : 6 < p) (hx : 0 < x) (hE : 0 ≤ E) (hr : 1 ≤ r) :
    (∫ v, action E k l v + drift E (growth E p P) r k l v) ≤
      (1+E)/r * (2*uqM (lowPower p) P * tail p x) := by
  have hr' : 0 < r := by linarith
  have hL := growth_pos hE p P
  have hC : 0 ≤ (1+E)/r := by positivity
  obtain ⟨hi,_,hi'⟩ := joint_est hk hl hp hx
  have hb := basic_int hk hl hp hx
  have ha := (action_int hk hl hp hx hE).1
  have hd := (drift_int hk hl hp hx hE hL.le hr).1
  have hc : (∫ v, action E k l v) ≤ uqK E p P * ∫ v, basic k l v :=
    uq_collision hp hE (x := 0) ⟨le_rfl,zero_le_one⟩ hk.meas hl.meas hk.pos hl.pos
      (hk.bracket hp hx) (hl.bracket hp hx) hb
  have hd' : (∫ v, drift E (growth E p P) r k l v) ≤
      -uqK E p P * (∫ v, basic k l v) + (1+E)/r * ∫ v, joint k l v := by
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (hb.const_mul _) (hi.const_mul _)]
    refine integral_mono hd ((hb.const_mul _).add (hi.const_mul _)) ?_
    intro v
    refine (mul_le_mul_of_nonneg_right (subtract_growth hE hr p P v) (abs_nonneg _)).trans ?_
    rw [add_mul,mul_assoc,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (joint_bound hk hl v) hC)
  rw [integral_add ha hd]
  linarith only [hc,hd',mul_le_mul_of_nonneg_left hi' hC]

theorem strip_bound {U : Point → ℝ} (hm : Measurable U)
    {A L r t : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (h : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      Integrable (fun v : V => U (x,v)) ∧
      (∫ v : V, ‖U (x,v)‖) ≤ damping L r t x * A) :
    Integrable U space ∧ (∫ z, ‖U z‖ ∂space) ≤ r*A := by
  have hr' : 0 < r := by linarith
  have hneg : -(1/r) < 0 := neg_lt_zero.mpr (by positivity)
  have hg := integrableOn_exp_mul_Ioi hneg 0
  have hmajor := hg.mul_const A
  let I (x : ℝ) := ∫ v : V, ‖U (x,v)‖
  have hle : I ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun x => exp (-(1/r)*x)*A := by
    filter_upwards [h] with x hx
    refine hx.2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hA)
    rw [neg_mul,neg_mul,one_div,← div_eq_inv_mul]
    linarith [mul_nonneg hL ht]
  have hI : IntegrableOn I (Ioi 0) := by
    refine hmajor.mono' (hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
    filter_upwards [hle] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ I x from integral_nonneg fun _ => norm_nonneg _)]
    exact hx
  have hi : Integrable U space :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨h.mono fun _ hx => hx.1,hI⟩
  refine ⟨hi,?_⟩
  unfold space at hi ⊢
  rw [integral_prod _ hi.norm]
  refine (integral_mono_ae hI hmajor hle).trans ?_
  rw [integral_mul_const,integral_exp_mul_Ioi hneg,mul_zero,exp_zero]
  exact le_of_eq (by field_simp)

end
end Column.Stability
