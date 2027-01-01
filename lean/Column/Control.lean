-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Height

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def action (E : ℝ) (k l : V → ℝ) (v : V) :=
  psi E v * (uqSign (k v - l v) * (Q k v - Q l v))

def drift (E L r : ℝ) (k l : V → ℝ) (v : V) :=
  slope E L r v * |k v-l v|

def massTest (E : ℝ) (k l : V → ℝ) (v : V) :=
  psi E v * |k v-l v|

def growth (E p P : ℝ) := 2 + E + uqK E p P
def boundSlope (E L : ℝ) := (2+E)+(L+1)*(1+E)
def boundForce (E L p P : ℝ) :=
  (1+E)*(4*uqM p P^2)+boundSlope E L*(2*uqM p P)

variable {k l : V → ℝ} {p P x E L r : ℝ}

theorem growth_pos (hE : 0 ≤ E) (p P : ℝ) : 0 < growth E p P := by
  unfold growth
  linarith [uqK_nonneg hE p P]

theorem ms_control (hk : Fiber k p P x) (hl : Fiber l p P x)
    (hp : 6 < p) (hx : 0 < x) (hE : 0 ≤ E) :
    Integrable (massTest E k l) ∧
    (∫ v, ‖massTest E k l v‖) ≤ (1+E)*(2*uqM p P) := by
  obtain ⟨hi,hh,_⟩ := joint_est hk hl hp hx
  have h₁ := hi.const_mul (1+E)
  have h₂ (v : V) : ‖massTest E k l v‖ ≤ (1+E) * joint k l v := by
    rw [massTest,Real.norm_of_nonneg (mul_nonneg (psi_pos hE _).le (abs_nonneg _))]
    refine (mul_le_mul_of_nonneg_right (psi_bounds hE v).2 (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (basic_bound hk hl v) (by positivity)
  have h₃ : Integrable (massTest E k l) := by
    refine h₁.mono' ?_ (Eventually.of_forall h₂)
    have := hk.meas
    have := hl.meas
    unfold massTest
    fun_prop
  refine ⟨h₃,(integral_mono h₃.norm h₁ h₂).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem action_int (hk : Fiber k p P x) (hl : Fiber l p P x)
    (hp : 6 < p) (hx : 0 < x) (hE : 0 ≤ E) :
    Integrable (action E k l) ∧
    (∫ v, ‖action E k l v‖) ≤ (1+E)*(4*uqM p P^2) := by
  obtain ⟨hk₁,hk₂⟩ := abs_production hp hk.meas hk.pos (hk.bracket hp hx)
  obtain ⟨hl₁,hl₂⟩ := abs_production hp hl.meas hl.pos (hl.bracket hp hx)
  let R (v : V) := uqA v* |Q k v|+uqA v* |Q l v|
  have hi : Integrable R := hk₁.add hl₁
  have hi' := hi.const_mul (1+E)
  have h (v : V) : ‖action E k l v‖ ≤ (1+E)*R v := by
    rw [Real.norm_eq_abs,action,abs_mul,abs_mul,uqSign_abs,one_mul,
      abs_of_pos (psi_pos hE _)]
    unfold R
    rw [← mul_add,← mul_assoc]
    exact mul_le_mul (psi_bounds hE v).2 (abs_sub _ _) (abs_nonneg _)
      (mul_nonneg (by positivity) (uq_pos _).le)
  have hm (u : V → ℝ) (hu : Measurable u) : Measurable (Q u) :=
    production_meas (k := fun _ : V => u) (hu.comp measurable_snd) measurable_id
  have ha : Integrable (action E k l) := by
    refine hi'.mono' ?_ (Eventually.of_forall h)
    exact ((psi_meas E).mul ((uqSign_meas.comp (hk.meas.sub hl.meas)).mul
      ((hm k hk.meas).sub (hm l hl.meas)))).aestronglyMeasurable
  refine ⟨ha,(integral_mono ha.norm hi' h).trans ?_⟩
  unfold R
  rw [integral_const_mul,integral_add hk₁ hl₁]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem drift_int (hk : Fiber k p P x) (hl : Fiber l p P x)
    (hp : 6 < p) (hx : 0 < x) (hE : 0 ≤ E) (hL : 0 ≤ L) (hr : 1 ≤ r) :
    Integrable (drift E L r k l) ∧
    (∫ v, ‖drift E L r k l v‖) ≤ boundSlope E L*(2*uqM p P) := by
  obtain ⟨hi,hh,_⟩ := joint_est hk hl hp hx
  have h₁ := hi.const_mul (boundSlope E L)
  have hC : 0 ≤ boundSlope E L := by unfold boundSlope; positivity
  have h₂ (v : V) : ‖drift E L r k l v‖ ≤ boundSlope E L * joint k l v := by
    rw [Real.norm_eq_abs,drift,abs_mul,abs_abs]
    refine (mul_le_mul_of_nonneg_right (slope_bound hE hL hr v) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (joint_bound hk hl v) hC
  have h₃ : Integrable (drift E L r k l) :=
    h₁.mono' (((slope_meas E L r).mul (continuous_abs.measurable.comp
      (hk.meas.sub hl.meas))).aestronglyMeasurable) (Eventually.of_forall h₂)
  refine ⟨h₃,(integral_mono h₃.norm h₁ h₂).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh hC

theorem force_int (hk : Fiber k p P x) (hl : Fiber l p P x)
    (hp : 6 < p) (hx : 0 < x) (hE : 0 ≤ E) (hL : 0 ≤ L) (hr : 1 ≤ r) :
    Integrable (fun v => action E k l v + drift E L r k l v) ∧
    (∫ v, ‖action E k l v + drift E L r k l v‖) ≤ boundForce E L p P := by
  obtain ⟨ha,ha'⟩ := action_int hk hl hp hx hE
  obtain ⟨hd,hd'⟩ := drift_int hk hl hp hx hE hL hr
  have h : Integrable (fun v => action E k l v + drift E L r k l v) := ha.add hd
  have h' : Integrable (fun v => ‖action E k l v‖ + ‖drift E L r k l v‖) :=
    ha.norm.add hd.norm
  refine ⟨h,(integral_mono h.norm h' (fun v => norm_add_le _ _)).trans ?_⟩
  rw [integral_add ha.norm hd.norm]
  exact add_le_add ha' hd'

end
end Column.Stability
