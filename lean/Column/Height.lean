-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Evolution

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def cube (k : V → ℝ) (v : V) := (1+‖v‖)^3 * k v

structure Fiber (k : V → ℝ) (p P x : ℝ) : Prop where
  meas : Measurable k
  pos : ∀ v, 0 ≤ k v
  bound : ∀ᵐ v : V, (1+2*x+‖v‖^2)^(p/2) * k v ≤ P

variable {f g : Gas} {T α p P x t : ℝ} {k l : V → ℝ}

theorem OnInterval.fiber (hf : OnInterval T α p P f) (ht : t ∈ Icc (0:ℝ) T) :
    ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), Fiber (f t x) p P x := by
  filter_upwards [ae_restrict_of_ae (hf.bound t ht),ae_restrict_mem measurableSet_Ioi]
    with x hx hx'
  refine ⟨hf.at_slice _ _,hf.nonneg _ _,?_⟩
  filter_upwards [hx hx'] with v hv
  rwa [show 1+2*energy 1 x v=1+2*x+‖v‖^2 by unfold energy;ring] at hv

theorem Fiber.bracket (h : Fiber k p P x) (hp : 6 < p) (hx : 0 < x) :
    ∀ᵐ v : V, ang v ^ p * k v ≤ P := by
  filter_upwards [h.bound] with v hv
  rw [uq_ang,sqrt_eq_rpow,← rpow_mul (by positivity),show (1:ℝ)/2*p=p/2 by ring]
  exact le_trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (by positivity) (by linarith) (by linarith : 0 ≤ p/2)) (h.pos v)) hv

def lowPower (p : ℝ) := (6+p)/2
def remainder (p : ℝ) := (p-6)/4
def tail (p x : ℝ) := (1+2*x)^(-remainder p)

theorem remainder_pos (hp : 6 < p) : 0 < remainder p := by unfold remainder; linarith

theorem Fiber.decay (h : Fiber k p P x) (hp : 6 < p) (hx : 0 < x) :
    ∀ᵐ v : V, ang v ^ lowPower p * k v ≤ P * tail p x := by
  filter_upwards [h.bound] with v hv
  let X := 1+2*x
  let Y := X+‖v‖^2
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hA : ang v ^ lowPower p ≤ Y^(lowPower p/2) := by
    rw [uq_ang, sqrt_eq_rpow, ← rpow_mul (by positivity),
      show (1:ℝ)/2*lowPower p=lowPower p/2 by ring]
    exact rpow_le_rpow (by positivity) (by unfold Y X; linarith)
      (by unfold lowPower; linarith)
  have hB : X^remainder p ≤ Y^remainder p :=
    rpow_le_rpow hX.le (le_add_of_nonneg_right (sq_nonneg _)) (remainder_pos hp).le
  change _ ≤ P * X^(-remainder p)
  rw [rpow_neg hX.le, ← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_right_comm]
  have hC := mul_le_mul hA hB (by positivity) (by positivity)
  rw [← rpow_add hY,show lowPower p/2 + remainder p=p/2 by unfold lowPower remainder; ring] at hC
  exact (mul_le_mul_of_nonneg_right hC (h.pos v)).trans hv

theorem Fiber.cubic (h : Fiber k p P x) (hp : 6 < p) (hx : 0 < x) :
    Integrable (cube k) ∧ (∫ v, cube k v) ≤ uqM p P ∧
    (∫ v, cube k v) ≤ uqM (lowPower p) P * tail p x := by
  obtain ⟨hi,hh⟩ := uq_three hp h.meas h.pos (h.bracket hp hx)
  have hh' := (uq_three (show 6 < lowPower p by unfold lowPower; linarith)
    h.meas h.pos (h.decay hp hx)).2
  have ht : 0 ≤ tail p x := by unfold tail; positivity
  refine ⟨hi,hh,hh'.trans ?_⟩
  unfold uqM
  rw [abs_mul,abs_of_nonneg ht]
  exact le_of_eq (by ring)

def joint (k l : V → ℝ) (v : V) := cube k v + cube l v
def basic (k l : V → ℝ) (v : V) := uqA v * |k v - l v|

theorem joint_est (hk : Fiber k p P x) (hl : Fiber l p P x) (hp : 6 < p) (hx : 0 < x) :
    Integrable (joint k l) ∧ (∫ v, joint k l v) ≤ 2*uqM p P ∧
    (∫ v, joint k l v) ≤ 2*uqM (lowPower p) P * tail p x := by
  obtain ⟨hi,h₀,h₁⟩ := hk.cubic hp hx
  obtain ⟨hj,h₂,h₃⟩ := hl.cubic hp hx
  refine ⟨hi.add hj,?_⟩
  unfold joint
  rw [integral_add hi hj]
  constructor <;> linarith

theorem joint_pos (hk : Fiber k p P x) (hl : Fiber l p P x) (v : V) :
    0 ≤ joint k l v :=
  add_nonneg (mul_nonneg (by positivity) (hk.pos _)) (mul_nonneg (by positivity) (hl.pos _))

theorem joint_bound (hk : Fiber k p P x) (hl : Fiber l p P x) (v : V) :
    (1+‖v‖)^3* |k v-l v| ≤ joint k l v := by
  unfold joint cube
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (by rw [abs_of_nonneg (hk.pos _), abs_of_nonneg (hl.pos _)])) (by positivity)

theorem basic_bound (hk : Fiber k p P x) (hl : Fiber l p P x) (v : V) :
    basic k l v ≤ joint k l v :=
  (mul_le_mul_of_nonneg_right (uq_A_three v) (abs_nonneg _)).trans (joint_bound hk hl v)

theorem basic_int (hk : Fiber k p P x) (hl : Fiber l p P x) (hp : 6 < p) (hx : 0 < x) :
    Integrable (basic k l) := by
  refine (joint_est hk hl hp hx).1.mono' ?_ ?_
  · have := hk.meas
    have := hl.meas
    unfold basic uqA
    fun_prop
  · refine Eventually.of_forall fun v => ?_
    have hh : 0 ≤ basic k l v := mul_nonneg (uq_pos v).le (abs_nonneg _)
    rw [Real.norm_of_nonneg hh]
    exact basic_bound hk hl v

end
end Column.Stability
