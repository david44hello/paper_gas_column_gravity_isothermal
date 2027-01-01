-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PairWeight
public import Column.Equilibrium

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def shellWeight (q : ℝ) (w : V) : ℝ := (1+‖w‖^2)^(-q/2)

private theorem shellWeight_nonneg (q : ℝ) (w : V) :
    0 ≤ shellWeight q w := by
  unfold shellWeight
  positivity

private theorem gain_speed_le (v w : V) :
    ‖v-w‖ ≤ (1+‖v‖) * (1+‖w‖) := by
  refine (norm_sub_le v w).trans ?_
  linarith only [mul_nonneg (norm_nonneg v) (norm_nonneg w)]

private theorem post_shell_le {q : ℝ} (hq : 4 < q) (v w : V) (σ : Direction) :
    shellWeight q (vPost v w σ.val) * shellWeight q (wPost v w σ.val) ≤
      shellWeight q w := by
  have hprod : 1 + ‖w‖^2 ≤
      (1 + ‖vPost v w σ.val‖^2) * (1 + ‖wPost v w σ.val‖^2) := by
    linarith only [norm_sq_vPost_add_wPost v w σ, sq_nonneg ‖v‖,
      mul_nonneg (sq_nonneg ‖vPost v w σ.val‖) (sq_nonneg ‖wPost v w σ.val‖)]
  have hx : 0 ≤ 1 + ‖vPost v w σ.val‖^2 := by positivity
  have hy : 0 ≤ 1 + ‖wPost v w σ.val‖^2 := by positivity
  have hw : 0 < 1 + ‖w‖^2 := by positivity
  have hpow := Real.rpow_le_rpow hw.le hprod (show 0 ≤ q / 2 by linarith)
  unfold shellWeight
  rw [← Real.mul_rpow hx hy, show -q / 2 = -(q / 2) by ring,
    Real.rpow_neg (mul_nonneg hx hy), Real.rpow_neg hw.le]
  simpa only [one_div] using
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hw (q / 2)) hpow

theorem mixed_bound {F D : V → ℝ} {C q : ℝ} (hq : 4 < q) (hC : 0 ≤ C)
    {v : V} {z : Pair}
    (hf : |F (vPost v z.1 z.2.val)| ≤ C * shellWeight q (vPost v z.1 z.2.val))
    (hd : |D (wPost v z.1 z.2.val)| ≤ C * shellWeight q (wPost v z.1 z.2.val)) :
    |mixed F D v z| ≤ (1+‖v‖) * C^2 * momentOne (shellWeight q) z.1 := by
  let x := vPost v z.1 z.2.val
  let y := wPost v z.1 z.2.val
  change |‖v-z.1‖ * F x * D y| ≤ _
  rw [mul_assoc, abs_mul, abs_of_nonneg (norm_nonneg _), abs_mul]
  unfold momentOne
  rw [abs_of_nonneg (shellWeight_nonneg q z.1)]
  calc
    _ ≤ ((1+‖v‖) * (1+‖z.1‖)) *
        ((C * shellWeight q x) * (C * shellWeight q y)) := by
      exact mul_le_mul (gain_speed_le v z.1)
        (mul_le_mul hf hd (abs_nonneg _) (mul_nonneg hC (shellWeight_nonneg q x)))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    _ = (1+‖v‖) * C^2 *
        ((1+‖z.1‖) * (shellWeight q x * shellWeight q y)) := by ring
    _ ≤ (1+‖v‖) * C^2 * ((1+‖z.1‖) * shellWeight q z.1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact post_shell_le hq v z.1 z.2

theorem rate_bound {F : V → ℝ} {C q : ℝ} (hC : 0 ≤ C)
    {v w : V} (hf : |F w| ≤ C * shellWeight q w) :
    |‖v-w‖ * F w| ≤ (1+‖v‖) * C * momentOne (shellWeight q) w := by
  rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
  unfold momentOne
  rw [abs_of_nonneg (shellWeight_nonneg q w)]
  calc
    _ ≤ ‖v-w‖ * (C * shellWeight q w) :=
      mul_le_mul_of_nonneg_left hf (norm_nonneg _)
    _ ≤ ((1+‖v‖) * (1+‖w‖)) * (C * shellWeight q w) :=
      mul_le_mul_of_nonneg_right (gain_speed_le v w)
        (mul_nonneg hC (shellWeight_nonneg q w))
    _ = (1+‖v‖) * C * ((1+‖w‖) * shellWeight q w) := by ring

theorem shell_integrable {q : ℝ} (hq : 4 < q) :
    Integrable (momentOne (shellWeight q)) ∧
    Integrable (fun z : Pair => momentOne (shellWeight q) z.1) pairs ∧
    (∫ z : Pair, momentOne (shellWeight q) z.1 ∂pairs) =
      ∫ w, momentOne (shellWeight q) w := by
  have hm : Measurable (shellWeight q) := by
    unfold shellWeight
    fun_prop
  have hi : Integrable (momentOne (shellWeight q)) := by
    refine (decay_moment (C := 1) hq zero_le_one hm ?_).1
    filter_upwards with w
    change |shellWeight q w| ≤ 1 * shellWeight q w
    exact le_of_eq (by rw [abs_of_nonneg (shellWeight_nonneg q w), one_mul])
  let : IsProbabilityMeasure angular := angular_prob
  have hc : Integrable (fun _ : Direction => (1 : ℝ)) angular :=
    integrable_const 1
  have hp : Integrable (fun z : Pair => momentOne (shellWeight q) z.1)
      ((volume : Measure V).prod angular) := by
    simpa only [mul_one] using hi.mul_prod hc
  refine ⟨hi, hp, ?_⟩
  unfold pairs
  rw [integral_prod _ hp]
  simp [integral_const]

end
end Column.Ancient
