-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BoundedSequence
public import Column.ScaledCollision

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {F G : ℕ → V → ℝ} {D E X Y : V → ℝ} {r C : ℝ} {v : V} {N : ℕ}

theorem Samples.mono {P Q : V → Prop} (h : Samples P v) (h' : ∀ w, P w → Q w) :
    Samples Q v :=
  ⟨h' v h.atPoint,h.partner.mono h',h.both.mono fun _ hp => ⟨h' _ hp.1,h' _ hp.2⟩⟩

structure ControlledAt (D : V → ℝ) (r C : ℝ) (v : V) : Prop where
  meas : Measurable D
  bound : Samples (fun w => |D w| ≤ C * shellWeight r w) v

structure ControlledLimit (F : ℕ → V → ℝ) (D : V → ℝ) (r C : ℝ) (N : ℕ) (v : V) : Prop where
  meas : ∀ n, Measurable (F n)
  limit_meas : Measurable D
  bounds : Samples (controlled F D r C N) v

theorem ControlledLimit.at_index (h : ControlledLimit F D r C N v) {n : ℕ} (hn : N ≤ n) :
    ControlledAt (F n) r C v := ⟨h.meas n,h.bounds.mono fun _ hw => hw.2 n hn⟩

theorem ControlledLimit.at_limit (h : ControlledLimit F D r C N v) :
    ControlledAt D r C v := by
  refine ⟨h.limit_meas,h.bounds.mono fun w hw => ?_⟩
  exact le_of_tendsto hw.1.abs (eventually_atTop.mpr ⟨N,hw.2⟩)

def cost (r C : ℝ) (v : V) :=
  (1+‖v‖)*C^2 * ∫ w, momentOne (shellWeight r) w

theorem mixed_at_meas (hx : Measurable X) (hy : Measurable Y) (v : V) :
    Measurable (mixed X Y v) := by
  unfold mixed
  fun_prop

private theorem moment_cost (hr : 4 < r) (C : ℝ) (v : V) :
    (∫ z : Pair, (1+‖v‖)*C^2 * momentOne (shellWeight r) z.1 ∂pairs) = cost r C v := by
  rw [integral_const_mul,(shell_integrable hr).2.2]; rfl

theorem ControlledAt.gain_bound (hX : ControlledAt X r C v) (hY : ControlledAt Y r C v)
    (hr : 4 < r) (hC : 0 ≤ C) :
    Integrable (mixed X Y v) pairs ∧ |∫ z, mixed X Y v z ∂pairs| ≤ cost r C v := by
  have hdom := (shell_integrable hr).2.1.const_mul ((1+‖v‖)*C^2)
  have hm : Measurable (mixed X Y v) :=
    mixed_at_meas hX.meas hY.meas v
  have hb : ∀ᵐ z ∂pairs, ‖mixed X Y v z‖ ≤
      (1+‖v‖)*C^2 * momentOne (shellWeight r) z.1 := by
    filter_upwards [hX.bound.both,hY.bound.both] with z hz hz'
    rw [Real.norm_eq_abs]
    exact mixed_bound hr hC hz.1 hz'.2
  have hi := hdom.mono' hm.aestronglyMeasurable hb
  refine ⟨hi,?_⟩
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono_ae hi.norm hdom hb).trans_eq (moment_cost hr C v)

theorem ControlledAt.loss_bound (hX : ControlledAt X r C v) (hY : ControlledAt Y r C v)
    (hr : 4 < r) (hC : 0 ≤ C) :
    Integrable (fun w => ‖v-w‖ * Y w) ∧ |X v * frequency Y v| ≤ cost r C v := by
  have hdom := (shell_integrable hr).1.const_mul ((1+‖v‖)*C)
  have hm : Measurable (fun w => ‖v-w‖ * Y w) :=
    (measurable_const.sub measurable_id).norm.mul hY.meas
  have hb : ∀ᵐ w : V, ‖‖v-w‖ * Y w‖ ≤ (1+‖v‖)*C * momentOne (shellWeight r) w := by
    filter_upwards [hY.bound.partner] with w hw
    rw [Real.norm_eq_abs]
    exact rate_bound hC hw
  have hi := hdom.mono' hm.aestronglyMeasurable hb
  have hle : |X v| ≤ C := by
    apply hX.bound.atPoint.trans
    apply mul_le_of_le_one_right hC
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)
  refine ⟨hi,?_⟩
  rw [abs_mul,frequency,← Real.norm_eq_abs (∫ w, _)]
  have h := (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm hdom hb)
  rw [integral_const_mul] at h
  exact (mul_le_mul hle h (norm_nonneg _) hC).trans_eq (by unfold cost; ring)

theorem ControlledAt.part_bound (hX : ControlledAt X r C v) (hY : ControlledAt Y r C v)
    (hr : 4 < r) (hC : 0 ≤ C) : |part X Y v| ≤ 2 * cost r C v := by
  unfold part
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add (hX.gain_bound hY hr hC).2 (hX.loss_bound hY hr hC).2

theorem ControlledAt.finite (hX : ControlledAt X r C v) (hY : ControlledAt Y r C v)
    (hr : 4 < r) (hC : 0 ≤ C) : FiniteTerms X Y v :=
  ⟨(hX.gain_bound hY hr hC).1,(hY.gain_bound hX hr hC).1,(hX.loss_bound hY hr hC).1⟩

end
end Column.Ancient
