-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Units

@[expose] public section
namespace Column.Units
open MeasureTheory Filter Set Real Column.Versions
open scoped ENNReal Topology
noncomputable section

private lemma collision_norm_scale {b : ℝ} (hb : 0 < b) (v w : V) :
    ‖b • v - b • w‖ = b * ‖v - w‖ := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hb]

private lemma collision_integral_scale {b : ℝ} (hb : 0 < b) (C : ℝ)
    (F H : V → ℝ) (h : ∀ w : V, F w = (C / b) * H (b • w)) :
    (∫ w : V, F w) = (C / b^4) * ∫ w : V, H w := by
  have hdim : Module.finrank ℝ V = 3 := by simp [V]
  calc
    (∫ w : V, F w) = ∫ w : V, (C / b) * H (b • w) := by
      exact integral_congr_ae (Eventually.of_forall h)
    _ = (C / b^4) * ∫ w : V, H w := by
      rw [integral_const_mul,
        Measure.integral_comp_smul_of_nonneg volume H b (hR := hb.le),
        hdim, smul_eq_mul]
      field_simp

theorem gain_scale {b : ℝ} (hb : 0 < b) (A : ℝ) (k : V → ℝ) (v : V) :
    gain (velocity b A k) v = (A^2/b^4) * gain k (b • v) := by
  unfold gain
  apply collision_integral_scale hb (A^2)
  intro w
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun σ => ?_
  have hmid : b • ((1/2 : ℝ) • (v+w)) =
      (1/2 : ℝ) • (b • v + b • w) := by
    rw [smul_comm b (1/2 : ℝ) (v+w), smul_add b v w]
  have hoff : b • ((‖v-w‖/2) • σ.val) =
      (‖b • v - b • w‖/2) • σ.val := by
    rw [collision_norm_scale hb, smul_smul, mul_div_assoc]
  dsimp only [velocity]
  rw [smul_add b ((1/2 : ℝ) • (v+w)) ((‖v-w‖/2) • σ.val),
    smul_sub b ((1/2 : ℝ) • (v+w)) ((‖v-w‖/2) • σ.val),
    hmid, hoff, collision_norm_scale hb]
  field_simp

theorem freq_scale {b : ℝ} (hb : 0 < b) (A : ℝ) (k : V → ℝ) (v : V) :
    frequency (velocity b A k) v = (A/b^4) * frequency k (b • v) := by
  unfold frequency
  apply collision_integral_scale hb A
  intro w
  rw [velocity, collision_norm_scale hb]
  field_simp

end
end Column.Units
