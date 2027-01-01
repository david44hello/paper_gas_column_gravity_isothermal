-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SignedPairs
public import Column.ShapePower

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem decay_moment {D : V → ℝ} {q C : ℝ} (hq : 4 < q) (_hc : 0 ≤ C)
    (hm : Measurable D)
    (hd : ∀ᵐ v : V, |D v| ≤ C * (1+‖v‖^2)^(-q/2)) :
    Integrable (momentOne D) ∧
      (∫ v, momentOne D v) ≤ 2*C * ∫ v : V, (1+‖v‖^2)^(-(q-1)/2) := by
  have hdim : (Module.finrank ℝ V : ℝ) < q - 1 := by
    simpa [V] using (show (3 : ℝ) < q - 1 by linarith)
  have hk : Integrable (fun v : V => (1+‖v‖^2)^(-(q-1)/2)) := by
    simpa only [neg_div] using
      (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V)) hdim)
  have hmajor : Integrable (fun v : V => 2*C * (1+‖v‖^2)^(-(q-1)/2)) :=
    hk.const_mul (2*C)
  have hbound : ∀ᵐ v : V,
      momentOne D v ≤ 2*C * (1+‖v‖^2)^(-(q-1)/2) := by
    filter_upwards [hd] with v hv
    have hp : 0 < 1 + ‖v‖^2 := by positivity
    have hs : 1 + ‖v‖ ≤ 2 * Real.sqrt (1 + ‖v‖^2) := by
      rw [← uq_ang v, two_mul]
      exact add_le_add (one_le_ang v) (norm_le_ang v)
    calc
      momentOne D v ≤
          (2 * Real.sqrt (1 + ‖v‖^2)) * (C * (1+‖v‖^2)^(-q/2)) :=
        mul_le_mul hs hv (abs_nonneg _) (by positivity)
      _ = 2*C * (Real.sqrt (1+‖v‖^2) * (1+‖v‖^2)^(-q/2)) := by ring
      _ = 2*C * (1+‖v‖^2)^(-(q-1)/2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp,
          show (1 : ℝ)/2 + -q/2 = -(q-1)/2 by ring]
  have hmeas : Measurable (momentOne D) := by
    unfold momentOne
    fun_prop
  have hi : Integrable (momentOne D) := by
    refine hmajor.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hbound] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (momentOne_nonneg D v)]
    exact hv
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hi hmajor hbound

end
end Column.Ancient
