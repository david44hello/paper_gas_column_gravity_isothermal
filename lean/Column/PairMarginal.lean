-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SignedPairs

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem before_marginal {M D : V → ℝ} {v : V}
    (hv : Integrable (fun p => before M D (v,p)) pairs) :
    (∫ p, before M D (v,p) ∂pairs) = M v * frequency D v := by
  have : IsProbabilityMeasure angular := angular_prob
  unfold pairs at hv ⊢
  rw [integral_prod _ hv, frequency, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  change (∫ _σ : Direction, ‖v - w‖ * (M v * D w) ∂angular) =
    M v * (‖v - w‖ * D w)
  rw [mul_left_comm (M v) ‖v - w‖ (D w)]
  simp [integral_const, Measure.real]

private theorem marginal_norm_bound {F : Triple → ℝ}
    (hF : Integrable F tripleMeasure) :
    (∫ v : V, ‖∫ p, F (v,p) ∂pairs‖) ≤
      ∫ q, ‖F q‖ ∂tripleMeasure := by
  have : IsProbabilityMeasure angular := angular_prob
  unfold tripleMeasure pairs at hF ⊢
  rw [integral_prod _ hF.norm]
  apply integral_mono hF.integral_prod_left.norm hF.norm.integral_prod_left
  intro v
  exact norm_integral_le_integral_norm _

theorem part_bound {M D : V → ℝ}
    (h₁ : Integrable (before M D) tripleMeasure)
    (h₂ : Integrable (after M D) tripleMeasure)
    (h₃ : (∫ p, after M D p ∂tripleMeasure) = (∫ p, before M D p ∂tripleMeasure))
    (h₄ : (∫ p, ‖after M D p‖ ∂tripleMeasure) = ∫ p, ‖before M D p‖ ∂tripleMeasure) :
    Integrable (part M D) ∧ (∫ v, part M D v) = 0 ∧
    (∫ v, ‖part M D v‖) ≤ 2 * ∫ p, ‖before M D p‖ ∂tripleMeasure := by
  have : IsProbabilityMeasure angular := angular_prob
  let A := fun v : V => ∫ p, after M D (v,p) ∂pairs
  let B := fun v : V => ∫ p, before M D (v,p) ∂pairs
  have hAn : (∫ v, ‖A v‖) ≤ ∫ p, ‖after M D p‖ ∂tripleMeasure :=
    marginal_norm_bound h₂
  have hBn : (∫ v, ‖B v‖) ≤ ∫ p, ‖before M D p‖ ∂tripleMeasure :=
    marginal_norm_bound h₁
  unfold tripleMeasure pairs at h₁ h₂ h₃
  have hA : Integrable A := h₂.integral_prod_left
  have hB : Integrable B := h₁.integral_prod_left
  have heq : part M D =ᵐ[volume] (fun v => A v - B v) := by
    filter_upwards [h₁.prod_right_ae] with v hv
    change A v - M v * frequency D v = A v - B v
    exact congrArg (fun r => A v - r)
      (before_marginal (M := M) (D := D) (v := v) hv).symm
  have hp : Integrable (part M D) := (hA.sub hB).congr heq.symm
  refine ⟨hp, ?_, ?_⟩
  · rw [integral_prod _ h₂, integral_prod _ h₁] at h₃
    rw [integral_congr_ae heq, integral_sub hA hB, sub_eq_zero]
    exact h₃
  · calc
      (∫ v, ‖part M D v‖) ≤ ∫ v, ‖A v‖ + ‖B v‖ := by
        apply integral_mono_ae hp.norm (hA.norm.add hB.norm)
        filter_upwards [heq] with v hv
        change ‖part M D v‖ ≤ ‖A v‖ + ‖B v‖
        rw [hv]
        exact norm_sub_le _ _
      _ = (∫ v, ‖A v‖) + (∫ v, ‖B v‖) := integral_add hA.norm hB.norm
      _ ≤ (∫ p, ‖after M D p‖ ∂tripleMeasure) +
          (∫ p, ‖before M D p‖ ∂tripleMeasure) := add_le_add hAn hBn
      _ = 2 * ∫ p, ‖before M D p‖ ∂tripleMeasure := by
        rw [h₄, two_mul]

end
end Column.Ancient
