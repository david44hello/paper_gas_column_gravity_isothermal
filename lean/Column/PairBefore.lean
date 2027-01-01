-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SignedPairs

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem before_bound {M D : V → ℝ} (hM : Measurable M) (hD : Measurable D)
    (iM : Integrable (momentOne M)) (iD : Integrable (momentOne D)) :
    Integrable (before M D) tripleMeasure ∧
    (∫ p, ‖before M D p‖ ∂tripleMeasure) ≤
      (∫ v, momentOne M v) * ∫ w, momentOne D w := by
  have : IsProbabilityMeasure angular := angular_prob
  have h1 : Integrable (fun _ : Direction => (1 : ℝ)) angular :=
    integrable_const _
  let F : Pair → ℝ := fun q => momentOne D q.1 * 1
  have hF : Integrable F ((volume : Measure V).prod angular) :=
    iD.mul_prod h1
  have hFeq : (∫ q, F q ∂(volume : Measure V).prod angular) =
      ∫ w, momentOne D w := by
    rw [integral_prod _ hF]
    simp [F, integral_const, Measure.real]
  let G : Triple → ℝ := fun p => momentOne M p.1 * F p.2
  have hG : Integrable G
      ((volume : Measure V).prod ((volume : Measure V).prod angular)) :=
    iM.mul_prod hF
  have hb : ∀ p : Triple, ‖before M D p‖ ≤ G p := by
    intro p
    have hs : ‖p.1 - p.2.1‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2.1‖) := by
      refine (norm_sub_le _ _).trans ?_
      linarith only [mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2.1)]
    change ‖before M D p‖ ≤ momentOne M p.1 * (momentOne D p.2.1 * 1)
    rw [before, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
      abs_mul, mul_one]
    calc
      _ ≤ (1 + ‖p.1‖) * (1 + ‖p.2.1‖) * (|M p.1| * |D p.2.1|) :=
        mul_le_mul_of_nonneg_right hs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = momentOne M p.1 * momentOne D p.2.1 := by
        unfold momentOne
        ring
  have hi : Integrable (before M D) tripleMeasure :=
    hG.mono' (before_meas hM hD).aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  refine ⟨hi, ?_⟩
  calc
    (∫ p, ‖before M D p‖ ∂tripleMeasure) ≤ ∫ p, G p ∂tripleMeasure :=
      integral_mono hi.norm hG hb
    _ = (∫ v, momentOne M v) * ∫ w, momentOne D w := by
      unfold tripleMeasure pairs
      rw [integral_prod _ hG]
      simp only [G, integral_const_mul, hFeq, integral_mul_const]

end
end Column.Ancient
