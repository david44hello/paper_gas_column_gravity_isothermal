-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SignedPairs

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem triple_lintegral {F : Triple → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂tripleMeasure) =
      ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Direction, F (v,w,σ) ∂angular := by
  have : IsProbabilityMeasure angular := angular_prob
  unfold tripleMeasure pairs
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro v
  have hv : Measurable (fun p : Pair => F (v,p)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hv.aemeasurable

private theorem mixed_exchange_lintegral {M D : V → ℝ}
    (hM : Measurable M) (hD : Measurable D)
    (c : ℝ → ℝ≥0∞) (hc : Measurable c)
    (hmul : ∀ r x : ℝ, 0 ≤ r → c (r*x) = ENNReal.ofReal r * c x) :
    (∫⁻ p, c (after M D p) ∂tripleMeasure) =
      ∫⁻ p, c (before M D p) ∂tripleMeasure := by
  have ha : Measurable (fun p => c (after M D p)) :=
    hc.comp (after_meas hM hD)
  have hb : Measurable (fun p => c (before M D p)) :=
    hc.comp (before_meas hM hD)
  have hF : Measurable (fun p : (V × V) × (V × V) =>
      c (M p.2.1 * D p.2.2)) := by
    fun_prop
  have hs (v w : V) (x : ℝ) :
      c (‖v-w‖ * x) = ENNReal.ofReal ‖v-w‖ * c x :=
    hmul _ _ (norm_nonneg _)
  rw [triple_lintegral ha, triple_lintegral hb]
  simp only [after, mixed, before, mul_assoc, hs]
  exact collision_exchange_lintegral (fun _ _ x y => c (M x * D y)) hF

theorem mixed_exchange {M D : V → ℝ} (hM : Measurable M) (hD : Measurable D)
    (hi : Integrable (before M D) tripleMeasure) :
    Integrable (after M D) tripleMeasure ∧
    (∫ p, after M D p ∂tripleMeasure) = (∫ p, before M D p ∂tripleMeasure) ∧
    (∫ p, ‖after M D p‖ ∂tripleMeasure) = ∫ p, ‖before M D p‖ ∂tripleMeasure := by
  have hp := mixed_exchange_lintegral hM hD ENNReal.ofReal
    (by fun_prop) (by
      intro r x hr
      rw [ENNReal.ofReal_mul hr])
  have hn := mixed_exchange_lintegral hM hD
    (fun x => ENNReal.ofReal (-x)) (by fun_prop) (by
      intro r x hr
      rw [← mul_neg, ENNReal.ofReal_mul hr])
  have habs := mixed_exchange_lintegral hM hD
    (fun x => ENNReal.ofReal ‖x‖) (by fun_prop) (by
      intro r x hr
      rw [norm_mul, Real.norm_of_nonneg hr, ENNReal.ofReal_mul hr])
  have ha : Integrable (after M D) tripleMeasure := by
    refine ⟨(after_meas hM hD).aestronglyMeasurable, ?_⟩
    have hfin := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hfin ⊢
    rw [habs]
    exact hfin
  refine ⟨ha, ?_, ?_⟩
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part ha,
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
        hp, hn]
  · have hz (x : ℝ) : ENNReal.ofReal (-‖x‖) = 0 :=
      ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (norm_nonneg _))
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part ha.norm,
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.norm,
        habs]
    simp only [hz]

end
end Column.Ancient
