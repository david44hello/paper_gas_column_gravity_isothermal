-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Exchange

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

instance angular_prob : IsProbabilityMeasure angular := instIsProbabilityMeasureSphereProb

instance zone_sigma (I : Set ℝ) : SigmaFinite (zone I) := by
  unfold zone
  infer_instance

instance shots_sigma : SigmaFinite shots := by
  unfold shots
  infer_instance

theorem turn_meas : Measurable turn := by unfold turn; fun_prop

theorem speed_meas : Measurable speed := by unfold speed; fun_prop

theorem record_meas : Measurable record := by
  unfold record after speed
  fun_prop

theorem shots_integral (F : Shots → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ u, F u ∂shots) = ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ, F ((v,w),σ) ∂angular := by
  rw [shots, lintegral_prod _ hF.aemeasurable]
  exact lintegral_prod _ hF.lintegral_prod_right'.aemeasurable

def atCell (F : History → ℝ≥0∞) (q : Cell) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (speed u.1) * F (record (q,u)) ∂shots

theorem atCell_meas {F : History → ℝ≥0∞} (hF : Measurable F) : Measurable (atCell F) :=
  Measurable.lintegral_prod_right' ((ENNReal.measurable_ofReal.comp
    (speed_meas.comp measurable_snd.fst)).mul (hF.comp record_meas))

theorem cells (I : Set ℝ) (F : History → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂collisions I) = ∫⁻ q, atCell F q ∂zone I := by
  have hm : Measurable (fun p : Cell × Shots => ENNReal.ofReal (speed p.2.1)) :=
    ENNReal.measurable_ofReal.comp (speed_meas.comp measurable_snd.fst)
  rw [collisions, lintegral_map hF record_meas, lintegral_withDensity_eq_lintegral_mul _ hm]
  exact lintegral_prod _ (hm.mul (hF.comp record_meas)).aemeasurable
  exact hF.comp record_meas

theorem cell_exchange (q : Cell) (F : History → ℝ≥0∞) (hF : Measurable F) :
    atCell F q = atCell (F ∘ turn) q := by
  have H (G : History → ℝ≥0∞) (hG : Measurable G) :
      Measurable (fun u : Shots => ENNReal.ofReal (speed u.1) * G (record (q,u))) :=
    (ENNReal.measurable_ofReal.comp (speed_meas.comp measurable_fst)).mul
      (hG.comp (record_meas.comp (measurable_const.prodMk measurable_id)))
  unfold atCell
  rw [shots_integral _ (H _ hF),shots_integral _ (H _ (hF.comp turn_meas))]
  exact collision_exchange_lintegral (fun v w a b => F (q,(v,w),(a,b)))
    (hF.comp (measurable_const.prodMk measurable_id))

theorem exchange (I : Set ℝ) (F : History → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂collisions I) = ∫⁻ z, F (turn z) ∂collisions I := by
  rw [cells I F hF, cells I (fun z => F (turn z)) (hF.comp turn_meas)]
  exact lintegral_congr (fun q => cell_exchange q F hF)

end
end Column.Mirror
