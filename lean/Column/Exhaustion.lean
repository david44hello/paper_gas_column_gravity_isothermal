-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.EnergyCut

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {T : ℝ} {F R : ℝ → Point → ℝ}

theorem edge_limit {u : Ray → ℝ} (h : Integrable (edge F u) ((times T).prod rays)) :
    Tendsto (fun n : ℕ => ∫ p, edge (clippedField n F) u p ∂(times T).prod rays)
      atTop (𝓝 (∫ p, edge F u p ∂(times T).prod rays)) := by
  have hl := clip_tendsto
    (show Measurable (fun p : ℝ × Ray => shell p.2.1 p.2.2.1 p.2.2.2)
      by unfold shell; fun_prop) h
  apply hl.congr'
  filter_upwards with n
  apply integral_congr_ae
  filter_upwards with p
  simp only [edge,along_clip,clipReal]

theorem cut_limit (h₀ : Integrable (F 0) space)
    (hi : Integrable (Function.uncurry R) ((times T).prod space))
    (he : Integrable (edge F (fun _ => 0)) ((times T).prod rays))
    (hh : Integrable (edge F duration) ((times T).prod rays))
    (hc : ∀ n : ℕ, Transport (clippedField n F) (clippedField n R) T) :
    Tendsto (fun n : ℕ => ∫ z, clippedField n F T z ∂space) atTop
      (𝓝 ((∫ z, F 0 z ∂space) +
        ((∫ p, edge F (fun _ => 0) p ∂(times T).prod rays) -
         (∫ p, edge F duration p ∂(times T).prod rays)) +
        (∫ p, R p.1 p.2 ∂(times T).prod space))) := by
  have hstart := clip_tendsto
    (show Measurable (fun z : Point => energy 1 z.1 z.2) by unfold energy; fun_prop) h₀
  have hsrc := clip_tendsto
    (show Measurable (fun p : ℝ × Point => energy 1 p.2.1 p.2.2) by unfold energy; fun_prop) hi
  exact ((hstart.add ((edge_limit he).sub (edge_limit hh))).add hsrc).congr'
    (Eventually.of_forall fun n => (clipped_green n (hc n)).symm)

theorem cutoff_bound {L : ℝ} (hn : ∀ z, 0 ≤ F T z)
    (hc : ∀ n : ℕ, Transport (clippedField n F) (clippedField n R) T)
    (ht : Tendsto (fun n : ℕ => ∫ z, clippedField n F T z ∂space) atTop (𝓝 L)) :
    (∫⁻ z, ENNReal.ofReal (F T z) ∂space) ≤ ENNReal.ofReal L := by
  let B := fun (n : ℕ) z => ENNReal.ofReal (clippedField n F T z)
  have hl : Tendsto (fun n => ∫⁻ z, B n z ∂space) atTop (𝓝 (ENNReal.ofReal L)) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).congr' ?_
    filter_upwards with n
    refine ofReal_integral_eq_lintegral_ofReal (hc n).final ?_
    filter_upwards with z
    change 0 ≤ clippedField n F T z
    unfold clippedField
    split
    · exact hn _
    · exact le_rfl
  refine le_trans ?_ (le_of_eq hl.liminf_eq)
  refine le_trans ?_ (lintegral_liminf_le (f := B) fun n => ((hc n).meas T).ennreal_ofReal)
  apply lintegral_mono
  intro z
  apply le_of_eq
  symm
  apply Tendsto.liminf_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (energy 1 z.1 z.2))] with n hn'
  simp [B,clippedField,hn']

end
end Column.HTheorem
