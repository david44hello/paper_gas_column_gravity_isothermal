-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorDrift

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Falling

private lemma fallingVelocity_as_add (s : ℝ) (v : V) :
    fallingVelocity s v = v + (!₂[s,0,0] : V) := by
  ext i
  fin_cases i
  · rfl
  · exact (add_zero (v 1)).symm
  · exact (add_zero (v 2)).symm

private lemma drift_as_add (s : ℝ) :
    drift s = fun z : Point =>
      (z.1 + (s * z.2 0 - s^2/2), z.2 + (!₂[-s,0,0] : V)) := by
  funext z
  rw [← fallingVelocity_as_add]
  simp only [drift, fallingVelocity, sub_eq_add_neg, add_assoc]

private lemma drift_lintegral (s : ℝ) (hd : Measurable (drift s))
    (F : Point → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : Point, F (drift s z)) = ∫⁻ z : Point, F z := by
  have hFd : Measurable (fun z : Point => F (drift s z)) := hF.comp hd
  change (∫⁻ z, F (drift s z) ∂(volume : Measure ℝ).prod (volume : Measure V)) =
    ∫⁻ z, F z ∂(volume : Measure ℝ).prod (volume : Measure V)
  rw [lintegral_prod_symm _ hFd.aemeasurable,
    lintegral_prod_symm _ hF.aemeasurable]
  rw [drift_as_add s]
  calc
    _ = ∫⁻ v : V, ∫⁻ x : ℝ, F (x, v + (!₂[-s,0,0] : V)) := by
      apply lintegral_congr_ae
      filter_upwards with v
      exact lintegral_add_right_eq_self
        (fun x : ℝ => F (x, v + (!₂[-s,0,0] : V))) (s * v 0 - s^2/2)
    _ = _ := lintegral_add_right_eq_self
      (fun v : V => ∫⁻ x : ℝ, F (x,v)) (!₂[-s,0,0] : V)

theorem drift_preserving (s : ℝ) : MeasurePreserving (drift s) volume volume := by
  have hd : Measurable (drift s) := by
    rw [drift_as_add s]
    apply Continuous.measurable
    fun_prop
  refine ⟨hd, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hd hA, ← lintegral_indicator_one (hd hA),
    ← lintegral_indicator_one hA]
  exact drift_lintegral s hd (A.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hA)

private lemma translate_height (a : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (0 : ℝ), F (x+a)) = ∫⁻ y in Ioi a, F y := by
  rw [← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi]
  calc
    _ = ∫⁻ x : ℝ, (Ioi a).indicator F (x+a) := by
      apply lintegral_congr_ae
      filter_upwards with x
      have hx : a < x+a ↔ 0 < x := by
        constructor <;> intro h <;> linarith
      simp only [Set.indicator, Set.mem_Ioi, hx]
    _ = _ := lintegral_add_right_eq_self ((Ioi a).indicator F) a

private lemma translate_velocity (s : ℝ) (F : V → ℝ≥0∞) :
    (∫⁻ v : V, F (fallingVelocity s v)) = ∫⁻ v : V, F v := by
  simp only [fallingVelocity_as_add]
  exact lintegral_add_right_eq_self F (!₂[s,0,0] : V)

theorem original_mass {G : Gas}
    (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2)) (s : ℝ) :
    mass (original G s) = massAt G s := by
  have hF : Measurable (fun z : Point => ENNReal.ofReal (original G s z)) :=
    (original_m hG s).ennreal_ofReal
  unfold mass space
  rw [lintegral_prod _ hF.aemeasurable]
  unfold massAt inAir domain
  refine Eq.trans ?_ (translate_height (s^2/2)
    (fun y => ∫⁻ v : V, ENNReal.ofReal (G s y v)))
  apply lintegral_congr_ae
  filter_upwards with x
  exact translate_velocity s (fun v => ENNReal.ofReal (G s (x+s^2/2) v))

end
end Column.Isolated
