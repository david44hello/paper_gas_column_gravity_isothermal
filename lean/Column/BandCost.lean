-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SpeedBox

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

private lemma band_cost_frequency_meas {k : V → ℝ} (hm : Measurable k) :
    Measurable (frequency k) := by
  have h : Measurable (fun p : V × V => ‖p.1 - p.2‖ * k p.2) :=
    (measurable_fst.sub measurable_snd).norm.mul (hm.comp measurable_snd)
  change Measurable (fun v : V => ∫ w : V, ‖v-w‖ * k w)
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem band_cost {A H : ℝ} {k : V → ℝ} {x : ℝ}
    (hA : 1 ≤ A) (hH : H ∈ Ioc (0:ℝ) A) (hx : 0 < x) (hm : Measurable k) (hn : ∀ v, 0 ≤ k v) (hi : Integrable (first k)) :
    Integrable (fun v : V => bandMark A H (x,v) * frequency k v) ∧
    (∫ v : V, bandMark A H (x,v) * frequency k v) ≤
      24*A^2*H^2 * (∫ w, first k w) := by
  let B := speedBox (-3*A) (3*A) H
  let C := 4*A * (∫ w, first k w)
  have hB : MeasurableSet B := speedBox_meas _ _ _
  have hBfin : volume B ≠ ⊤ := (box_finite _ _ _).ne
  have hdom : Integrable (B.indicator (fun _ : V => C)) := by
    rw [integrable_indicator_iff hB]
    exact integrableOn_const hBfin
  have hmoment : 0 ≤ ∫ w, first k w := by
    apply integral_nonneg
    intro w
    exact mul_nonneg (by positivity) (hn w)
  have hfreq (v : V) : 0 ≤ frequency k v := by
    unfold frequency
    exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hn w)
  have hle (v : V) :
      bandMark A H (x,v) * frequency k v ≤ B.indicator (fun _ : V => C) v := by
    by_cases hs : (x,v) ∈ strip A H
    · obtain ⟨hv,hnorm⟩ := in_speedBox hA hx.le hs
      rw [Set.indicator_of_mem (show v ∈ B from hv),bandMark,indicator_of_mem hs,one_mul]
      exact (heat_frequency_le hn hi v).trans
        (mul_le_mul_of_nonneg_right (by linarith) hmoment)
    rw [bandMark,indicator_of_notMem hs,zero_mul]
    have hC : 0 ≤ C := mul_nonneg (by linarith) hmoment
    exact indicator_nonneg (fun _ _ => hC) v
  have hp : Measurable (fun v : V => (x,v)) := by fun_prop
  have hmark : Measurable (fun v : V => bandMark A H (x,v)) :=
    (bandMark_meas A H).comp hp
  have hint : Integrable (fun v : V => bandMark A H (x,v) * frequency k v) := by
    refine hdom.mono' (hmark.mul (band_cost_frequency_meas hm)).aestronglyMeasurable ?_
    refine ae_of_all _ fun v => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bandMark_nonneg A H (x,v)) (hfreq v))]
    exact hle v
  refine ⟨hint, ?_⟩
  calc
    (∫ v : V, bandMark A H (x,v) * frequency k v) ≤
        ∫ v : V, B.indicator (fun _ : V => C) v :=
      integral_mono hint hdom hle
    _ = volume.real B * C := by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul]
    _ = 24*A^2*H^2 * (∫ w, first k w) := by
      dsimp only [B, C]
      rw [box_real (by linarith) hH.1.le]
      ring

end
end Column.HTheorem
