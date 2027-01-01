-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SignedPairs

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem part_meas {X : Type} [MeasurableSpace X] {M D : X → V → ℝ}
    (hM : Measurable (Function.uncurry M)) (hD : Measurable (Function.uncurry D))
    {v : X → V} (hv : Measurable v) :
    Measurable (fun x => part (M x) (D x) (v x)) := by
  have : IsProbabilityMeasure angular := angular_prob
  have : SFinite pairs := by
    unfold pairs
    infer_instance
  have hq : Measurable (fun p : X × Pair =>
      ((v p.1, p.2.1), p.2.2)) :=
    ((hv.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
  have hs : Measurable (fun p : X × Pair => ‖v p.1 - p.2.1‖) :=
    ((hv.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd)).norm
  have hmixed : Measurable (fun p : X × Pair =>
      mixed (M p.1) (D p.1) (v p.1) p.2) := by
    exact (hs.mul
      (hM.comp (measurable_fst.prodMk (uq_v_meas.comp hq)))).mul
        (hD.comp (measurable_fst.prodMk (uq_w_meas.comp hq)))
  have hgain : Measurable (fun x =>
      ∫ p, mixed (M x) (D x) (v x) p ∂pairs) :=
    (hmixed.stronglyMeasurable.integral_prod_right' (ν := pairs)).measurable
  have hloss : Measurable (fun p : X × V =>
      ‖v p.1 - p.2‖ * D p.1 p.2) :=
    ((hv.comp measurable_fst).sub measurable_snd).norm.mul hD
  have hfreq : Measurable (fun x => frequency (D x) (v x)) :=
    (hloss.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure V))).measurable
  exact hgain.sub ((hM.comp (measurable_id.prodMk hv)).mul hfreq)

end
end Column.Ancient
