-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ChangeMeas
public import Column.ShotBound
public import Column.MirrorInvariants

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Mirror

variable {f : Gas}

private theorem slice_meas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {F : X → Y → ℝ≥0∞} (h : Measurable (Function.uncurry F)) (x : X) :
    Measurable (F x) :=
  h.comp ((measurable_const (a := x)).prodMk measurable_id)

theorem change_per_cell (h : Admissible f full) (κ t x : ℝ) :
    (∫⁻ v : V, highChange f κ t (x,v)) ≤ atCell (changes 1 κ f full) (t,x) := by
  have hm : Measurable (shotChange f κ (t,x)) :=
    slice_meas (F := shotChange f κ) (shotChange_meas h κ) (t,x)
  change _ ≤ ∫⁻ u, shotChange f κ (t,x) u ∂shots
  rw [shots_integral _ hm]
  exact lintegral_mono (shot_bound f κ t x)

theorem change_total (h : Admissible f full) (κ : ℝ) (I : Set ℝ) :
    (∫⁻ t in I, ∫⁻ z, highChange f κ t z ∂space) ≤ variation I f full 1 κ := by
  have hc := changes_meas 1 κ h
  change _ ≤ ∫⁻ z, changes 1 κ f full z ∂collisions I
  rw [cells I _ hc,zone,lintegral_prod _ (atCell_meas hc).aemeasurable]
  refine lintegral_mono fun t => ?_
  have hm : Measurable (highChange f κ t) :=
    (highChange_meas h κ).comp ((measurable_const (a := t)).prodMk measurable_id)
  rw [space,lintegral_prod _ hm.aemeasurable]
  exact lintegral_mono (change_per_cell h κ t)

private theorem swap_path {F : ℝ → Point → ℝ≥0∞} (hm : Measurable (Function.uncurry F))
    (I : Set ℝ) (horb : Measurable (Function.uncurry orbit))
    (hvol : ∀ t, MeasurePreserving (orbit t) labels space) :
    (∫⁻ j, (∫⁻ t in I, F t (orbit t j)) ∂labels) = ∫⁻ t in I, ∫⁻ z, F t z ∂space := by
  have hc : Measurable (fun p : MirrorLabel × ℝ => F p.2 (orbit p.2 p.1)) :=
    hm.comp (measurable_snd.prodMk (horb.comp measurable_swap))
  rw [lintegral_lintegral_swap (f := fun j t => F t (orbit t j)) hc.aemeasurable]
  apply lintegral_congr
  intro t
  rw [← lintegral_map (slice_meas hm t) (hvol t).measurable,(hvol t).map_eq]

theorem change_on_path (h : Admissible f full) (κ : ℝ)
    (I : Set ℝ) (horb : Measurable (Function.uncurry orbit))
    (hvol : ∀ t, MeasurePreserving (orbit t) labels space) :
    (∫⁻ j, (∫⁻ t in I, highChange f κ t (orbit t j)) ∂labels) ≤ variation I f full 1 κ := by
  rw [swap_path (highChange_meas h κ) I horb hvol]
  exact change_total h κ I

end
end Column.Isolated
