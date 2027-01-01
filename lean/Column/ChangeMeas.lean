-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorTrack

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Mirror

private lemma measurable_integral_last {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure β) [SigmaFinite μ] {F : α × β → ℝ}
    (hF : Measurable F) :
    Measurable (fun a => ∫ b, F (a,b) ∂μ) := by
  have hm : StronglyMeasurable (fun a => ∫ b, F (a,b) ∂μ) :=
    hF.stronglyMeasurable.integral_prod_right'
  exact hm.measurable

private lemma shotSpeed_meas :
    Measurable (fun p : Cell × Shots => speed p.2.1) := by
  have hp : Measurable (fun p : Cell × Shots => p.2.1) := by
    fun_prop
  exact speed_meas.comp hp

theorem netChange_meas {f : Gas} (h : Admissible f full) :
    Measurable (Function.uncurry (netChange f)) := by
  let coords : ((ℝ × Point) × V) × Direction → Cell × Shots :=
    fun p => ((p.1.1.1,p.1.1.2.1),(p.1.1.2.2,p.1.2),p.2)
  have hc : Measurable coords := by
    unfold coords
    fun_prop
  have hgain := (mass_meas h).comp (turn_meas.comp record_meas)
  have hloss := (mass_meas h).comp record_meas
  have hraw := (shotSpeed_meas.mul (hgain.sub hloss)).comp hc
  have hinner := measurable_integral_last angular hraw
  exact measurable_integral_last (volume : Measure V) hinner

theorem highChange_meas {f : Gas} (h : Admissible f full) (κ : ℝ) :
    Measurable (Function.uncurry (highChange f κ)) := by
  have hv : Continuous verticalEnergy := by
    unfold verticalEnergy
    fun_prop
  have he : Measurable (fun p : ℝ × Point => verticalEnergy p.2) :=
    hv.measurable.comp measurable_snd
  have ha : Continuous (fun x : ℝ => |x|) := continuous_abs
  have hm : Measurable (fun p : ℝ × Point => |netChange f p.1 p.2|) :=
    ha.measurable.comp (netChange_meas h)
  exact cut_meas κ he hm.ennreal_ofReal

theorem shotChange_meas {f : Gas} (h : Admissible f full) (κ : ℝ) :
    Measurable (Function.uncurry (shotChange f κ)) := by
  exact shotSpeed_meas.ennreal_ofReal.mul
    ((changes_meas 1 κ h).comp record_meas)

end
end Column.Isolated
