-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

variable {u v : State}

theorem tail_small (hv : Integrable v space) : Tendsto (tail v) atTop (𝓝 0) := by
  let s := fun n : ℕ => (closedBall (0:Point) n)ᶜ
  have hmono : Antitone s := fun _ _ he =>
    compl_subset_compl.mpr (closedBall_subset_closedBall (by exact_mod_cast he))
  have ht := tendsto_setIntegral_of_antitone (fun n => show MeasurableSet (s n) from
    measurableSet_closedBall.compl) hmono ⟨0,hv.abs.integrableOn⟩
  simpa only [s,← compl_iUnion,iUnion_closedBall_nat,compl_univ,setIntegral_empty] using! ht

theorem inside (R : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : State, Integrable w space →
      (∀ᵐ z ∂space, z ∈ closedBall (0:Point) R → |w z| ≤ δ) →
      (∫ z in closedBall (0:Point) R, |w z| ∂space) < ε := by
  let B := closedBall (0:Point) R
  have hfin : space B < ⊤ := by
    unfold space B
    exact (isCompact_closedBall _ _).measure_lt_top
  let L := (space B).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let δ := ε / (L+1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,fun w hw he => ?_⟩
  have : IsFiniteMeasure (space.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hle : ∀ᵐ z ∂space.restrict B, |w z| ≤ δ :=
    (ae_restrict_iff' measurableSet_closedBall).mpr he
  apply lt_of_le_of_lt (integral_mono_ae hw.abs.integrableOn (integrable_const δ) hle)
  rw [setIntegral_const,smul_eq_mul]
  change L * δ < ε
  have hh : δ * (L+1) = ε := div_mul_cancel₀ ε (by positivity)
  linarith

theorem tail_sub (hu : Integrable u space) (hv : Integrable v space) (R : ℕ) :
    tail (u-v) R ≤ tail u R + tail v R := by
  unfold tail
  rw [← integral_add hu.abs.integrableOn hv.abs.integrableOn]
  exact integral_mono (hu.sub hv).abs.integrableOn
    (hu.abs.integrableOn.add hv.abs.integrableOn) (fun z => abs_sub _ _)

theorem local_to_integral {w : ℕ → State} (hv : Integrable v space)
    (hw : ∀ᶠ i in atTop, Integrable (w i) space)
    (hl : onCompacts atTop w v) (ht : localized atTop w) :
    Tendsto (fun i => size (w i - v)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨R,hR,hT⟩ := ((ht _ hε').and ((tail_small hv).eventually (gt_mem_nhds hε'))).exists
  obtain ⟨δ,hδ,hb⟩ := inside R _ hε'
  filter_upwards [hw,hR,hl R _ hδ] with n hn htail he
  have hpos : 0 ≤ size (w n - v) := integral_nonneg (fun z => abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hpos]
  have h₁ := hb _ (hn.sub hv) he
  have h₂ := tail_sub hn hv R
  have h₃ := integral_add_compl (measurableSet_closedBall (x := (0:Point)) (ε := (R:ℝ)))
    (hn.sub hv).abs
  change tail v R < ε/3 at hT
  unfold size
  unfold tail at h₂ hT htail
  linarith

end
end Column.Shape
