-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Tactic

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

/-- The discrepancy is the L¹ seminorm of the difference. -/
private lemma eLpNorm_sub_eq_discrepancy {u v : State} (hu : Measurable u)
    (hv : Measurable v) : eLpNorm (u - v) 1 space = discrepancy u v := by
  have hm : Measurable (u - v) := hu.sub hv
  have hs : AEStronglyMeasurable (u - v) space := hm.aestronglyMeasurable
  have h1 : eLpNorm (u - v) 1 space = ∫⁻ z, ‖(u - v) z‖ₑ ∂space := by
    exact eLpNorm_one_eq_lintegral_eNorm hs
  rw [h1]
  unfold discrepancy
  refine lintegral_congr fun z => ?_
  rw [Pi.sub_apply]
  exact Real.eNorm_eq_ofReal_abs _

theorem ae_subseq {u : ℕ → State} {v : State} (hu : ∀ i, Measurable (u i))
    (hv : Measurable v) (h : Tendsto (fun i => discrepancy (u i) v) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ᵐ z ∂space, Tendsto (fun n => u (j n) z) atTop (𝓝 (v z)) := by
  have hL : Tendsto (fun i => eLpNorm (u i - v) 1 space) atTop (𝓝 0) :=
    h.congr fun i => (eLpNorm_sub_eq_discrepancy (hu i) hv).symm
  have hM : TendstoInMeasure space u atTop v :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL
  exact hM.exists_seq_tendsto_ae

end
end Column.Isolated
