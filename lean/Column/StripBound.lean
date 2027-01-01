-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TerminalFlight

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Versions

variable {w : History} {T K ε : ℝ}

theorem strip (hm : Measurable (Function.uncurry w))
    (h : ∀ᵐ s : ℝ, s ∈ Ioo (-T) 0 → ∀ᵐ z ∂space, energy 1 z.1 z.2 ≤ K → |w s z| ≤ ε) :
    openBound w T K ε := by
  let S := {p : Versions.Phase | p.1.1 ∈ Ioo (-T) 0 → 0 < p.1.2 →
    energy 1 p.1.2 p.2 ≤ K → |w p.1.1 (p.1.2,p.2)| ≤ ε}
  have hS : MeasurableSet S := by
    apply MeasurableSet.imp (measurable_fst.fst measurableSet_Ioo)
    apply MeasurableSet.imp (measurableSet_lt measurable_const measurable_fst.snd)
    apply MeasurableSet.imp (measurableSet_le (by unfold energy; fun_prop) measurable_const)
    apply measurableSet_le _ measurable_const
    exact (continuous_abs.measurable.comp hm).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hM : MeasurableSet {x : ℝ × ℝ | ∀ᵐ v : V, (x,v) ∈ S} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun
      (measurable_measure_prodMk_left (ν := volume) hS.compl) measurable_const
  change ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).prod (volume : Measure V), p ∈ S
  apply (Measure.ae_prod_iff_ae_ae hS).mpr
  apply (Measure.ae_prod_iff_ae_ae hM).mpr
  filter_upwards [h] with s hs
  by_cases ht : s ∈ Ioo (-T) 0
  · have hp : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ v : V,
        energy 1 x v ≤ K → |w s (x,v)| ≤ ε :=
      Measure.ae_ae_of_ae_prod (hs ht)
    rw [ae_restrict_iff' measurableSet_Ioi] at hp
    filter_upwards [hp] with x hx
    by_cases h₁ : 0 < x
    · filter_upwards [hx h₁] with v hv
      exact fun _ _ => hv
    exact Eventually.of_forall fun _ _ h₂ => (h₁ h₂).elim
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h₂ => (ht h₂).elim


end
end Column.Ancient
