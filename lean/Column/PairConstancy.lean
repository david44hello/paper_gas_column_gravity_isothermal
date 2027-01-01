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

private theorem pair_active_meas :
    MeasurableSet {z : ℝ × Falling.Label | active z.1 z.2} := by
  have ht : MeasurableSet {z : ℝ × Falling.Label | z.1 ∈ Ioo (0:ℝ) 1} :=
    measurableSet_Ioo.preimage measurable_fst
  have hx : IsOpen {z : ℝ × Falling.Label |
      z.1^2/2 < z.2.1 + z.1 * z.2.2 0} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact ht.inter hx.measurableSet

private theorem pair_rays_meas {F : ℝ → ℝ → Falling.Cell} (hm : frameMeas F) :
    Measurable (raysValue F) := by
  unfold frameMeas at hm
  have hx : Measurable (fun z : ℝ × Falling.Label =>
      (z.1, z.2.1 + z.1 * z.2.2 0, z.2.2)) := by
    apply Continuous.measurable
    fun_prop
  unfold raysValue
  apply Measurable.ite
  · exact pair_active_meas
  · exact hm.comp hx
  · exact measurable_const

private theorem pair_relation_meas {X : Type} [MeasurableSpace X]
    {F : ℝ → ℝ → Falling.Cell} (hm : frameMeas F)
    (s t : X → ℝ) (q : X → Falling.Label)
    (hs : Measurable s) (ht : Measurable t) (hq : Measurable q) :
    MeasurableSet {x : X | active (s x) (q x) → active (t x) (q x) →
      raysValue F (s x, q x) = raysValue F (t x, q x)} := by
  have h₁ := hs.prodMk hq
  have h₂ := ht.prodMk hq
  have hv := pair_rays_meas hm
  simp only [imp_iff_not_or]
  exact (pair_active_meas.preimage h₁).compl.union
    ((pair_active_meas.preimage h₂).compl.union
      (measurableSet_eq_fun (hv.comp h₁) (hv.comp h₂)))

private theorem pair_swap (p : ℝ → Falling.Label → Prop)
    (hp : MeasurableSet {z : ℝ × Falling.Label | p z.1 z.2})
    (h : ∀ᵐ t ∂clock, ∀ᵐ q : Falling.Label, p t q) :
    ∀ᵐ q : Falling.Label, ∀ᵐ t ∂clock, p t q := by
  unfold clock at h ⊢
  exact (Measure.ae_ae_comm hp).mp h

open MeasureTheory.Measure in
private theorem pair_ae_meas {X : Type} [MeasurableSpace X]
    (p : X → ℝ → Prop)
    (hp : MeasurableSet {z : X × ℝ | p z.1 z.2}) :
    MeasurableSet {x : X | ∀ᵐ t ∂clock, p x t} := by
  have h : Measurable (fun x : X =>
      clock (Prod.mk x ⁻¹' {z : X × ℝ | p z.1 z.2}ᶜ)) := by
    unfold clock
    apply measurable_measure_prodMk_left
    exact hp.compl
  simp only [ae_iff]
  exact h (measurableSet_singleton 0)

theorem pair_constancy {F : ℝ → ℝ → Falling.Cell} (hm : frameMeas F)
    (he : ∀ᵐ s ∂clock, ∀ᵐ t ∂clock, ∀ᵐ q : Falling.Label,
      active s q → active t q → raysValue F (s,q) = raysValue F (t,q)) :
    ∀ᵐ q : Falling.Label, ∃ C : ℝ, ∀ᵐ t : ℝ,
      active t q → raysValue F (t,q) = C := by
  let P (s t : ℝ) (q : Falling.Label) :=
    active s q → active t q → raysValue F (s,q) = raysValue F (t,q)
  have h₁ : ∀ᵐ s ∂clock, ∀ᵐ q : Falling.Label, ∀ᵐ t ∂clock, P s t q := by
    filter_upwards [he] with s hs
    refine pair_swap (P s) ?_ hs
    exact pair_relation_meas hm (fun _ : ℝ × Falling.Label => s)
      Prod.fst Prod.snd measurable_const measurable_fst measurable_snd
  have h₂ : ∀ᵐ q : Falling.Label, ∀ᵐ s ∂clock, ∀ᵐ t ∂clock, P s t q := by
    refine pair_swap (fun s q => ∀ᵐ t ∂clock, P s t q) ?_ h₁
    refine pair_ae_meas (fun (z : ℝ × Falling.Label) t => P z.1 t z.2) ?_
    exact pair_relation_meas hm
      (fun z : (ℝ × Falling.Label) × ℝ => z.1.1)
      (fun z => z.2) (fun z => z.1.2)
      (by fun_prop) (by fun_prop) (by fun_prop)
  filter_upwards [h₂] with q hq
  suffices hC : ∃ C : ℝ, ∀ᵐ t ∂clock, active t q → raysValue F (t,q) = C by
    obtain ⟨C, hC⟩ := hC
    refine ⟨C, ?_⟩
    unfold clock at hC
    rw [ae_restrict_iff' measurableSet_Ioo] at hC
    filter_upwards [hC] with t ht
    intro ha
    exact ht ha.1 ha
  by_cases h : ∃ s : ℝ, active s q ∧ ∀ᵐ t ∂clock, P s t q
  · obtain ⟨s, hs, hs'⟩ := h
    refine ⟨raysValue F (s,q), ?_⟩
    filter_upwards [hs'] with t ht
    intro ha
    exact (ht hs ha).symm
  · refine ⟨0, ?_⟩
    filter_upwards [hq] with t ht
    intro ha
    exact (h ⟨t, ha, ht⟩).elim

end
end Column.Isolated
