-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Version

@[expose] public section
namespace Column.Versions
open MeasureTheory Filter Set Real Column.Stability
open scoped ENNReal Topology
noncomputable section

private lemma measurableSet_ae_section {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] {P : X → Y → Prop}
    (hm : MeasurableSet {q : X × Y | P q.1 q.2}) :
    MeasurableSet {x : X | ∀ᵐ y ∂ν, P x y} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun
    (measurable_measure_prodMk_left (ν := ν) hm.compl) measurable_const

theorem matched_meas {D : Set Phase} (hm : MeasurableSet D) :
    MeasurableSet {p : Phase | matched D p} := by
  let : SFinite angular := by
    change SFinite sphereProb
    infer_instance
  have h₁ : MeasurableSet {p : Phase | ∀ᵐ w : V, (p.1,w) ∈ D} := by
    apply measurableSet_ae_section (ν := (volume : Measure V))
      (P := fun (p : Phase) (w : V) => (p.1,w) ∈ D)
    have hf : Measurable (fun q : Phase × V => (q.1.1,q.2)) := by
      fun_prop
    exact hm.preimage hf
  have h₂ : MeasurableSet {p : Phase | ∀ᵐ w : V, ∀ᵐ σ ∂angular,
      (p.1,vPost p.2 w σ.val) ∈ D ∧ (p.1,wPost p.2 w σ.val) ∈ D} := by
    apply measurableSet_ae_section (ν := (volume : Measure V))
      (P := fun (p : Phase) (w : V) => ∀ᵐ σ ∂angular,
        (p.1,vPost p.2 w σ.val) ∈ D ∧ (p.1,wPost p.2 w σ.val) ∈ D)
    apply measurableSet_ae_section (ν := angular)
      (P := fun (q : Phase × V) (σ : Direction) =>
        (q.1.1,vPost q.1.2 q.2 σ.val) ∈ D ∧
        (q.1.1,wPost q.1.2 q.2 σ.val) ∈ D)
    have hv : Measurable (fun q : (Phase × V) × Direction =>
        (q.1.1.1,vPost q.1.1.2 q.1.2 q.2.val)) := by
      unfold vPost
      fun_prop
    have hw : Measurable (fun q : (Phase × V) × Direction =>
        (q.1.1.1,wPost q.1.1.2 q.1.2 q.2.val)) := by
      unfold wPost
      fun_prop
    exact (hm.preimage hv).inter (hm.preimage hw)
  exact h₁.inter h₂

end
end Column.Versions
