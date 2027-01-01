-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Version

@[expose] public section
namespace Column.Versions
open MeasureTheory Filter Set Real Column.Stability
open scoped ENNReal Topology
noncomputable section

theorem wall_null {S : Set Launch} (hm : MeasurableSet S)
    (h : ∀ᵐ q : Launch, q ∈ S) :
    ∀ᵐ d : ℝ, ∀ᵐ v : V, v 0 < 0 → ((-(v 0),v 1,v 2),d + 2*v 0) ∈ S := by
  let P : (ℝ × ℝ × ℝ) → ℝ → Prop :=
    fun q d => (q, d + 2 * (-q.1)) ∈ S
  have hbase : ∀ᵐ q : ℝ × ℝ × ℝ, ∀ᵐ d : ℝ, (q,d) ∈ S :=
    Measure.ae_ae_of_ae_prod h
  have hshift : ∀ᵐ q : ℝ × ℝ × ℝ, ∀ᵐ d : ℝ, P q d := by
    filter_upwards [hbase] with q hq
    simpa only [P, one_mul] using
      (Column.ae_affine (P := fun t => (q,t) ∈ S) hq
        (b := (1 : ℝ)) one_ne_zero (2 * (-q.1)))
  have hmP : MeasurableSet {p : Launch | P p.1 p.2} := by
    exact hm.preimage (show Measurable
      (fun p : Launch => (p.1, p.2 + 2 * (-p.1.1))) by fun_prop)
  have hswap : ∀ᵐ d : ℝ, ∀ᵐ q : ℝ × ℝ × ℝ, P q d :=
    (Measure.ae_ae_comm hmP).mp hshift
  filter_upwards [hswap] with d hd
  have hmV : MeasurableSet
      {v : V | ((-(v 0),v 1,v 2),d + 2*v 0) ∈ S} := by
    have hc : Continuous
        (fun v : V => ((-(v 0),v 1,v 2),d + 2*v 0)) := by
      fun_prop
    exact hm.preimage hc.measurable
  suffices hv : ∀ᵐ v : V, ((-(v 0),v 1,v 2),d + 2*v 0) ∈ S by
    filter_upwards [hv] with v hv'
    exact fun _ => hv'
  have hparts : ∀ᵐ a : ℝ, ∀ᵐ yz : ℝ × ℝ, P (a,yz) d :=
    Measure.ae_ae_of_ae_prod hd
  have hreflect : ∀ᵐ a : ℝ, ∀ᵐ yz : ℝ × ℝ,
      ((-a,yz),d + 2*a) ∈ S := by
    simpa only [P, zero_sub, neg_neg] using
      (Column.ae_reflect
        (P := fun a => ∀ᵐ yz : ℝ × ℝ, P (a,yz) d) hparts 0)
  have hmQ : MeasurableSet
      {q : ℝ × ℝ × ℝ | ((-q.1,q.2),d + 2*q.1) ∈ S} := by
    exact hm.preimage (show Measurable
      (fun q : ℝ × ℝ × ℝ => ((-q.1,q.2),d + 2*q.1)) by fun_prop)
  have hQ : ∀ᵐ q : ℝ × ℝ × ℝ, ((-q.1,q.2),d + 2*q.1) ∈ S :=
    (Measure.ae_prod_iff_ae_ae hmQ).2 hreflect
  rw [← Column.velocity_map.map_eq]
  apply (ae_map_iff Column.velocity_map.measurable.aemeasurable hmV).2
  filter_upwards [hQ] with q hq
  change ((-q.1,q.2.1,q.2.2),d + 2*q.1) ∈ S
  exact hq

end
end Column.Versions
