-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Version

@[expose] public section
namespace Column.Versions
open MeasureTheory Filter Set Real Column.Stability
open scoped ENNReal Topology
noncomputable section

private theorem section_meas {X Y : Type} [MeasurableSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure Y)] {s : Set (X × Y)} (hs : MeasurableSet s) :
    MeasurableSet {x : X | ∀ᵐ y : Y, (x,y) ∈ s} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun
    (measurable_measure_prodMk_left (ν := volume) hs.compl) measurable_const

private theorem split_ae {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure Y)] {P : X × Y → Prop}
    (h : ∀ᵐ p : X × Y, P p) :
    ∀ᵐ x : X, ∀ᵐ y : Y, P (x,y) := by
  change ∀ᵐ p ∂(volume : Measure X).prod (volume : Measure Y), P p at h
  exact Measure.ae_ae_of_ae_prod h

private theorem combine_ae {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure Y)] {s : Set (X × Y)}
    (hs : MeasurableSet s) (h : ∀ᵐ x : X, ∀ᵐ y : Y, (x,y) ∈ s) :
    ∀ᵐ p : X × Y, p ∈ s := by
  change ∀ᵐ p ∂(volume : Measure X).prod (volume : Measure Y), p ∈ s
  rw [Measure.ae_prod_iff_ae_ae]
  · exact h
  · exact hs

private theorem reverse_ae {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    {s : Set (X × Y)} (hs : MeasurableSet s)
    (h : ∀ᵐ y : Y, ∀ᵐ x : X, (x,y) ∈ s) :
    ∀ᵐ x : X, ∀ᵐ y : Y, (x,y) ∈ s := by
  rw [Measure.ae_ae_comm]
  · exact h
  · exact hs

private theorem physical_time {g : ℝ} (hg : 0 < g) {D : Set Phase}
    (hm : MeasurableSet D) (h : ∀ᵐ p : Phase, p ∈ D) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ,
      u ∈ Ioo 0 (2*a) → ∀ᵐ t : ℝ,
        ((t,height g a u),vel a y z u) ∈ D := by
  let E : Set ((ℝ × V) × ℝ) :=
    {p | ((p.2,p.1.1),p.1.2) ∈ D}
  have hE : MeasurableSet E :=
    hm.preimage
      (show Measurable (fun p : (ℝ × V) × ℝ => ((p.2,p.1.1),p.1.2)) by
        fun_prop)
  have htx : ∀ᵐ p : ℝ × ℝ, ∀ᵐ v : V, (p,v) ∈ D :=
    split_ae h
  have ht : ∀ᵐ t : ℝ, ∀ᵐ x : ℝ, ∀ᵐ v : V, ((t,x),v) ∈ D :=
    split_ae htx
  have he : ∀ᵐ w : ℝ × V, ∀ᵐ t : ℝ, (w,t) ∈ E := by
    refine reverse_ae hE ?_
    filter_upwards [ht] with t ht'
    have hEt : MeasurableSet {w : ℝ × V | (w,t) ∈ E} :=
      hE.preimage (show Measurable (fun w : ℝ × V => (w,t)) by fun_prop)
    exact combine_ae hEt ht'
  have hx : ∀ᵐ x : ℝ, ∀ᵐ v : V, ∀ᵐ t : ℝ, ((t,x),v) ∈ D :=
    split_ae he
  refine Column.ae_physical hg
    (P := fun x v => ∀ᵐ t : ℝ, ((t,x),v) ∈ D) (section_meas hE) ?_
  filter_upwards [hx] with x hx'
  exact fun _ => hx'

private theorem assemble_launch {S : Set (Launch × ℝ)} (hS : MeasurableSet S)
    (h : ∀ᵐ a : ℝ, ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ, ∀ᵐ d : ℝ,
      (((a,y,z),d),u) ∈ S) :
    ∀ᵐ q : Launch, ∀ᵐ u : ℝ, (q,u) ∈ S := by
  have hL := section_meas hS
  have hR := section_meas hL
  refine combine_ae hL ?_
  refine combine_ae hR ?_
  filter_upwards [h] with a ha
  have hYZ : MeasurableSet {p : ℝ × ℝ |
      ∀ᵐ d : ℝ, ∀ᵐ u : ℝ, (((a,p),d),u) ∈ S} :=
    hR.preimage (show Measurable (fun p : ℝ × ℝ => (a,p)) by fun_prop)
  refine combine_ae hYZ ?_
  filter_upwards [ha] with y hy
  filter_upwards [hy] with z hz
  have hDU : MeasurableSet {p : ℝ × ℝ | (((a,y,z),p.1),p.2) ∈ S} :=
    hS.preimage
      (show Measurable (fun p : ℝ × ℝ => (((a,y,z),p.1),p.2)) by
        fun_prop)
  exact reverse_ae hDU hz

theorem pull_null {g : ℝ} (hg : 0 < g) {D : Set Phase}
    (hm : MeasurableSet D) (h : ∀ᵐ p : Phase, p ∈ D) :
    ∀ᵐ q : Launch, 0 < q.1.1 → ∀ᵐ u : ℝ, u ∈ Ioo 0 (2*q.1.1) →
      forward g q u ∈ D := by
  let S : Set (Launch × ℝ) :=
    {p | p.2 ∈ Ioo 0 (2*p.1.1.1) → forward g p.1 p.2 ∈ D}
  have hS : MeasurableSet S := by
    have hlo : MeasurableSet {p : Launch × ℝ | 0 < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have hhi : MeasurableSet {p : Launch × ℝ | p.2 < 2*p.1.1.1} :=
      measurableSet_lt measurable_snd (by fun_prop)
    have hI : MeasurableSet {p : Launch × ℝ | p.2 ∈ Ioo 0 (2*p.1.1.1)} :=
      hlo.inter hhi
    simp only [S, imp_iff_not_or]
    exact hI.compl.union (hm.preimage (forward_meas g))
  have hf : ∀ᵐ a : ℝ, ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ, ∀ᵐ d : ℝ,
      u ∈ Ioo 0 (2*a) →
        (((d+u)/g,height g a u),vel a y z u) ∈ D := by
    filter_upwards [physical_time hg hm h] with a ha
    by_cases ha' : 0 < a
    · filter_upwards [ha ha'] with y hy
      filter_upwards [hy] with z hz
      filter_upwards [hz] with u hu
      by_cases hi : u ∈ Ioo 0 (2*a)
      · have hd := Column.ae_affine (hu hi) (show g⁻¹ ≠ 0 by positivity) (u/g)
        filter_upwards [hd] with d hd'
        intro _
        rw [show (d+u)/g = g⁻¹*d + u/g by ring]
        exact hd'
      · exact Eventually.of_forall fun _ hi' => (hi hi').elim
    · refine Eventually.of_forall fun y => Eventually.of_forall fun z =>
        Eventually.of_forall fun u => Eventually.of_forall fun d => ?_
      intro hu
      exact (ha' (by linarith [hu.1, hu.2])).elim
  have hq := assemble_launch hS hf
  filter_upwards [hq] with q hq'
  exact fun _ => hq'

end
end Column.Versions
