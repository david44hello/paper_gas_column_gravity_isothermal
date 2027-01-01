-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Version

@[expose] public section
namespace Column.Versions
open MeasureTheory Filter Set Real Column.Stability
open scoped ENNReal Topology
noncomputable section

theorem push_null {g : ℝ} (hg : 0 < g) {S : Set Launch}
    (hm : MeasurableSet S) (h : ∀ᵐ q : Launch, q ∈ S) (t : ℝ) :
    ∀ᵐ p : ℝ × V, 0 < p.1 → launch g ((t,p.1),p.2) ∈ S := by
  classical
  let L : ℝ × V → Launch := fun p => launch g ((t,p.1),p.2)
  have hL : Measurable L := by
    have hi : Measurable (fun p : ℝ × V => ((t,p.1),p.2)) := by
      fun_prop
    exact (launch_meas g).comp hi
  let B : Set (ℝ × V) := L ⁻¹' Sᶜ
  let F : ℝ × V → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hB : MeasurableSet B := hm.compl.preimage hL
  have hF : Measurable F := measurable_const.indicator hB
  have h₁ : ∀ᵐ r : ℝ × ℝ × ℝ, ∀ᵐ d : ℝ, (r,d) ∈ S := by
    exact Measure.ae_ae_of_ae_prod
      (μ := (volume : Measure (ℝ × ℝ × ℝ)))
      (ν := (volume : Measure ℝ)) h
  have h₂ : ∀ᵐ a : ℝ, ∀ᵐ yz : ℝ × ℝ, ∀ᵐ d : ℝ, ((a,yz),d) ∈ S := by
    exact Measure.ae_ae_of_ae_prod
      (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (ℝ × ℝ))) h₁
  have hzero : (∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, F (x,v)) = 0 := by
    rw [← Column.flight_integral hg hF]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_of_ae h₂, ae_restrict_mem measurableSet_Ioi]
      with a ha ha0
    change 0 < a at ha0
    have hyz : ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ, ((a,y,z),d) ∈ S := by
      exact Measure.ae_ae_of_ae_prod
        (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ)) ha
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hyz] with y hy
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hy] with z hz
    have hu : ∀ᵐ u : ℝ, ((a,y,z),g*t-u) ∈ S :=
      Column.ae_reflect (P := fun d => ((a,y,z),d) ∈ S) hz (g*t)
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_of_ae hu] with u hmem
    have htime : (g*t-u+u)/g = t := by
      rw [div_eq_iff hg.ne']
      ring
    have he : L (height g a u, vel a y z u) = ((a,y,z),g*t-u) := by
      have hi := (lift_inverse hg ((a,y,z),g*t-u) ha0 u).1
      change launch g (((g*t-u+u)/g, height g a u), vel a y z u) =
        ((a,y,z),g*t-u) at hi
      rw [htime] at hi
      exact hi
    have hnot : (height g a u, vel a y z u) ∉ B := by
      change ¬ (L (height g a u, vel a y z u) ∉ S)
      rw [he]
      exact not_not_intro hmem
    have hval : F (height g a u, vel a y z u) = 0 :=
      Set.indicator_of_notMem hnot (fun _ => (1 : ℝ≥0∞))
    change ENNReal.ofReal (a/g) * F (height g a u, vel a y z u) = 0
    rw [hval, mul_zero]
  have hprod : ∀ᵐ p ∂(volume.restrict (Ioi (0:ℝ))).prod (volume : Measure V),
      F p = 0 := by
    have hz : (∫⁻ p, F p ∂(volume.restrict (Ioi (0:ℝ))).prod
        (volume : Measure V)) = 0 := by
      rw [lintegral_prod _ hF.aemeasurable]
      exact hzero
    exact (lintegral_eq_zero_iff hF).mp hz
  have hx : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ v : V, F (x,v) = 0 :=
    Measure.ae_ae_of_ae_prod hprod
  rw [ae_restrict_iff' measurableSet_Ioi] at hx
  have hgood : MeasurableSet {p : ℝ × V | 0 < p.1 → L p ∈ S} := by
    have he : {p : ℝ × V | 0 < p.1 → L p ∈ S} =
        (Prod.fst ⁻¹' Ioi (0:ℝ))ᶜ ∪ (L ⁻¹' S) := by
      ext p
      change (0 < p.1 → L p ∈ S) ↔ (¬ 0 < p.1) ∨ L p ∈ S
      tauto
    rw [he]
    exact (measurableSet_Ioi.preimage measurable_fst).compl.union (hm.preimage hL)
  change ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure V),
    0 < p.1 → L p ∈ S
  apply (Measure.ae_prod_iff_ae_ae hgood).mpr
  filter_upwards [hx] with x hpos
  by_cases hx0 : 0 < x
  · filter_upwards [hpos hx0] with v hv
    intro _
    by_contra hbad
    have hmem : (x,v) ∈ B := hbad
    have hone : F (x,v) = 1 :=
      Set.indicator_of_mem hmem (fun _ => (1 : ℝ≥0∞))
    exact one_ne_zero (hone.symm.trans hv)
  · exact Eventually.of_forall fun _ hxt => (hx0 hxt).elim

end
end Column.Versions
