-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CauchySlice
public import Column.CollisionVersion

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Versions

/-- All velocities needed for one evaluation of the two mixed gains
and losses satisfy P, up to null sets in the integration variables. -/
structure Samples (P : V → Prop) (v : V) : Prop where
  atPoint : P v
  partner : ∀ᵐ w : V, P w
  both : ∀ᵐ z ∂pairs, P (vPost v z.1 z.2.val) ∧ P (wPost v z.1 z.2.val)

private theorem sampled {D : Set Versions.Phase} (hm : MeasurableSet D)
    (hd : ∀ᵐ p : Versions.Phase, p ∈ D) :
    alongAE (fun a y z d => ∀ᵐ s : ℝ, s ∈ Ioo 0 (2*a) →
      Samples (fun w => ((d+s,height 1 a s),w) ∈ D) (vel a y z s)) := by
  have hm' : MeasurableSet {p : Versions.Phase | p ∈ D ∧ matched D p} :=
    hm.inter (matched_meas hm)
  have h : ∀ᵐ p : Versions.Phase, p ∈ D ∧ matched D p := by
    refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume)
      (p := fun p : Versions.Phase => p ∈ D ∧ matched D p) hm').mpr ?_
    have hs : ∀ᵐ j : ℝ × ℝ, ∀ᵐ v : V, (j,v) ∈ D :=
      Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) hd
    filter_upwards [hs] with j hj
    have hk : MeasurableSet {v : V | (j,v) ∈ D} :=
      hm.preimage (measurable_const.prodMk measurable_id)
    filter_upwards [hj,collision_null hk hj] with v hv hv'
    exact ⟨hv,hj,hv'⟩
  filter_upwards [split_launch (pull_null zero_lt_one hm' h)] with a ha ha'
  filter_upwards [ha] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd
  filter_upwards [hd ha'] with s hs hmem
  have hgood := hs hmem
  simp only [forward,div_one,matched] at hgood
  refine ⟨hgood.1,hgood.2.1,?_⟩
  have : IsProbabilityMeasure angular := angular_prob
  unfold pairs
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr hgood.2.2
  refine MeasurableSet.inter (s₁ := {p : Pair |
    ((d+s,height 1 a s),vPost (vel a y z s) p.1 p.2.val) ∈ D})
    (s₂ := {p : Pair | ((d+s,height 1 a s),wPost (vel a y z s) p.1 p.2.val) ∈ D}) ?_ ?_
  · apply hm.preimage
    unfold vPost
    fun_prop
  · apply hm.preimage
    unfold wPost
    fun_prop

theorem sample_strip {P : ℝ → ℝ → V → Prop} {T : ℝ}
    (hm : MeasurableSet {p : Versions.Phase | P p.1.1 p.1.2 p.2})
    (hp : ∀ t ∈ Ioo (-T) 0, ∀ᵐ z ∂space, P t z.1 z.2) :
    alongAE (fun a y z d => ∀ᵐ s : ℝ, s ∈ Ioo 0 (2*a) → d+s ∈ Ioo (-T) 0 →
      Samples (P (d+s) (height 1 a s)) (vel a y z s)) := by
  let D := {p : Versions.Phase | p.1.1 ∈ Ioo (-T) 0 → 0 < p.1.2 → P p.1.1 p.1.2 p.2}
  have hm' : MeasurableSet D := (measurable_fst.fst measurableSet_Ioo).imp
    ((measurableSet_lt measurable_const measurable_fst.snd).imp hm)
  have hd : ∀ᵐ p : Versions.Phase, p ∈ D := by
    apply (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume) hm').mpr
    refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume)
      (p := fun p : ℝ × ℝ => ∀ᵐ v : V, (p,v) ∈ D) ?_).mpr ?_
    · simp only [ae_iff]
      exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) hm'.compl)
        measurable_const
    refine Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ Ioo (-T) 0
    · have hx : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ v : V, P t x v :=
        Measure.ae_ae_of_ae_prod (hp t ht)
      rw [ae_restrict_iff' measurableSet_Ioi] at hx
      filter_upwards [hx] with x hx'
      by_cases hpos : 0 < x
      · filter_upwards [hx' hpos] with v hv
        exact fun _ _ => hv
      exact Eventually.of_forall fun _ _ hx => (hpos hx).elim
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ ht' => (ht ht').elim
  filter_upwards [sampled hm' hd] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd'
  filter_upwards [hd'] with s hs hmem ht
  have hx : 0 < height 1 a s := by
    have h₁ := hmem.1
    have h₂ := sub_pos.mpr hmem.2
    unfold height
    positivity
  have h := hs hmem
  exact ⟨h.atPoint ht hx,h.partner.mono fun _ hw => hw ht hx,
    h.both.mono fun _ hw => ⟨hw.1 ht hx,hw.2 ht hx⟩⟩

end
end Column.Ancient
