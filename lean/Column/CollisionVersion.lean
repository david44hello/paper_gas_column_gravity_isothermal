-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FixedTime
public import Column.CollisionNull
public import Column.MatchMeas

@[expose] public section
namespace Column.Versions
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

variable {f F : Gas} {g : ℝ} {I : Set ℝ} {R : Launch → ℝ}

theorem matched_full {S : Set Launch} (hg : 0 < g)
    (hm : MeasurableSet S) (hS : ∀ᵐ q : Launch, q ∈ S) :
    ∀ᵐ q : Launch, 0 < q.1.1 → ∀ᵐ u : ℝ, u ∈ Ioo 0 (2*q.1.1) →
      matched {p | safe S g p} (forward g q u) := by
  let D := {p : Phase | safe S g p}
  have hd : MeasurableSet D := MeasurableSet.imp
    (measurableSet_lt measurable_const measurable_fst.snd) (hm.preimage (launch_meas g))
  have hv : ∀ᵐ p : Phase, p ∈ D := by
    refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume)
      (p := fun p : Phase => p ∈ D) hd).mpr ?_
    refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume)
      (p := fun p : ℝ × ℝ => ∀ᵐ v : V, (p,v) ∈ D) ?_).mpr ?_
    · simp only [ae_iff]
      exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) hd.compl)
        measurable_const
    refine Eventually.of_forall fun t => ?_
    exact Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (push_null hg hm hS t)
  refine pull_null hg (matched_meas hd) ?_
  refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume)
    (p := fun p : Phase => matched D p) (matched_meas hd)).mpr ?_
  have hs : ∀ᵐ j : ℝ × ℝ, ∀ᵐ v : V, (j,v) ∈ D :=
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) hv
  filter_upwards [hs] with j hj
  have hk : MeasurableSet {v : V | (j,v) ∈ D} :=
    hd.preimage (measurable_const.prodMk measurable_id)
  filter_upwards [collision_null hk hj] with v hv'
  exact ⟨hj,hv'⟩

theorem matched_equal {D : Set Phase} {j : ℝ × ℝ} {v : V}
    (hm : matched D (j,v)) (h : ∀ w : V, (j,w) ∈ D → F j.1 j.2 w = f j.1 j.2 w) :
    frequency (F j.1 j.2) v = frequency (f j.1 j.2) v ∧
      gain (F j.1 j.2) v = gain (f j.1 j.2) v := by
  constructor
  · apply integral_congr_ae
    filter_upwards [hm.1] with w hw
    rw [h w hw]
  apply integral_congr_ae
  filter_upwards [hm.2] with w hw
  apply integral_congr_ae
  filter_upwards [hw] with σ hσ
  change ‖v-w‖ * F j.1 j.2 (vPost v w σ.val) * F j.1 j.2 (wPost v w σ.val) = _
  rw [h _ hσ.1,h _ hσ.2]
  rfl

def collision_agrees (f F : Gas) (g : ℝ) (R : Launch → ℝ) (q : Launch) :=
  0 < q.1.1 → ∀ᵐ u : ℝ, u ∈ Ioo (start q) (R q) →
    let p := forward g q u
    frequency (F p.1.1 p.1.2) p.2 = frequency (f p.1.1 p.1.2) p.2 ∧
      gain (F p.1.1 p.1.2) p.2 = gain (f p.1.1 p.1.2) p.2

theorem collisions (hg : 0 < g) (hw : window I R)
    (h : ∀ᵐ q : Launch, traces f F g R q) :
    ∀ᵐ q : Launch, collision_agrees f F g R q := by
  obtain ⟨S,hm,hS,htr⟩ := full_set h
  filter_upwards [matched_full hg hm hS] with q hq ha
  filter_upwards [hq ha] with u hu hU
  obtain ⟨hu',ht⟩ := (hw q u).mp (Ioo_subset_Icc_self hU)
  have hpos : 0 < u := (le_max_left _ _).trans_lt hU.1
  have hend : u < 2*q.1.1 := by
    have hle := ((hw q (R q)).mp ⟨hU.1.le.trans hU.2.le,le_rfl⟩).1.2
    exact hU.2.trans_le hle
  have hx : 0 < height g q.1.1 u :=
    div_pos (mul_pos hpos (sub_pos.mpr hend)) (by positivity)
  have htime : g*((q.2+u)/g) ∈ I := by rwa [mul_div_cancel₀ _ hg.ne']
  apply matched_equal (hu ⟨hpos,hend⟩)
  intro w hsw
  exact on_safe hg hw htr ((forward g q u).1,w) htime hx hsw

end
end Column.Versions
