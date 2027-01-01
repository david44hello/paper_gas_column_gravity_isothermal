-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Regularize
public import Column.PushNull

@[expose] public section
namespace Column.Versions
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

/-- I is the allowed range of g times the physical time. The two cases
are the full half-line and a finite interval. -/
def window (I : Set ℝ) (R : Launch → ℝ) :=
  ∀ q u, u ∈ Icc (start q) (R q) ↔ u ∈ Icc 0 (2*q.1.1) ∧ q.2+u ∈ I

theorem window_full : window (Ici 0) fullEnd := by
  intro q u
  simp only [start,fullEnd,mem_Icc,max_le_iff,mem_Ici]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃⟩ <;> exact ⟨⟨h₁,by linarith⟩,by linarith⟩

theorem window_end (T : ℝ) : window (Icc 0 T) (endAt T) := by
  intro q u
  simp only [start,endAt,mem_Icc,max_le_iff,le_min_iff]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨h₁,by linarith⟩,by linarith,by linarith⟩

theorem start_ne_full : ∀ᵐ q : Launch, 0 < q.1.1 → start q ≠ fullEnd q := by
  refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume)
    (p := fun q : Launch => 0 < q.1.1 → start q ≠ fullEnd q)
    (MeasurableSet.imp (measurableSet_lt measurable_const measurable_fst.fst)
       (measurableSet_eq_fun start_meas fullEnd_meas).compl)).mpr ?_
  refine Eventually.of_forall fun a => ?_
  filter_upwards [show ∀ᵐ d : ℝ, d ≠ -2*a.1 by simp [ae_iff]] with d hd
  change 0 < a.1 → max 0 (-d) ≠ 2*a.1
  intro ha
  rcases le_total 0 (-d) with h|h
  · rw [max_eq_right h]; intro he; apply hd; linarith
  rw [max_eq_left h]
  linarith

theorem start_ne_end {T : ℝ} (hT : 0 < T) :
    ∀ᵐ q : Launch, 0 < q.1.1 → start q ≠ endAt T q := by
  refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume)
    (p := fun q : Launch => 0 < q.1.1 → start q ≠ endAt T q)
    (MeasurableSet.imp (measurableSet_lt measurable_const measurable_fst.fst)
       (measurableSet_eq_fun start_meas (endAt_meas T)).compl)).mpr ?_
  refine Eventually.of_forall fun a => ?_
  filter_upwards [show ∀ᵐ d : ℝ, d ≠ -2*a.1 by simp [ae_iff],
    show ∀ᵐ d : ℝ, d ≠ T by simp [ae_iff]] with d hd hd'
  change 0 < a.1 → max 0 (-d) ≠ min (2*a.1) (T-d)
  intro ha
  rcases le_total 0 (-d) with h|h <;> rcases le_total (2*a.1) (T-d) with h'|h'
  · rw [max_eq_right h,min_eq_left h']; intro he; apply hd; linarith
  · rw [max_eq_right h,min_eq_right h']; linarith
  · rw [max_eq_left h,min_eq_left h']; linarith
  rw [max_eq_left h,min_eq_right h']
  intro he
  apply hd'
  linarith

variable {f F : Gas} {g : ℝ} {R : Launch → ℝ} {I : Set ℝ} {S : Set Launch}

/-- A common Borel set of good labels controls all times. -/
theorem on_safe (hg : 0 < g) (hw : window I R)
    (htr : ∀ q ∈ S, traces f F g R q)
    (p : Phase) (ht : g*p.1.1 ∈ I) (hx : 0 < p.1.2) (hs : safe S g p) :
    state F p = state f p := by
  obtain ⟨ha,hu⟩ := in_flight hg p hx
  have htime : (launch g p).2+phaseTime g p ∈ I := by
    change g*p.1.1 - phaseTime g p + phaseTime g p ∈ I
    simpa only [sub_add_cancel] using ht
  have he := htr _ (hs hx) ha _ ((hw _ _).mpr ⟨Ioo_subset_Icc_self hu,htime⟩)
  rwa [phase_inverse hg p hx.le] at he

theorem fixed_time (hg : 0 < g) (hw : window I R)
    (h : ∀ᵐ q : Launch, traces f F g R q) (t : ℝ) (ht : g*t ∈ I) :
    val F t =ᵐ[space] val f t := by
  obtain ⟨S,hm,hS,htr⟩ := full_set h
  have he := push_null hg hm hS t
  have hsp : space ≤ (volume : Measure (ℝ × V)) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hx : ∀ᵐ z ∂space, 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ae_mono hsp he,hx] with z hz hz'
  exact on_safe hg hw htr ((t,z.1),z.2) ht hz' hz

end
end Column.Versions
