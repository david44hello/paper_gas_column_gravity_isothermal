-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FixedTime
public import Column.ContactNull

@[expose] public section
namespace Column.Versions
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

variable {f F : Gas} {g θ α : ℝ} {R : Launch → ℝ} {I : Set ℝ} {S : Set Launch}

theorem traced {q : Launch} (hw : window I R) (h : traces f F g R q)
    (ha : 0 < q.1.1) (u : ℝ) (hu : u ∈ Icc 0 (2*q.1.1)) (ht : q.2 + u ∈ I) :
    traceVal F g q.1.1 q.1.2.1 q.1.2.2 q.2 u =
    traceVal f g q.1.1 q.1.2.1 q.1.2.2 q.2 u :=
  h ha _ ((hw q u).2 ⟨hu,ht⟩)

theorem prior_good (hm : MeasurableSet S) (h : ∀ᵐ q : Launch, q ∈ S) :
    ∀ᵐ q : Launch, (q.1,q.2-2*q.1.1) ∈ S := by
  have hp : ∀ᵐ a : Ray, ∀ᵐ d : ℝ, (a,d) ∈ S :=
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) h
  have hmeas : Measurable (fun q : Launch => (q.1,q.2-2*q.1.1)) := by fun_prop
  refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume)
    (p := fun q : Launch => (q.1,q.2-2*q.1.1) ∈ S) (hm.preimage hmeas)).2 ?_
  filter_upwards [hp] with a ha
  exact (measurePreserving_sub_right volume (2*a.1)).quasiMeasurePreserving.ae ha

theorem landing (hw : window I R) (htr : ∀ q ∈ S, traces f F g R q)
    (d : ℝ) (ht : d ∈ I) (v : V) (hv : v 0 < 0)
    (hs : ((-(v 0),v 1,v 2),d + 2*v 0) ∈ S) :
    F (d/g) 0 v = f (d/g) 0 v := by
  let a := -(v 0)
  have ha : 0 < a := neg_pos.mpr hv
  have hd : d+2*v 0 + 2*a = d := by unfold a; ring
  have he := traced hw (htr _ hs) ha (2*a) ⟨by positivity,le_rfl⟩ (by rwa [hd])
  change traceVal F g a (v 1) (v 2) (d+2*v 0) (2*a) =
    traceVal f g a (v 1) (v 2) (d+2*v 0) (2*a) at he
  have heq : vel a (v 1) (v 2) (2*a) = v := by
    unfold vel
    rw [show a-2*a = v 0 by unfold a; ring]
    ext i
    fin_cases i <;> rfl
  have hz : height g a (2*a) = 0 := by simp [height]
  simpa only [traceVal,slice,hd,heq,hz] using he

theorem wall_transfer (hw : window I R) (h : ∀ᵐ q : Launch, traces f F g R q) :
    ∀ᵐ q : Launch, 0 < q.1.1 → q.2 ∈ I →
      Wall f g θ α q.1.1 q.1.2.1 q.1.2.2 q.2 →
      Wall F g θ α q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  obtain ⟨S,hm,hS,htr⟩ := full_set h
  have hflux : ∀ᵐ q : Launch, ∀ᵐ v : V, v 0 < 0 →
      ((-(v 0),v 1,v 2),q.2 + 2*v 0) ∈ S :=
    Measure.quasiMeasurePreserving_snd.ae (wall_null hm hS)
  filter_upwards [hS,prior_good hm hS,hflux] with q hq hprev hvel ha ht hwf hd
  have hout : outgoing θ (F (q.2/g) 0) = outgoing θ (f (q.2/g) 0) := by
    have hi : (∫ v in {v : V | v 0 < 0}, |v 0| * F (q.2/g) 0 v) =
        ∫ v in {v : V | v 0 < 0}, |v 0| * f (q.2/g) 0 v := by
      apply integral_congr_ae
      have hmv : MeasurableSet {v : V | v 0 < 0} := measurableSet_lt (by fun_prop) measurable_const
      filter_upwards [ae_restrict_of_ae hvel,ae_restrict_mem hmv] with v hv hv'
      rw [landing hw htr _ ht v hv' (hv hv')]
    funext v
    unfold outgoing
    rw [hi]
  have h₁ := traced hw (htr q hq) ha 0 ⟨le_rfl,by positivity⟩ (by simpa using ht)
  have h₂ := traced hw (htr _ hprev) ha (2*q.1.1) ⟨by positivity,le_rfl⟩
    (by simpa using ht)
  dsimp only at h₂
  rw [h₁,h₂,hout]
  exact hwf hd

end
end Column.Versions
