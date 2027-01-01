-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CollisionVersion
public import Column.BoundaryVersion

@[expose] public section
namespace Column.Versions
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

variable {f F : Gas} {g θ α : ℝ} {I : Set ℝ} {R : Launch → ℝ}

theorem transfer_segment {q : Launch} (ha : 0 < q.1.1)
    (he : traces f F g R q) (hc : collision_agrees f F g R q)
    {l r : ℝ} (hl : start q ≤ l) (hlr : l ≤ r) (hr : r ≤ R q)
    (h : segment f g q l r) : segment F g q l r := by
  let A (k : Gas) := traceVal k g q.1.1 q.1.2.1 q.1.2.2 q.2
  have heq : EqOn (A f) (A F) (uIcc l r) := by
    rw [uIcc_of_le hlr]
    intro u hu
    exact (he ha u ⟨hl.trans hu.1,hu.2.trans hr⟩).symm
  refine ⟨h.1.congr heq,?_⟩
  filter_upwards [h.2,hc ha,show ∀ᵐ u : ℝ, u ≠ l by simp [ae_iff],
    show ∀ᵐ u : ℝ, u ≠ r by simp [ae_iff]] with u hd hcol hul hur hu
  have hd' := hd hu
  have hut := hu
  rw [uIcc_of_le hlr] at hut
  have hi : u ∈ Ioo l r :=
    ⟨lt_of_le_of_ne hut.1 (Ne.symm hul),lt_of_le_of_ne hut.2 hur⟩
  have hnear : A F =ᶠ[𝓝 u] A f := by
    filter_upwards [isOpen_Ioo.mem_nhds hi] with v hv
    exact (heq (by rw [uIcc_of_le hlr]; exact Ioo_subset_Icc_self hv)).symm
  have hh := hcol ⟨hl.trans_lt hi.1,hi.2.trans_le hr⟩
  let a := q.1.1
  let y := q.1.2.1
  let z := q.1.2.2
  let d := q.2
  have h₁ : loss F g a y z d u = loss f g a y z d u := hh.1
  have h₂ : gain (slice F g a d u) (vel a y z u) =
      gain (slice f g a d u) (vel a y z u) := hh.2
  change HasDerivAt (A F)
    ((gain (slice F g a d u) (vel a y z u) - loss F g a y z d u * A F u)/g) u
  rw [h₂,h₁,hnear.eq_of_nhds]
  exact hd'.congr_of_eventuallyEq hnear

theorem Flow.continuous (hf : Flow f g θ α I) (hw : window I R) :
    ∀ᵐ q : Launch, 0 < q.1.1 → start q < R q →
      ContinuousOn (fun u => state f (forward g q u)) (Icc (start q) (R q)) := by
  filter_upwards [hf.paths] with q hq ha hl
  have h₁ := (hw q (start q)).1 ⟨le_rfl,hl.le⟩
  have h₂ := (hw q (R q)).1 ⟨hl.le,le_rfl⟩
  have hac := ((hq ha).2 _ _ h₁.1.1 hl.le h₂.1.2 h₁.2 h₂.2).1.continuousOn
  rwa [uIcc_of_le hl.le] at hac

theorem Flow.borel (hf : Flow f g θ α I) (hg : 0 < g) (hw : window I R)
    (hr : Measurable R) (hle : ∀ q, R q ≤ 2*q.1.1)
    (hne : ∀ᵐ q : Launch, 0 < q.1.1 → start q ≠ R q) :
    ∃ F : Gas, Measurable (state F) ∧ (∀ t x v, 0 ≤ F t x v) ∧
      (∀ t : ℝ, g*t ∈ I → val F t =ᵐ[space] val f t) ∧
      ∀ᵐ q : Launch, pathLaw F g θ α I q := by
  obtain ⟨F,hF,hn,htr⟩ := regularize hg hr hle hf.measurable hf.nonneg hne (hf.continuous hw)
  refine ⟨F,hF,hn,fixed_time hg hw htr,?_⟩
  filter_upwards [hf.paths,htr,collisions hg hw htr,
    wall_transfer (θ := θ) (α := α) hw htr] with q hq htrace hcol hwall ha
  refine ⟨fun ht => hwall ha ht ((hq ha).1 ht),?_⟩
  intro l r hl hlr hr ht hs
  have hl' := (hw q l).2 ⟨⟨hl,hlr.trans hr⟩,ht⟩
  have hr' := (hw q r).2 ⟨⟨hl.trans hlr,hr⟩,hs⟩
  exact transfer_segment ha htrace hcol hl'.1 hlr hr'.2 ((hq ha).2 l r hl hlr hr ht hs)

end
end Column.Versions
