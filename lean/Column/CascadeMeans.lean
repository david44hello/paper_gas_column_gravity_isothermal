-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CascadeData

@[expose] public section
namespace Column.Cascade
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {X : Type} {S : Submodule ℝ (X → ℝ)} {P Z : X → ℝ}
  {B : ℕ → (X → ℝ) →ₗ[ℝ] ℝ} {u v : X → ℝ} {a b k r : ℝ}

theorem Estimates.mean_bound (h : Estimates S P Z B) (hn : ℕ)
    (hw : u ∈ S) (hu : upper P Z u k a) : B hn u ≤ k + a*B hn Z := by
  have hh := h.positive hn u hw k a (fun x =>
    sub_nonneg.mpr (hu x))
  simpa [h.normalized,sub_nonneg] using hh

theorem Estimates.separate (h : Estimates S P Z B) (hw : u ∈ S) (hu : k ∈ slopes P Z u)
    (hv : r ∈ slopes P Z (-u)) : -r ≤ k := by
  obtain ⟨a,_,ha⟩ := hu
  obtain ⟨b,_,hb⟩ := hv
  have hs := (tendsto_const_nhds (x := k)).add (h.thin.const_mul a)
  have ht := (tendsto_const_nhds (x := r)).add (h.thin.const_mul b)
  by_contra! hh
  obtain ⟨n,hn⟩ := ((hs.add ht).eventually
    (gt_mem_nhds (show k + a*0 + (r + b*0) < 0 by linarith))).exists
  have h₁ := h.mean_bound n hw ha
  have h₂ := h.mean_bound n (S.neg_mem hw) hb
  rw [map_neg] at h₂
  change k + a * B n Z + (r + b * B n Z) < 0 at hn
  linarith

theorem Estimates.lower (h : Estimates S P Z B) (hu : u ∈ S) :
    BddBelow (slopes P Z u) := by
  obtain ⟨r,hr⟩ := h.first _ (S.neg_mem hu)
  exact ⟨-r,fun _ hk => h.separate hu hk hr⟩

theorem Estimates.approx (h : Estimates S P Z B) (hu : u ∈ S) (hb : amplitude P Z u < b) :
    ∃ k a : ℝ, k < b ∧ 0 ≤ a ∧ upper P Z u k a := by
  obtain ⟨k,⟨a,ha,hk⟩,hl⟩ := exists_lt_of_csInf_lt (h.first _ hu) hb
  exact ⟨k,a,hl,ha,hk⟩

end
end Column.Cascade
