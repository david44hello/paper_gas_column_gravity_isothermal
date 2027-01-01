-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CascadeInjective

@[expose] public section
namespace Column.Cascade
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {X : Type} {S : Submodule ℝ (X → ℝ)} {P Z : X → ℝ}
  {B : ℕ → (X → ℝ) →ₗ[ℝ] ℝ} {u v : X → ℝ} {a b k r : ℝ}

theorem Estimates.shift_bound (h : Estimates S P Z B)
    {σ : X → X} (hP : ∀ x, P (σ x) = P x) (hZ : ∀ x, Z (σ x) = Z x)
    (hu : u ∈ S) (hv : u ∘ σ ∈ S) : amplitude P Z (u ∘ σ) ≤ amplitude P Z u := by
  apply le_csInf (h.first _ hu)
  rintro k ⟨a,ha,hk⟩
  refine csInf_le (h.lower hv) ⟨a,ha,fun x => ?_⟩
  simpa only [hP,hZ,Function.comp_apply] using hk (σ x)

theorem Estimates.stationary (h : Estimates S P Z B)
    {σ : X → X} (hP : ∀ x, P (σ x) = P x) (hZ : ∀ x, Z (σ x) = Z x)
    (hu : u ∈ S) (hv : u ∘ σ ∈ S) : u ∘ σ = u := by
  apply h.unique hv hu
  refine le_antisymm (h.shift_bound hP hZ hu hv) ?_
  have hh : amplitude P Z (-(u ∘ σ)) ≤ amplitude P Z (-u) :=
    h.shift_bound hP hZ (S.neg_mem hu) (S.neg_mem hv)
  rwa [h.negative hv,h.negative hu,neg_le_neg_iff] at hh

theorem Estimates.normalize (h : Estimates S P Z B) (hu : u ∈ S) (hne : u ≠ 0) :
    ∃! v, v ∈ S ∧ amplitude P Z v = 1 := by
  let r := amplitude P Z u
  have hr : r ≠ 0 := fun he => hne (h.vanish hu he)
  have hv := S.smul_mem r⁻¹ hu
  have hd : amplitude P Z (r⁻¹ • u) = 1 := by
    refine tendsto_nhds_unique (h.means hv) ?_
    have hl := (h.means hu).const_mul r⁻¹
    simpa only [map_smul,smul_eq_mul,show amplitude P Z u = r from rfl,inv_mul_cancel₀ hr] using hl
  exact ⟨_,⟨hv,hd⟩,fun v hv' => h.unique hv'.1 hv (hv'.2.trans hd.symm)⟩

/-- A lower bound in far boxes forces a positive multiple in the
shape problem by convergence of the normalized means. -/
theorem Estimates.positive_multiple (h : Estimates S P Z B) (hu : u ∈ S) (hv : v ∈ S)
    (he : amplitude P Z v = 1) (ha : 0 < a) (hb : ∃ᶠ n in atTop, a ≤ B n u) :
    ∃ k : ℝ, 0 < k ∧ u = k • v := by
  refine ⟨_,lt_of_lt_of_le ha ?_,h.multiple hu hv he⟩
  by_contra! hlo
  exact hb ((h.means hu).eventually (gt_mem_nhds hlo) |>.mono fun _ hx => not_le.mpr hx)

end
end Column.Cascade
