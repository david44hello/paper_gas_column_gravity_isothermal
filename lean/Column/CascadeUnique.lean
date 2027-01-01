-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CascadeError

@[expose] public section
namespace Column.Cascade
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {X : Type} {S : Submodule ℝ (X → ℝ)} {P Z : X → ℝ}
  {B : ℕ → (X → ℝ) →ₗ[ℝ] ℝ} {u v : X → ℝ} {a b k r : ℝ}

def unitProfile (S : Submodule ℝ (X → ℝ)) (P Z u : X → ℝ) :=
  u ∈ S ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x - P x| ≤ C*Z x

theorem Estimates.unit (h : Estimates S P Z B) (hu : unitProfile S P Z u) :
    amplitude P Z u = 1 := by
  obtain ⟨hu,C,hC,hb⟩ := hu
  apply le_antisymm
  · refine csInf_le (h.lower hu) ⟨C,hC,fun x => ?_⟩
    linarith [(abs_le.mp (hb x)).2]
  have hn : amplitude P Z (-u) ≤ -1 := by
    refine csInf_le (h.lower (S.neg_mem hu)) ⟨C,hC,fun x => ?_⟩
    rw [Pi.neg_apply]
    linarith [(abs_le.mp (hb x)).1]
  rwa [h.negative hu,neg_le_neg_iff] at hn

/-- The one-dimensionality and asymptotic error conclusions of the
cascade argument, given the analytic estimates and a nonzero limit. -/
theorem classify (h : Estimates S P Z B) (hn : ∃ w ∈ S, w ≠ 0)
    (hf : ∀ w ∈ S, amplitude P Z w = 1 →
      ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ lastFlight P Z w K δ) :
    ∃ v, unitProfile S P Z v ∧
      (∀ w, unitProfile S P Z w → w = v) ∧
      (∀ w ∈ S, w = amplitude P Z w • v) ∧
      ∀ σ : X → X, (∀ x, P (σ x) = P x) → (∀ x, Z (σ x) = Z x) →
        (∀ w ∈ S, w ∘ σ ∈ S) → ∀ w ∈ S, w ∘ σ = w := by
  obtain ⟨u,hu,hne⟩ := hn
  obtain ⟨v,⟨hv,he⟩,hunique⟩ := h.normalize hu hne
  obtain ⟨K,δ,hK,hd,hd',hb⟩ := hf v hv he
  exact ⟨v,⟨hv,K/δ,by positivity,h.sharp hv he hK hd hd' hb⟩,
    fun w hw => hunique _ ⟨hw.1,h.unit hw⟩,
    fun _ hw => h.multiple hw hv he,
    fun _ hP hZ hs w hw => h.stationary hP hZ hw (hs _ hw)⟩

end
end Column.Cascade
