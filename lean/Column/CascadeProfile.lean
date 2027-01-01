-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.OpenMember
public import Column.FastIdentification
public import Column.CommonProfile

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {G : Grid} {P Z D E : State} {m α q σ τ : ℝ} {u : History}

theorem normalized.asymptotic (hd : normalized m α q P Z D) (hz : fastError q σ Z) :
    asymptotic q σ P D := by
  obtain ⟨A,hA,ha⟩ := hd.2
  obtain ⟨B,hB,hb⟩ := hz
  refine ⟨A*B,by positivity,?_⟩
  filter_upwards [ha,hb] with z h₁ h₂
  exact (h₁.trans (mul_le_mul_of_nonneg_left h₂ hA)).trans_eq (by ring)

theorem stationary.multiple (hs : stationary m α q E)
    (hmul : ∀ v, Member m α q v → ∃ k : ℝ, pastEq v (k • fixed D)) :
    ∃ k : ℝ, E =ᵐ[space] k • D := by
  obtain ⟨v,hv,hv'⟩ := hs
  obtain ⟨k,hk⟩ := hmul _ hv
  exact ⟨k,(hv' 0 le_rfl).symm.trans (hk 0 le_rfl)⟩

theorem same_asymptotic (hD : normalized m α q P Z D) (hs : 0 < σ) (hz : fastError q σ Z)
    (hl : falling q (u 0)) (hu : Member m α q u)
    (hmul : ∀ v, Member m α q v → ∃ k : ℝ, pastEq v (k • fixed D))
    (ht : 0 < τ) (he : stationary m α q E) (hw : asymptotic q τ P E) :
    E =ᵐ[space] D := by
  let W : State := fun z => |E z - P z|
  have hE : normalized m α q P W E := by
    refine ⟨he,1,zero_le_one,Eventually.of_forall fun z => ?_⟩
    exact le_of_eq (one_mul (W z)).symm
  obtain ⟨k,hk⟩ := he.multiple hmul
  obtain ⟨b,hb⟩ := hmul _ hu
  have heq := exponent_fixed (W := W) (b := b) hD hE hs ht hz hw hl (hb 0 le_rfl) hk
  simpa only [heq,one_smul] using hk

/-- Classification on the open past and uniqueness at zero mass for every
positive remainder exponent with the same leading profile P.
Existence is established for the exponent σ of the input profile Z. -/
theorem cascade_profile (hm : 0 < m) (hq : 5 < q)
    (seed : ∃ f p, GasData f m α p q)
    (h : Comparison G P Z m α q σ) (hf : finalEstimate m α q P Z)
    (hz : fastError q σ Z) :
    ∃ D : State, stationary m α q D ∧ (∫ z, D z ∂space) = 0 ∧
      0 < Shape.size D ∧ asymptotic q σ P D ∧
      (∀ τ : ℝ, 0 < τ → ∀ E : State, stationary m α q E →
        asymptotic q τ P E → E =ᵐ[space] D) ∧
      ∀ u, OpenMember m α q u → ∃ k : ℝ, ∀ t : ℝ, t < 0 → u t =ᵐ[space] k • D := by
  obtain ⟨f,p,hg⟩ := seed
  obtain ⟨_,v,_,hv,hv',_⟩ := hg.cluster hm hq _ tendsto_natCast_atTop_atTop
  obtain ⟨D,hD,_,hmul⟩ := classify h hq hf ⟨v,hv,fun he => hv'.not_zero (he 0 le_rfl)⟩
  exact ⟨D,hD.1,hD.1.mass_zero,normalized.pos h hq hD,hD.asymptotic hz,
    fun _ ht _ he hw => same_asymptotic hD h.gain hz hv' hv hmul ht he hw,
    fun _ hu => hu.multiple h hq hmul⟩

end
end Column.Ancient
