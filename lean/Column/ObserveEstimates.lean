-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ObservedBounds

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

namespace Comparison

variable {G : Grid} {P Z : State} {m α q σ : ℝ} {u : History}

theorem estimates (h : Comparison G P Z m α q σ) (hq : 5 < q) :
    Cascade.Estimates (solutions m α q hq) (observe (fixed P)) (observe (fixed Z))
      (mean G P) := by
  refine ⟨?_,?_,?_,h.toBoxBounds.nonnegative_error,h.toBoxBounds.normalized,
    h.toBoxBounds.thin,?_,?_,?_⟩
  · exact (observe_nonneg (regular_fixed h.leading)).mpr (fun _ _ => h.main_nonneg)
  · exact (observe_nonneg (regular_fixed h.error)).mpr (fun _ _ => h.error_nonneg)
  · intro n w _ k a hp
    exact h.toBoxBounds.positive n _ hp
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨C,hC,hu'⟩ := h.first_bound u hu
    have hb := (h.within_iff (hu.regular hq) C C).mp hu'
    exact ⟨C,C,hC,fun x => (le_abs_self _).trans (hb x)⟩
  · intro ε hε
    obtain ⟨δ,hδ,hs⟩ := h.toPropagation.improve h.toBoxBounds ε hε
    refine ⟨δ,hδ,?_⟩
    rintro _ ⟨u,hu,rfl⟩ k a ha hk hf
    have hr := hu.regular hq
    have ho := observe_sub (h.regular_env k a) hr
    rw [h.observe_env] at ho
    rw [← ho] at hf
    obtain ⟨b,hb,hb'⟩ := hs _ (h.gap hq hu ha hk) hf
    refine ⟨b,hb,?_⟩
    have he := (observe_le (h.regular_env δ (-b)) ((h.regular_env k a).sub hr)).mpr
      (show pastLe _ _ from by
        intro t ht
        filter_upwards [hb' t ht] with z hz
        simpa only [envelope,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,sub_eq_add_neg,
          fixed] using hz)
    rw [h.observe_env,ho,neg_smul,← sub_eq_add_neg] at he
    exact he
  · intro x
    obtain ⟨C,hC,hc⟩ := h.uniform_obs hq x
    refine ⟨C,hC,?_⟩
    rintro _ ⟨u,hu,rfl⟩ a ha hw
    apply hc u hu a ha
    rw [h.within_iff (hu.regular hq) 1 a]
    simpa only [one_mul] using hw

theorem remainder_iff (h : Comparison G P Z m α q σ) (hu : Regular u) (ε a : ℝ) :
    within (u-fixed P) P Z ε a ↔
      Cascade.remainder (observe (fixed P)) (observe (fixed Z)) (observe u) ε a := by
  rw [h.within_iff (hu.sub (regular_fixed h.leading)) ε a,
    observe_sub hu (regular_fixed h.leading)]
  rfl

theorem final_obs (h : Comparison G P Z m α q σ) (hq : 5 < q)
    (hf : finalEstimate m α q P Z) (w : Window → ℝ)
    (hw : w ∈ solutions m α q hq)
    (he : Cascade.amplitude (observe (fixed P)) (observe (fixed Z)) w = 1) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧
      Cascade.lastFlight (observe (fixed P)) (observe (fixed Z)) w K δ := by
  obtain ⟨u,hu,rfl⟩ := hw
  have hr := hu.regular hq
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 ≤ a ∧ within (u-fixed P) P Z ε a := by
    intro ε hε
    obtain ⟨a,ha,ht⟩ := (h.estimates hq).enclose (u := observe u) ⟨u,hu,rfl⟩ hε
    rw [he] at ht
    refine ⟨a,ha,(h.remainder_iff hr ε a).mpr ?_⟩
    simpa only [one_mul,Cascade.remainder] using ht
  obtain ⟨K,δ,hK,hδ,hδ',hs⟩ := hf u hu hsmall
  refine ⟨K,δ,hK,hδ,hδ',fun ε hε hε' a ha hrem x => Or.inr ?_⟩
  exact (h.remainder_iff hr ε _).mp
    (hs ε hε hε' a ha ((h.remainder_iff hr ε a).mpr hrem)) x

end Comparison

end
end Column.Ancient
