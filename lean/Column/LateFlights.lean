-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ReturnError
public import Column.ChooseTimes

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {m α p R δ : ℝ}

theorem contacts_small (h : lateFlux f m) (R : ℝ) (k : ℕ) :
    ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ a : ℝ, a ≤ R →
      ∀ᵐ d : ℝ, T ≤ d → contacts f m a k d ≤ δ := by
  induction k with
  | zero =>
    intro δ hδ
    exact ⟨0,fun a _ => Eventually.of_forall fun _ _ => hδ.le⟩
  | succ k ih =>
    intro δ hδ
    obtain ⟨U,hU⟩ := ih _ (half_pos hδ)
    obtain ⟨W,hW⟩ := h _ (half_pos hδ)
    refine ⟨max (U+2*R) W,fun a ha => ?_⟩
    filter_upwards [(measurePreserving_sub_right volume (2*a)).quasiMeasurePreserving.ae
      (hU a ha),hW] with d hd hw ht
    obtain ⟨h1,h2⟩ := max_le_iff.mp ht
    exact (add_le_add (hd (by linarith)) (hw h2)).trans_eq (add_halves δ)

theorem late_flights (hf : Solution f 1 1 α p) (hm : 0 < m)
    (h : flightGrowth f m) (hj : lateFlux f m) (hδ : 0 < δ) (hR : 1 ≤ R) :
    ∀ᶠ t : ℝ in atTop,
      ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ, u ∈ Ioo 0 (2*a) →
        1+2*shell a y z ≤ R^2 →
        |f t (height 1 a u) (vel a y z u) - barometric m 1 1 (shell a y z)| ≤ δ := by
  obtain ⟨k,hk⟩ := contacts_bound hf hm h (half_pos hδ)
  obtain ⟨T,_,hT⟩ := hk R hR
  obtain ⟨U,hU⟩ := contacts_small hj R k _ (half_pos hδ)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (U+2*R)] with t ht ht'
  filter_upwards [hT] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  by_cases hE : 1+2*shell a y z ≤ R^2
  · have hR' : a ≤ R := by
      unfold shell at hE
      nlinarith [sq_nonneg y,sq_nonneg z]
    filter_upwards [ae_reflect (hz hE) t,ae_reflect (hU a hR') t] with u hu hu' hi _
    have hh := hu u ⟨hi.1.le,hi.2.le⟩ (by rwa [sub_add_cancel])
    have he := hh.trans ((add_le_add le_rfl (hu' (by linarith [hi.2]))).trans_eq (add_halves δ))
    simpa only [deviation,traceVal,slice,sub_add_cancel,div_one] using he
  exact Eventually.of_forall fun _ _ hh => (hE hh).elim

end
end Column.WallDecay
