-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ConeBounds
public import Column.GeneralBounds
public import Column.EntropyInitial

@[expose] public section
namespace Column.ConeRate
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Versions
variable {f : Gas} {g θ m α p Q k c : ℝ}

/-- The lower bound of 12.1(v). Below the moment threshold the initial
power floor and local bounds suffice for p above seven. The other two
cases also use the pointwise lower estimate on the incoming cone. -/
theorem moment_lower (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f)
    (hp : 7 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hc : 0 < c) (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy 1 x v)^(-p/2) ≤ f 0 x v)
    (hk : 0 ≤ k) (hk' : k < p-5)
    (hs : 5+k ≤ Q → incoming_cone f 1 1 m p Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ENNReal.ofReal (C * (if Q < 5+k then t^(-(p-5-k)) else
        if Q = 5+k then t^(-(p-Q))*log t else t^(-(p-Q)))) ≤
        moment f 1 1 m t (momentWeight k) := by
  rcases lt_trichotomy Q (5+k) with h|h|h
  · obtain ⟨P,hP⟩ := hf 1 one_pos
    have hH := HTheorem.interval_entropy hP one_pos hp hm
    obtain ⟨C,hC,hh⟩ := HTheorem.local_moments hf (by linarith) ha hm hH hc h₀ hk hk'
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [ite_eq_left h]
    exact (ENNReal.ofReal_le_ofReal (hh t ht)).trans ENNReal.ofReal_toReal_le
  · simp only [ite_eq_right (not_lt.mpr h.ge),ite_eq_left h]
    exact borderline one_pos one_pos hk h (hs h.ge)
  simp only [ite_eq_right h.not_gt,ite_eq_right h.ne']
  exact strict one_pos one_pos hk h (hs h.le)

end
end Column.ConeRate
