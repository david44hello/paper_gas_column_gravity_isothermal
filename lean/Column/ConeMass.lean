-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RateStart
public import Column.ConeMoment

@[expose] public section
namespace Column.ConeRate
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Versions
variable {f : Gas} {g θ m α p Q k c : ℝ}

theorem from_floor (hg : 0 < g) (hθ : 0 < θ)
    (hfloor : ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 1 ≤ t → D*t^(-(p-5)) ≤ comparison f g θ m t)
    (hs : 5 ≤ Q → incoming_cone f g θ m p Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ENNReal.ofReal (C *
      (if Q < 5 then t^(-(p-5)) else
        if Q = 5 then t^(-(p-5))*log t else t^(-(p-Q)))) ≤ physicalDistance f g θ m t := by
  obtain ⟨D,hD,hd⟩ := hfloor
  have hbase : ∀ t : ℝ, 1 ≤ t → ENNReal.ofReal (D*t^(-(p-5))) ≤ physicalDistance f g θ m t :=
    fun t ht => (ENNReal.ofReal_le_ofReal (hd t ht)).trans ENNReal.ofReal_toReal_le
  rcases lt_trichotomy Q 5 with h|h|h
  · simp only [ite_eq_left h]
    exact ⟨D,hD,fun t ht => hbase t (by linarith)⟩
  · subst Q
    have hx := borderline hg hθ (le_refl (0:ℝ)) (by norm_num : (5:ℝ) = 5+0)
      (hs le_rfl)
    have he := extend_rate (le_refl (5:ℝ)) hD hbase (by
      simpa [physicalDistance,moment,momentWeight] using hx)
    simpa using he
  have hx := strict hg hθ (le_refl (0:ℝ)) (by linarith : 5+0 < Q)
    (hs h.le)
  have he := extend_rate h.le hD hbase (by
    simpa [physicalDistance,moment,momentWeight,h.ne'] using hx)
  simpa [h.not_gt,h.ne'] using he

/-- Theorem 1.7, the three lower rates as functions of the given critical
exponent. The heavy and critical cases require the incoming cone estimate. -/
theorem mass_lower (hg : 0 < g) (hθ : 0 < θ)
    (hf : ∀ T : ℝ, 0 < T → ∃ P, Column.Units.PhysicalLocal T g θ α p P f)
    (hp : 7 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hc : 0 < c) (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy g x v/θ)^(-p/2) ≤ f 0 x v)
    (hs : 5 ≤ Q → incoming_cone f g θ m p Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ENNReal.ofReal (C *
      (if Q < 5 then t^(-(p-5)) else
        if Q = 5 then t^(-(p-5))*log t else t^(-(p-Q)))) ≤ physicalDistance f g θ m t := by
  exact from_floor hg hθ (HTheorem.local_light hg hθ hf hp ha hm hc h₀) hs

end
end Column.ConeRate
