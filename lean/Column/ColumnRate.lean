-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CriticalMass
public import Column.ConeMass
public import Column.RateUpper

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ a p c : ℝ}

/-- Theorem 1.7 for a locally bounded gas of finite positive initial mass. The pointwise
upper bounds are hypotheses. -/
theorem column_upper (hg : 0 < g) (hθ : 0 < θ)
    (_hf : ∀ T : ℝ, 0 < T → ∃ P, Column.Units.PhysicalLocal T g θ a p P f)
    (ha : a ∈ Ioc (0:ℝ) 1) (hp : 6 < p)
    (hm : 0 < initialMass f)
    (hs : Rates.Pointwise f g θ (initialMass f) p (qStar (slabRadius a (initialMass f)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      physicalDistance f g θ (initialMass f) t ≤
        ENNReal.ofReal (C * decay slabRadius a (initialMass f) p t) := by
  obtain ⟨_,hl,he⟩ := (critical_mass ha).2 _ hm
  simp only [decay,hl,he]
  exact Rates.mass_upper hg hθ hp
    (radius_laws.curve _ ha _ hm).root.1.2 hs

/-- Theorem 1.7, lower bounds by mass regime. At and above the
critical mass this requires the incoming estimate in physical units. -/
theorem column_lower (hg : 0 < g) (hθ : 0 < θ)
    (hf : ∀ T : ℝ, 0 < T → ∃ P, Column.Units.PhysicalLocal T g θ a p P f)
    (hp : 7 < p) (ha : a ∈ Ioc (0:ℝ) 1)
    (hm : 0 < initialMass f)
    (hc : 0 < c) (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy g x v/θ)^(-p/2) ≤ f 0 x v)
    (hs : mCrit slabRadius a ≤ initialMass f →
      ConeRate.incoming_cone f g θ (initialMass f) p (qStar (slabRadius a (initialMass f)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      ENNReal.ofReal (C * decay slabRadius a (initialMass f) p t) ≤
        physicalDistance f g θ (initialMass f) t := by
  obtain ⟨_,hl,he⟩ := (critical_mass ha).2 _ hm
  simp only [decay,hl,he]
  exact ConeRate.mass_lower hg hθ hf hp ha hm hc h₀ (fun ht =>
    hs (le_of_not_gt fun hn => (hl.mp hn).not_ge ht))

end
end Column.Slab
