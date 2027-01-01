-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThreeCases

@[expose] public section
namespace Column.Rates
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ m p Q k : ℝ}

/-- Theorem 12.1(iv) from the three pointwise bounds in (i)–(iii).
The equality case has the logarithm even at k = 0. -/
theorem moment_upper (hg : 0 < g) (hθ : 0 < θ) (hp : 6 < p) (hQ : Q < 6)
    (hs : Pointwise f g θ m p Q) (hk : 0 ≤ k) (hk' : k < p-5) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      moment f g θ m t (momentWeight k) ≤ ENNReal.ofReal (C *
        (if Q < 5+k then t^(-(p-5-k)) else
          if Q = 5+k then t^(-(p-Q))*log t else t^(-(p-Q)))) := by
  by_cases h : Q < 5+k
  · simp only [ite_eq_left h]
    rcases hk.eq_or_lt with he|hk
    · subst k
      simpa using light_mass hg hθ hp hs (by linarith : Q < 5)
    exact above hg hθ hs hk hk' h
  have h₁ : ¬ 0 < 5+k-Q := by linarith
  have h₂ : 5+k-Q = 0 ↔ Q = 5+k := by constructor <;> intro <;> linarith
  simpa only [scale,ite_eq_right h₁,ite_eq_right h,h₂] using
    heavy_moment hg hθ hs hk (le_of_not_gt h) (hQ.trans hp)

/-- The three mass-distance upper rates of Theorem 1.7, conditional on the
pointwise estimates at the specified exponent Q. -/
theorem mass_upper (hg : 0 < g) (hθ : 0 < θ) (hp : 6 < p) (hQ : Q < 6)
    (hs : Pointwise f g θ m p Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → physicalDistance f g θ m t ≤ ENNReal.ofReal (C *
      (if Q < 5 then t^(-(p-5)) else
        if Q = 5 then t^(-(p-5))*log t else t^(-(p-Q)))) := by
  obtain ⟨C,hC,h⟩ := moment_upper hg hθ hp hQ hs le_rfl (by linarith : (0:ℝ) < p-5)
  refine ⟨C,hC,fun t ht => ?_⟩
  by_cases he : Q = 5
  · subst Q
    simpa [physicalDistance,moment,momentWeight] using h t ht
  simpa [physicalDistance,moment,momentWeight,he] using h t ht

end
end Column.Rates
