-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions

@[expose] public section
namespace Column.Cascade
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Model of the estimates used in Section 13. S is the space of
solutions. P is the leading profile, Z the faster-decaying error and
B n a linear extension of the integral on the nth box divided by
the integral of P. Positivity is needed only on comparison functions. -/
def upper {X : Type} (P Z u : X → ℝ) (k a : ℝ) :=
  ∀ x, u x ≤ k*P x + a*Z x

def slopes {X : Type} (P Z u : X → ℝ) : Set ℝ :=
  {k | ∃ a, 0 ≤ a ∧ upper P Z u k a}

def amplitude {X : Type} (P Z u : X → ℝ) := sInf (slopes P Z u)

/-- The propagation estimate is uniform in the error coefficient a.
It is the consequence of the two-collision and downward bounds for a
nonnegative comparison function with positive means on unbounded boxes. -/
structure Estimates {X : Type} (S : Submodule ℝ (X → ℝ)) (P Z : X → ℝ)
    (B : ℕ → (X → ℝ) →ₗ[ℝ] ℝ) : Prop where
  main : ∀ x, 0 ≤ P x
  error : ∀ x, 0 ≤ Z x
  positive : ∀ n, ∀ w ∈ S, ∀ k a : ℝ, (∀ x, 0 ≤ (k • P + a • Z - w) x) →
    0 ≤ B n (k • P + a • Z - w)
  error_mean : ∀ n, 0 ≤ B n Z
  normalized : ∀ n, B n P = 1
  thin : Tendsto (fun n => B n Z) atTop (𝓝 0)
  first : ∀ w ∈ S, (slopes P Z w).Nonempty
  spread : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ S, ∀ k a : ℝ, 0 ≤ a →
    upper P Z w k a → (∃ᶠ n in atTop, ε ≤ B n (k • P + a • Z - w)) →
      ∃ b : ℝ, 0 ≤ b ∧ ∀ x, δ*P x - b*Z x ≤ (k • P + a • Z - w) x
  control : ∀ x, ∃ C : ℝ, 0 < C ∧ ∀ w ∈ S, ∀ a : ℝ, 0 ≤ a →
    (∀ y, |w y| ≤ P y + a*Z y) → |w x| ≤ C

end
end Column.Cascade
