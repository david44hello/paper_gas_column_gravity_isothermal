-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Tests

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open scoped ContDiff

/-- In frame height z and velocity v, a free path has z = b + t v₁
with fixed label (b,v). -/
def active (t : ℝ) (q : Label) : Prop :=
  t ∈ Ioo (0:ℝ) 1 ∧ t^2/2 < q.1 + t * q.2 0

def corridor (a b : ℝ) : Set Label := {q | active a q ∧ active b q}

def raysValue (F : ℝ → ℝ → Cell) (z : ℝ × Label) : ℝ :=
  if z.1 ∈ Ioo (0:ℝ) 1 ∧ z.1^2/2 < z.2.1 + z.1 * z.2.2 0 then
    value (F z.1 (z.2.1+z.1*z.2.2 0)) z.2.2 else 0

/-- Weak transport tested on products of smooth compactly supported factors
in time and the free path label. In the frame the test is
φ(t) ψ(z−t v₁,v) and its transport derivative is φ′(t) ψ(z−t v₁,v). -/
def weak (B : ℝ × Label → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < 1 →
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Icc a b →
    ∀ ψ : Label → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ corridor a b →
      (∫ q : Label, ψ q * ∫ t : ℝ, deriv φ t * B (t,q)) = 0

def frameMeas (F : ℝ → ℝ → Cell) : Prop :=
  Measurable (fun z : ℝ × ℝ × V => value (F z.1 z.2.1) z.2.2)

end
end Column.Falling
