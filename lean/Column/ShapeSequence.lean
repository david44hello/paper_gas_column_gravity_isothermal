-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeSize

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

variable {u : ℝ → State} {v : State}

/-- A subsequence with the required eventual property for every sequence
of times going to infinity suffices. -/
theorem eventual (P : ℝ → Prop)
    (h : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      ∃ φ : ℕ → ℕ, ∀ᶠ n in atTop, P (t (φ n))) : ∀ᶠ t in atTop, P t := by
  by_contra hn
  have hbad : ∀ n : ℕ, ∃ t : ℝ, (n:ℝ) ≤ t ∧ ¬ P t := by
    intro n
    by_contra! ha
    exact hn (eventually_atTop.mpr ⟨n,ha⟩)
  choose t ht hb using hbad
  have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨φ,hφ⟩ := h t ht'
  obtain ⟨n,he⟩ := hφ.exists
  exact hb (φ n) he

theorem deficit_local {w : ℕ → State} (h : onCompacts atTop w v) :
    onCompacts atTop (fun n => deficit (w n)) (deficit v) := by
  intro R ε hε
  filter_upwards [h R ε hε] with n hn
  filter_upwards [hn] with z hz
  intro hR
  obtain ⟨hl,hu⟩ := abs_le.mp (hz hR)
  unfold deficit
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem size_multiple (k : ℝ) (v : State) :
    size (fun z => k*v z) = |k| * size v := by
  unfold size
  simp_rw [abs_mul]
  rw [integral_const_mul]

theorem deficit_multiple (k : ℝ) (hv : ∀ z, 0 ≤ v z) :
    deficit (fun z => -k*v z) = fun z => max k 0 * v z := by
  funext z
  simp only [deficit, neg_mul,neg_neg,max_mul_of_nonneg _ _ (hv z), zero_mul]

end
end Column.Shape
