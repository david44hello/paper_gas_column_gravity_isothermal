-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RowHolder

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace Y] {μ : Measure Y} {p : X → Y → X} {k : X → Y → ℝ}
  {A : Action X} {c : ℝ}

/-- The test may be merely measurable. Its iterates are bounded
from below by comparing directly with the continuous iterates of one. -/
theorem Represents.test_lower (h : Represents μ p k A) (hc : 0 ≤ c)
    (g : X → ℝ) (hg : ∀ x, g x ≤ 1) (hpeak : ∃ x, g x = 1)
    (hi : ∀ x, Integrable (fun y => k x y * g (p x y)) μ)
    (hsub : ∀ x, c * g x ≤ ∫ y, k x y * g (p x y) ∂μ) : c ≤ rad A := by
  have hs (n : ℕ) (x : X) : c^n * g x ≤ row A n x := by
    induction n generalizing x with
    | zero => rw [pow_zero,one_mul,row_zero]; exact hg _
    | succ n ih =>
      rw [h.row_next,pow_succ,mul_assoc]
      refine (mul_le_mul_of_nonneg_left (hsub x) (pow_nonneg hc n)).trans ?_
      rw [← integral_const_mul]
      apply integral_mono_ae ((hi x).const_mul _) (h.row_integrable n x)
      filter_upwards [h.positive x] with y hy
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih _) hy
  obtain ⟨x,hx⟩ := hpeak
  apply rad_lower hc
  intro n
  simpa only [hx,mul_one] using (hs n x).trans (row_le _ _ _)

theorem kernel_convex {S : Set ℝ} (hS : Convex ℝ S)
    {K : ℝ → X → Y → ℝ} {B : ℝ → Action X}
    (hB : ∀ t ∈ S, Represents μ p (K t) (B t))
    (hp : ∀ t ∈ S, 0 < rad (B t))
    (hK : ∀ u ∈ S, ∀ v ∈ S, ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 →
      ∀ x, ∀ᵐ y ∂μ, K (a*u+b*v) x y ≤ (K u x y)^a * (K v x y)^b) :
    ConvexOn ℝ S (fun t => log (rad (B t))) := by
  refine ⟨hS,?_⟩
  intro u hu v hv a b ha hb hab
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with ha'|ha'
  · subst a
    simp only [zero_add] at hab
    simp [hab]
  rcases hb.eq_or_lt with hb'|hb'
  · subst b
    simp only [add_zero] at hab
    simp [hab]
  have ht : a*u+b*v ∈ S := hS hu hv ha hb hab
  have hr := (hB _ ht).rad_interpolate (hB u hu) (hB v hv) ha' hb' hab
    (hK u hu v hv a b ha' hb' hab)
  have hu' := hp u hu
  have hv' := hp v hv
  have hlog := Real.log_le_log (hp _ ht) hr
  rwa [Real.log_mul (by positivity) (by positivity),Real.log_rpow hu',Real.log_rpow hv'] at hlog

end
end Column.Slab
