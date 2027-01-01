-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem
public import Column.ShapeScale

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Rates ConeRate Metric

theorem falling_transfer {u : ℝ → State} {D : State} {q p c A δ : ℝ}
    (hq : 5 < q) (hδ : 0 < δ)
    (hlo : ∀ᶠ t : ℝ in atTop, ∀ᵐ z ∂space,
      z.2 0 < 0 → 1 + 2*energy 1 z.1 z.2 ≤ 4*((z.2 0)^2 + 2*z.1) →
      A ≤ speed 1 1 z.1 z.2 → speed 1 1 z.1 z.2 ≤ δ*t →
      c*(speed 1 1 z.1 z.2)^(-q)*t^(-(p-q)) ≤ u t z)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hl : onCompacts atTop (fun n z => u (t n) z / massScale p q (t n)) D) :
    ∀ᵐ z ∂space, z.2 0 < 0 → 1 + 2*energy 1 z.1 z.2 ≤ 4*((z.2 0)^2 + 2*z.1) →
      A ≤ speed 1 1 z.1 z.2 → c*(speed 1 1 z.1 z.2)^(-q) ≤ D z := by
  have hlocal (R : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ z ∂space, z ∈ closedBall (0 : Point) R →
        speed 1 1 z.1 z.2 ≤ (R : ℝ) →
        z.2 0 < 0 →
        1 + 2*energy 1 z.1 z.2 ≤ 4*((z.2 0)^2 + 2*z.1) →
        A ≤ speed 1 1 z.1 z.2 →
        c*(speed 1 1 z.1 z.2)^(-q) ≤ D z + ε := by
    have htime : ∀ᶠ n in atTop, max 2 ((R : ℝ) / δ) ≤ t n :=
      ht.eventually (eventually_ge_atTop _)
    obtain ⟨n, hn, hlow, hclose⟩ :=
      (htime.and ((ht.eventually hlo).and (hl R ε hε))).exists
    have htwo : 2 ≤ t n := (le_max_left _ _).trans hn
    have hR : (R : ℝ) ≤ δ * t n := by
      rw [mul_comm δ]
      exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hn)
    have hscale : massScale p q (t n) = (t n)^(-(p-q)) := by
      simp only [massScale, ite_eq_right (not_lt.mpr hq.le), ite_eq_right (ne_of_gt hq)]
    filter_upwards [hlow, hclose] with z hz he
    intro hball hs hv hc ha
    have hbound := hz hv hc ha (hs.trans hR)
    have hdiv : c*(speed 1 1 z.1 z.2)^(-q) ≤
        u (t n) z / massScale p q (t n) := by
      apply (le_div_iff₀ (Shape.scale_pos p q htwo)).mpr
      rw [hscale]
      exact hbound
    have herr : u (t n) z / massScale p q (t n) - D z ≤ ε :=
      (le_abs_self _).trans (he hball)
    exact hdiv.trans (by linarith only [herr])
  have hall : ∀ᵐ z ∂space, ∀ R k : ℕ,
      z ∈ closedBall (0 : Point) R →
      speed 1 1 z.1 z.2 ≤ (R : ℝ) →
      z.2 0 < 0 →
      1 + 2*energy 1 z.1 z.2 ≤ 4*((z.2 0)^2 + 2*z.1) →
      A ≤ speed 1 1 z.1 z.2 →
      c*(speed 1 1 z.1 z.2)^(-q) ≤ D z + 1 / ((k : ℝ) + 1) := by
    refine ae_all_iff.mpr fun R => ae_all_iff.mpr fun k => ?_
    exact hlocal R (1 / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [hall] with z hz
  intro hv hc ha
  obtain ⟨R, hR⟩ :=
    exists_nat_gt (max (dist z (0 : Point)) (speed 1 1 z.1 z.2))
  have hball : z ∈ closedBall (0 : Point) R :=
    mem_closedBall.mpr ((le_max_left _ _).trans hR.le)
  have hs : speed 1 1 z.1 z.2 ≤ (R : ℝ) :=
    (le_max_right _ _).trans hR.le
  apply le_of_not_gt
  intro hlt
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  linarith only [hz R k hball hs hv hc ha, hk]

end
end Column.Ancient
