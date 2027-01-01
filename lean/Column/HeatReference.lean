-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatIntegrate

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

private lemma reference_speed_bound (z : Point) (hx : 0 < z.1) :
    1 + ‖z.2‖ ≤ 2 * Real.sqrt (1 + 2 * energy 1 z.1 z.2) := by
  have h₁ : 1 ≤ 1 + 2 * energy 1 z.1 z.2 := by
    unfold energy
    nlinarith [sq_nonneg ‖z.2‖]
  have h₂ : ‖z.2‖ ^ 2 ≤ 1 + 2 * energy 1 z.1 z.2 := by
    unfold energy
    linarith
  have hs₁ : 1 ≤ Real.sqrt (1 + 2 * energy 1 z.1 z.2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h₁
  have hs₂ : ‖z.2‖ ≤ Real.sqrt (1 + 2 * energy 1 z.1 z.2) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h₂
  linarith

theorem reference_moment {β : ℝ} (hβ : 0 < β) :
    Integrable (fun z : Point => (1+‖z.2‖)*exp (-β*energy 1 z.1 z.2)) space := by
  obtain ⟨C, hC, hg⟩ :=
    gaussian_weight (A := 1) (p := 7) one_pos hβ (by norm_num)
  have hi := Shape.weight_integrable (g := 1) (θ := 1) (q := 6)
    one_pos one_pos (by norm_num)
  refine (hi.const_mul (2*C)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold energy
    fun_prop
  · filter_upwards [Shape.space_pos, Isolated.positive (g := 1) one_pos] with z hx he
    change 0 ≤ energy 1 z.1 z.2 at he
    let X := 1 + 2 * energy 1 z.1 z.2
    have hX : 0 < X := by
      unfold X
      positivity
    have hv : 1 + ‖z.2‖ ≤ 2 * Real.sqrt X :=
      reference_speed_bound z hx
    have hb : exp (-β * energy 1 z.1 z.2) ≤ C * X ^ (-(7:ℝ)/2) := by
      simpa only [one_mul, X] using hg _ he
    have hn : 0 ≤ (1+‖z.2‖) * exp (-β * energy 1 z.1 z.2) := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    calc
      _ ≤ (2 * Real.sqrt X) * (C * X ^ (-(7:ℝ)/2)) :=
        mul_le_mul hv hb (Real.exp_pos _).le (by positivity)
      _ = 2*C * (Real.sqrt X * X ^ (-(7:ℝ)/2)) := by ring
      _ = 2*C * Shape.weight 1 1 6 z := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX,
          show (1:ℝ)/2 + -(7:ℝ)/2 = -(6:ℝ)/2 by norm_num]
        simp only [Shape.weight, div_one, X]

theorem reference_fiber {p : ℝ} (hp : 6 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 0 < x →
      Fiber (fun v => reference (energy 1 x v)) p D x := by
  obtain ⟨D, hD, hg⟩ :=
    gaussian_weight (A := 1) (β := 1) (p := p) one_pos one_pos (by linarith)
  refine ⟨D, hD, ?_⟩
  intro x hx
  have hm : Measurable (fun v : V => reference (energy 1 x v)) := by
    unfold reference energy
    fun_prop
  have hn : ∀ v : V, 0 ≤ reference (energy 1 x v) :=
    fun v => (ref_pos _).le
  have hbase (v : V) : 1 + 2 * energy 1 x v = 1 + 2*x + ‖v‖^2 := by
    unfold energy
    ring
  have hdecay (v : V) :
      reference (energy 1 x v) ≤ D * (1+2*x+‖v‖^2)^(-p/2) := by
    have he : 0 ≤ energy 1 x v := by
      unfold energy
      positivity
    simpa only [one_mul, neg_one_mul, reference, hbase] using hg _ he
  have hb (v : V) :
      (1+2*x+‖v‖^2)^(p/2) * reference (energy 1 x v) ≤ D := by
    have hX : 0 < 1+2*x+‖v‖^2 := by positivity
    have hd := hdecay v
    rw [neg_div, Real.rpow_neg hX.le, ← div_eq_mul_inv] at hd
    rw [mul_comm]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hX _)).mp hd
  exact ⟨hm,hn,Eventually.of_forall hb⟩

end
end Column.HTheorem
