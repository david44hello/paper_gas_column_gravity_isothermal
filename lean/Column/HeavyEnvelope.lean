-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem
public import Column.ShapeRates

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Versions Rates
theorem heavy_envelope {f : Gas} {m α q p : ℝ} (hf : Global f 1 1 α p)
    (hq : 5 < q) (hu : Pointwise f 1 1 m p q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 4 ≤ t → ∀ s : ℝ, -(t/2) ≤ s →
      ∀ᵐ z ∂space,
        |errorAt f m 1 1 (t+s) z / massScale p q t| ≤ C * weight 1 1 q z := by
  obtain ⟨q', hqq', hq'p, A, hA, hbound⟩ := hu.heavy hq.le
  have hr : 0 < p-q := by linarith
  refine ⟨2*A / (2:ℝ)^(-(p-q)), by positivity, ?_⟩
  intro t ht s hs
  have ht0 : 0 < t := by linarith
  have hts : 2 ≤ t+s := by linarith
  have hts0 : 0 < t+s := by linarith
  have hmeas (b : ℝ) (hb : q ≤ b) :
      Measurable (Rates.profile 1 b (p-q) (t+s)) := by
    obtain ⟨D, hD, hmajor⟩ :=
      Rates.profile_integral (g := 1) (θ := 1) (k := 0) (q := b) (r := p-q)
        zero_lt_one zero_lt_one (by linarith) hr (by linarith)
    exact (hmajor (t+s) hts).meas
  have hd := hbound (t+s) hts
  simp only [Rates.correction, ite_eq_right hq.ne', one_mul] at hd
  have hH : Measurable (fun E : ℝ =>
      A * (Rates.profile 1 q (p-q) (t+s) E +
        Rates.profile 1 q' (p-q) (t+s) E)) :=
    measurable_const.mul ((hmeas q le_rfl).add (hmeas q' hqq'.le))
  have hprod := Shape.product_bound hf hts0.le hH hd
  have htime : (t+s)^(-(p-q)) ≤ (t/2)^(-(p-q)) := by
    apply Real.rpow_le_rpow_of_nonpos <;> linarith
  have hpow : 0 < t^(-(p-q)) := Real.rpow_pos_of_pos ht0 _
  filter_upwards [Shape.space_pos, hprod] with z hx hz
  have he : 0 ≤ energy 1 z.1 z.2 := by
    unfold energy
    positivity
  have hb : 1 ≤ 1 + 2 * energy 1 z.1 z.2 / 1 := by linarith
  have hw0 : 0 ≤ weight 1 1 q z := by
    unfold Shape.weight
    exact Real.rpow_nonneg (le_trans zero_le_one hb) _
  have hprof (b : ℝ) (hqb : q ≤ b) :
      Rates.profile 1 b (p-q) (t+s) (energy 1 z.1 z.2) ≤
        weight 1 1 q z * (t/2)^(-(p-q)) := by
    have hw : weight 1 1 b z ≤ weight 1 1 q z := by
      unfold Shape.weight
      exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
    refine (Shape.profile_le (v := z.2) zero_lt_one zero_lt_one hx hts b hr).trans ?_
    exact mul_le_mul hw htime (Real.rpow_pos_of_pos hts0 _).le hw0
  rw [massScale, ite_eq_right (not_lt_of_ge hq.le), ite_eq_right hq.ne',
    abs_div, abs_of_pos hpow, div_le_iff₀ hpow]
  refine hz.2.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (hprof q le_rfl) (hprof q' hqq'.le)) hA.le).trans ?_
  apply le_of_eq
  rw [Real.div_rpow ht0.le (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

end
end Column.Ancient
