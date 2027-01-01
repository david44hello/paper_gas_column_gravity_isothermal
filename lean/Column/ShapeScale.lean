-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeBalance

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

open Rates Versions
variable {g θ a p m Q q r t c : ℝ} {f : Gas}

theorem scale_pos (p Q : ℝ) (ht : 2 ≤ t) : 0 < massScale p Q t := by
  have ht' : 0 < t := by linarith
  have hh := log_pos (show 1 < t by linarith)
  unfold massScale
  split_ifs <;> positivity

theorem rate_interval {u : ℝ → State} {C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ x : ℝ, 2 ≤ x → c*massScale p Q x ≤ size (u x))
    (hu : ∀ x : ℝ, 2 ≤ x → size (u x) ≤ C*massScale p Q x)
    (ht : 2 ≤ t) :
    massScale p Q t / size (u t) ∈ Icc (1/C) (1/c) := by
  have hs := scale_pos p Q ht
  have hpos := lt_of_lt_of_le (mul_pos hc hs) (hl t ht)
  constructor
  · rw [div_le_div_iff₀ hC hpos,one_mul,mul_comm]
    exact hu _ ht
  · rw [div_le_div_iff₀ hpos hc,one_mul,mul_comm]
    exact hl _ ht

theorem scale_convergence {v : State} {u : ℕ → State} {b : ℕ → ℝ} {k B : ℝ}
    (hb : Tendsto b atTop (𝓝 k))
    (hB : 0 ≤ B) (hv : ∀ᵐ z ∂space, |v z| ≤ B) (hl : onCompacts atTop u v) :
    onCompacts atTop (fun n z => b n * u n z) (fun z => k * v z) := by
  intro R ε hε
  have ha : 0 < ε/2/(|k|+1) := by positivity
  have hc : 0 < ε/2/(B+1) := by positivity
  filter_upwards [hl R _ ha, Metric.tendsto_nhds.mp hb _ hc,
    Metric.tendsto_nhds.mp hb 1 zero_lt_one] with n hn he hf
  rw [Real.dist_eq] at he hf
  have hlt : |b n| ≤ |k|+1 := by linarith [abs_sub_abs_le_abs_sub (b n) k]
  have hs := (lt_div_iff₀ (by positivity : 0 < B+1)).mp he
  filter_upwards [hn,hv] with z hz hz'
  intro hR
  have ht := (le_div_iff₀ (by positivity : 0 < |k|+1)).mp (hz hR)
  rw [show b n * u n z - k * v z = (u n z-v z)*b n + (b n-k)*v z by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul_of_nonneg_left hlt (abs_nonneg (u n z-v z))
  have h₂ := mul_le_mul_of_nonneg_left hz' (abs_nonneg (b n-k))
  linarith [abs_nonneg (b n-k)]

end
end Column.Shape
