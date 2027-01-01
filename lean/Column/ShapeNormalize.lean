-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeScale

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

open Rates Versions
variable {g θ a p m Q q r t c : ℝ} {f : Gas}

theorem normalize_subseq {u : ℝ → State} {v : State} {C B : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ x : ℝ, 2 ≤ x → c*massScale p Q x ≤ size (u x))
    (hu : ∀ x : ℝ, 2 ≤ x → size (u x) ≤ C*massScale p Q x)
    (hB : 0 ≤ B) (hv : ∀ᵐ z ∂space, |v z| ≤ B)
    (h : scaledClusters u p Q v) (τ : ℕ → ℝ) (ht : Tendsto τ atTop atTop) :
    ∃ (φ : ℕ → ℕ) (k : ℝ), StrictMono φ ∧ (5 < Q → 0 < k) ∧
      onCompacts atTop (fun n => normed (u (τ (φ n)))) (fun z => k*v z) := by
  obtain ⟨φ,k,hφ,hk,hk'⟩ := h τ ht
  let x := τ ∘ φ
  have hx : Tendsto x atTop atTop := ht.comp hφ.tendsto_atTop
  let b := fun i => massScale p Q (x i) / size (u (x i))
  have hb : ∀ᶠ i in atTop, b i ∈ Icc (1/C) (1/c) := by
    filter_upwards [hx.eventually (eventually_ge_atTop 2)] with i hi
    exact rate_interval hc hC hl hu hi
  obtain ⟨d,hd,ψ,hψ,hd'⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have hd₀ : 0 < d := lt_of_lt_of_le (by positivity) hd.1
  refine ⟨φ ∘ ψ,d*k,hφ.comp hψ,fun hQ => mul_pos hd₀ (hk hQ),?_⟩
  have hv' : ∀ᵐ z ∂space, |k*v z| ≤ |k| * B := by
    filter_upwards [hv] with z hz
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have hl' : onCompacts atTop
      (fun n z => u (x (ψ n)) z / massScale p Q (x (ψ n))) (fun z => k*v z) :=
    fun R ε hε => hψ.tendsto_atTop.eventually (hk' R ε hε)
  have hh := scale_convergence hd' (by positivity) hv' hl'
  intro R ε hε
  filter_upwards [hh R ε hε,(hx.comp hψ.tendsto_atTop).eventually
    (eventually_ge_atTop 2)] with n hn h₂
  have hp := scale_pos p Q (show 2 ≤ x (ψ n) from h₂)
  filter_upwards [hn] with z hz hR
  change |u (x (ψ n)) z / size (u (x (ψ n))) - d*k*v z| ≤ ε
  have he : u (x (ψ n)) z / size (u (x (ψ n))) =
      b (ψ n) * (u (x (ψ n)) z / massScale p Q (x (ψ n))) := by
    unfold b
    rw [div_mul_div_comm,mul_comm _ (u _ _),mul_div_mul_right _ _ hp.ne']
  rw [he,mul_assoc d]
  exact hz hR

theorem raw_upper (hf : Global f g θ a p) (hu : Pointwise f g θ m p Q) (hQ : Q < 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      size (errorAt f m g θ t) ≤ C * massScale p Q t := by
  obtain ⟨A,hA,ha⟩ := mass_upper hf.gravity hf.temp hf.power hQ hu
  refine ⟨A,hA,fun t ht => ?_⟩
  rw [size_distance hf (by linarith : 0 ≤ t) m]
  have hl : physicalDistance f g θ m t ≤ ENNReal.ofReal (A * massScale p Q t) := ha t ht
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
  rwa [ENNReal.toReal_ofReal (mul_pos hA (scale_pos p Q ht)).le] at hh

end
end Column.Shape
