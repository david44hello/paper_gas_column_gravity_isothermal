-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalPair
public import Column.SignedPairs

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem integral_scaled_add {α : Type} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (c : ℝ) :
    Integrable (fun p => f p + c * g p) μ ∧
    (∫ p, f p + c * g p ∂μ) =
      (∫ p, f p ∂μ) + c * (∫ p, g p ∂μ) := by
  have hcg : Integrable (fun p => c * g p) μ := hg.const_mul c
  refine ⟨hf.add hcg, ?_⟩
  rw [integral_add hf hcg, integral_const_mul]

private theorem gain_pair_integral {F : V → ℝ} {v : V}
    (hF : Integrable (mixed F F v) pairs) :
    gain F v = ∫ p, mixed F F v p ∂pairs := by
  let : IsProbabilityMeasure angular := angular_prob
  change Integrable (mixed F F v) ((volume : Measure V).prod angular) at hF
  exact (integral_prod (mixed F F v) hF).symm

private theorem scaled_frequency {M F D : V → ℝ} {v : V} {c : ℝ}
    (he : ∀ w, F w = M w + c * D w)
    (hM : Integrable (fun w => ‖v-w‖ * M w))
    (hD : Integrable (fun w => ‖v-w‖ * D w)) :
    frequency F v = frequency M v + c * frequency D v := by
  have hrate : (fun w => ‖v-w‖ * F w) =
      fun w => ‖v-w‖ * M w + c * (‖v-w‖ * D w) := by
    funext w
    rw [he w]
    ring
  unfold frequency
  rw [hrate]
  exact (integral_scaled_add hM hD c).2

private theorem scaled_gain {M F D : V → ℝ} {v : V} {c : ℝ}
    (he : ∀ w, F w = M w + c * D w)
    (hM : Integrable (mixed M M v) pairs)
    (hf : FiniteTerms M D v)
    (hD : Integrable (mixed D D v) pairs) :
    gain F v = gain M v +
      c * (∫ p, mixed M D v p ∂pairs) +
      c * (∫ p, mixed D M v p ∂pairs) +
      c^2 * (∫ p, mixed D D v p ∂pairs) := by
  have hmix : mixed F F v = fun p =>
      mixed M M v p + c * mixed M D v p +
        c * mixed D M v p + c^2 * mixed D D v p := by
    funext p
    simp only [mixed, he]
    ring
  obtain ⟨h₁, e₁⟩ := integral_scaled_add hM hf.left c
  obtain ⟨h₂, e₂⟩ := integral_scaled_add h₁ hf.right c
  obtain ⟨h₃, e₃⟩ := integral_scaled_add h₂ hD (c^2)
  have hF : Integrable (mixed F F v) pairs := by
    rw [hmix]
    exact h₃
  rw [gain_pair_integral hF, gain_pair_integral hM, hmix, e₃, e₂, e₁]

private theorem scaled_collision_aux {M F D : V → ℝ} {v : V} {c : ℝ}
    (hc : c ≠ 0)
    (he : ∀ w, F w = M w + c * D w)
    (hM : FiniteTerms M M v)
    (hf : FiniteTerms M D v)
    (hD : Integrable (mixed D D v) pairs)
    (hbal : gain M v = frequency M v * M v) :
    (gain F v - frequency F v * F v) / c =
      collision M D v + c * part D D v := by
  rw [scaled_gain he hM.left hf hD,
    scaled_frequency he hM.rate hf.rate, he v, hbal, div_eq_iff hc]
  unfold collision part
  ring

theorem scaled_collision {m x c : ℝ} {F D : V → ℝ} {v : V} (hc : c ≠ 0)
    (he : ∀ w, F w = background m x w + c * D w)
    (hi : Integrable (fun w => ‖v-w‖ * background m x w))
    (hf : FiniteTerms (background m x) D v)
    (hD : Integrable (mixed D D v) pairs) :
    (gain F v - frequency F v * F v) / c =
      collision (background m x) D v + c * part D D v := by
  exact scaled_collision_aux hc he (thermal_pair m x v hi).1 hf hD
    (gain_eq_loss m 1 1 0 x v)

end
end Column.Ancient
