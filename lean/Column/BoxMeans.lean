-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.AncientBoxes

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

/-- A box mean is a normalized coordinate on all observations. -/
def mean (G : Grid) (P : State) (n : ℕ) : (Window → ℝ) →ₗ[ℝ] ℝ :=
  (observe (fixed P) (G.box n))⁻¹ • LinearMap.proj (G.box n)

namespace BoxBounds

variable {G : Grid} {P Z : State} {q σ : ℝ}

theorem lower_scale (h : BoxBounds G P Z q σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n,
      c * G.scale n ^ 4 * G.scale n ^ (-q) ≤ observe (fixed P) (G.box n) := by
  obtain ⟨c,hc,hc'⟩ := h.lower
  have hG := G.factor_pos
  refine ⟨G.volumeFactor*c, by positivity,fun n => ?_⟩
  exact le_trans (le_of_eq (by ring)) (G.box_lower h.leading n _ (hc' n))

theorem denom_pos (h : BoxBounds G P Z q σ) (n : ℕ) :
    0 < observe (fixed P) (G.box n) := by
  obtain ⟨c,hc,hc'⟩ := h.lower_scale
  have hL := G.scale_pos n
  exact lt_of_lt_of_le (by positivity) (hc' n)

theorem normalized (h : BoxBounds G P Z q σ) (n : ℕ) :
    mean G P n (observe (fixed P)) = 1 :=
  inv_mul_cancel₀ (h.denom_pos n).ne'

theorem positive (h : BoxBounds G P Z q σ) (n : ℕ) (w : Window → ℝ) (hw : 0 ≤ w) :
    0 ≤ mean G P n w :=
  mul_nonneg (inv_pos.mpr (h.denom_pos n)).le (hw _)

theorem nonnegative_error (h : BoxBounds G P Z q σ) (n : ℕ) :
    0 ≤ mean G P n (observe (fixed Z)) :=
  h.positive n _ ((observe_nonneg (regular_fixed h.error)).mpr fun _ _ => h.error_nonneg)

theorem thin (h : BoxBounds G P Z q σ) :
    Tendsto (fun n => mean G P n (observe (fixed Z))) atTop (𝓝 0) := by
  obtain ⟨c,hc,hc'⟩ := h.lower_scale
  obtain ⟨C,hC,hC'⟩ := h.upper
  have hG := G.factor_pos
  have ht : Tendsto (fun n => G.volumeFactor*C/c * G.scale n ^ (-σ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      ((tendsto_rpow_neg_atTop h.gain).comp G.large).const_mul (G.volumeFactor*C/c)
  refine squeeze_zero h.nonnegative_error (fun n => ?_) ht
  have hL := G.scale_pos n
  change (observe (fixed P) (G.box n))⁻¹ * observe (fixed Z) (G.box n) ≤ _
  rw [inv_mul_le_iff₀ (h.denom_pos n)]
  refine (G.box_upper h.error n _ (hC' n)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc' n) (by positivity))
  exact le_of_eq (by field_simp)

end BoxBounds

end
end Column.Ancient
