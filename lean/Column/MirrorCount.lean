-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Iteration
public import Column.Transfer

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {I : Set ℝ} {f : Gas} {fs : ℕ → Gas} {bs : ℕ → Factor}
    {g C H κ : ℝ}

theorem to_limit (h : Approximated I f g C H fs bs) (hκ : 0 < κ)
    {A : ℝ≥0∞} (hb : ∀ i, 2 * number I (fs i) (bs i) g (κ/2) ≤ A) :
    number I f full g κ ≤ A := by
  let F := counted g κ f full
  let G := fun i => counted g (κ/2) (fs i) (bs i)
  have hf : Measurable F := counted_meas g κ h.limitGas
  have hi (i : ℕ) := (h.bounds i).toAdmissible
  have hm (i : ℕ) : Measurable (G i) := counted_meas _ _ (hi i)
  change (∫⁻ z, F z ∂collisions I) ≤ A
  rw [cells I F hf]
  refine integrate_limit (zone I) (G := fun i q => 2 * atCell (G i) q)
    (fun i => measurable_const.mul (atCell_meas (hm i))) ?_ ?_
  · filter_upwards [h.averages,h.kernels] with q hq hq'
    exact cell_pass h.limitGas hi hq hq' g hκ
  intro i
  rw [lintegral_const_mul _ (atCell_meas (hm i)), ← cells I (G i) (hm i)]
  exact hb i

theorem half_length (L : ℝ) (hL : 0 ≤ L) (hκ : 0 < κ) :
    L / sqrt (κ/2) ≤ 2 * (L / sqrt κ) := by
  calc
    L / sqrt (κ/2) ≤ L / sqrt (κ/4) :=
      div_le_div_of_nonneg_left hL (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith))
    _ = _ := by
      rw [Real.sqrt_div hκ.le,show sqrt 4 = 2 by norm_num]
      have hpos := Real.sqrt_pos.mpr hκ
      field_simp

/-- The cutoff collision count for the limiting gas. The coefficient
depends only on the uniform bounds for crossings and entropy loss. -/
theorem collision_count (hg : 0 < g) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∃ A : ℝ, 0 < A ∧ ∀ (I : Set ℝ), MeasurableSet I → volume I ≠ ⊤ →
      ∀ (f : Gas) (fs : ℕ → Gas) (bs : ℕ → Factor), Approximated I f g C H fs bs →
      ∀ κ ∈ Ioc (0:ℝ) 1, number I f full g κ ≤
        ENNReal.ofReal (A * ((1 + volume.real I) / sqrt κ)) := by
  have hB := budget_pos hC
  refine ⟨8 * budget C * (1+H), by positivity, ?_⟩
  intro I _ _ f fs bs h κ hκ
  apply to_limit h hκ.1
  intro i
  have hL : 1 ≤ 1 + volume.real I := le_add_of_nonneg_right measureReal_nonneg
  have h2 : κ/2 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hκ.1],by linarith [hκ.2]⟩
  have ht := controlled (h.bounds i) hg hC hH hL h2
  refine (mul_le_mul_right ht 2).trans ?_
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  have hl := half_length (1+volume.real I+H) (by linarith) hκ.1
  have hh : (1+volume.real I+H)/sqrt κ ≤ (1+H)*((1+volume.real I)/sqrt κ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hl hB.le, mul_le_mul_of_nonneg_left hh hB.le]

end
end Column.Mirror
