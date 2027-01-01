-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorCount
public import Column.Quadratic
public import Column.HighTerms

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {g C H : ℝ}

/-- Lemma 8.1 after the vertical crossing estimate. The coefficient
is independent of the kernel, time interval, total collision count
and upper bound H on four times the entropy dissipation. -/
theorem collision_approx (hg : 0 < g) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (I : Set ℝ), MeasurableSet I → volume I ≠ ⊤ →
      ∀ (f : Gas) (b : Factor) (H : ℝ), 0 ≤ H →
      Control I f b g (1 + volume.real I) C H →
      ∀ κ ∈ Ioc (0:ℝ) 1, number I f b g κ ≤
        ENNReal.ofReal (A * ((1 + volume.real I + H) / sqrt κ)) := by
  refine ⟨2 * budget C, mul_pos (by norm_num) (budget_pos hC), ?_⟩
  intro I _ _ f b H hH h κ hκ
  exact controlled h hg hC hH (le_add_of_nonneg_right measureReal_nonneg) hκ

theorem variation_enn {I : Set ℝ} {f : Gas} {κ : ℝ} {b : Factor}
    (h : Admissible f b) (hN : number I f b g κ ≠ ⊤) :
    (variation I f b g κ)^2 ≤ (2 * number I f b g κ) * entropyLoss I f b := by
  have hv := variation_le h I g κ
  have h2 := ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hN
  have hK := ne_top_of_le_ne_top h2 hv
  by_cases hD : entropyLoss I f b = ⊤
  · by_cases hnt : 2 * number I f b g κ = 0
    · rw [hnt] at hv
      simp [nonpos_iff_eq_zero.mp hv]
    rw [hD, ENNReal.mul_top hnt]
    exact le_top
  rw [← ENNReal.toReal_le_toReal (ENNReal.pow_ne_top hK) (ENNReal.mul_ne_top h2 hD),
    ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact variation_square h hN hD

/-- The two high-energy collision integrals are finite. The estimate
for the absolute collision difference is written in squared form. -/
theorem collision_terms (hg : 0 < g) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∃ A : ℝ, 0 < A ∧ ∀ (I : Set ℝ), MeasurableSet I → volume I ≠ ⊤ →
      ∀ (f : Gas) (fs : ℕ → Gas) (bs : ℕ → Factor), Approximated I f g C H fs bs →
      ∀ κ ∈ Ioc (0:ℝ) 1, highLoss I f g κ < ⊤ ∧ highGain I f g κ < ⊤ ∧
        variation I f full g κ < ⊤ ∧
        (variation I f full g κ)^2 ≤
          ENNReal.ofReal (A * ((1 + volume.real I) / sqrt κ)) * entropyLoss I f full := by
  obtain ⟨B,hB,hb⟩ := collision_count hg hC hH
  refine ⟨2*B,by positivity,?_⟩
  intro I hmeas hI f fs bs h κ hκ
  have hu := hb I hmeas hI f fs bs h κ hκ
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hk := variation_le h.limitGas I g κ
  refine ⟨(high_loss_le I f g κ).trans_lt (lt_top_iff_ne_top.mpr hn),
    (high_gain_le h.limitGas I g κ).trans_lt (lt_top_iff_ne_top.mpr hn),
    hk.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by norm_num) hn)),
    (variation_enn h.limitGas hn).trans ?_⟩
  rw [mul_assoc (2:ℝ) B,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  exact mul_le_mul_left (mul_le_mul_right hu 2) _

end
end Column.Mirror
