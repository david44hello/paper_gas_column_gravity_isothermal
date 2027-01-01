-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Tactic

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

theorem power_cut {C p q ε : ℝ} (hq : q < p) (he : 0 < ε) :
    ∃ R δ : ℝ, 1 ≤ R ∧ 0 < δ ∧
      ∀ X D : ℝ, 1 ≤ X → 0 ≤ D → X^(p/2)*D ≤ C →
        (X ≤ R^2 → D ≤ δ) → X^(q/2)*D ≤ ε := by
  have hs : (0:ℝ) < (p-q)/2 := by linarith
  have hlim : Tendsto (fun X : ℝ => C * X^(-((p-q)/2))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hs).const_mul C
    simpa only [mul_zero] using h
  have hev : ∀ᶠ X : ℝ in atTop, C * X^(-((p-q)/2)) < ε :=
    (tendsto_order.1 hlim).2 ε he
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hev
  obtain ⟨R, hR1, hRR⟩ : ∃ R : ℝ, 1 ≤ R ∧ R₀ ≤ R :=
    ⟨max R₀ 1, le_max_right _ _, le_max_left _ _⟩
  have hRpos : (0:ℝ) < R := by linarith
  have hRsq : (0:ℝ) < R^2 := pow_pos hRpos 2
  have hM : (0:ℝ) < (R^2)^(max (q/2) 0) := Real.rpow_pos_of_pos hRsq _
  have hcancel : ∀ M : ℝ, 0 < M → M * (ε / M) = ε := by
    intro M hMpos
    have hMne : M ≠ 0 := ne_of_gt hMpos
    field_simp
  refine ⟨R, ε / (R^2)^(max (q/2) 0), hR1, div_pos he hM, ?_⟩
  intro X D hX hD hbd hδ
  have hXpos : (0:ℝ) < X := by linarith
  by_cases h : X ≤ R^2
  · have hDδ := hδ h
    have h1 : X^(q/2) ≤ X^(max (q/2) 0) :=
      Real.rpow_le_rpow_of_exponent_le hX (le_max_left _ _)
    have h2 : X^(max (q/2) 0) ≤ (R^2)^(max (q/2) 0) :=
      Real.rpow_le_rpow hXpos.le h (le_max_right _ _)
    calc X^(q/2)*D
        ≤ (R^2)^(max (q/2) 0) * (ε / (R^2)^(max (q/2) 0)) :=
          mul_le_mul (h1.trans h2) hDδ hD hM.le
      _ = ε := hcancel _ hM
  · have hXR : R^2 < X := not_le.1 h
    have hRle : R ≤ R^2 := by nlinarith
    have hRX : R₀ ≤ X := by linarith
    have hsplit : X^(q/2) = X^(-((p-q)/2)) * X^(p/2) := by
      rw [← Real.rpow_add hXpos]
      congr 1
      ring
    have hnn : (0:ℝ) ≤ X^(-((p-q)/2)) := Real.rpow_nonneg hXpos.le _
    calc X^(q/2)*D = X^(-((p-q)/2)) * (X^(p/2)*D) := by
          rw [hsplit, mul_assoc]
      _ ≤ X^(-((p-q)/2)) * C := mul_le_mul_of_nonneg_left hbd hnn
      _ = C * X^(-((p-q)/2)) := mul_comm _ _
      _ ≤ ε := le_of_lt (hR₀ X hRX)

end
end Column.WallDecay
