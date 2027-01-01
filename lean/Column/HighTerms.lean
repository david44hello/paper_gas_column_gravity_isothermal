-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CutEstimate

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {I : Set ℝ} {f : Gas} {g κ : ℝ}

theorem le_vertical (g : ℝ) (q : Cell) (p : Pair) :
    (p.1 0)^2/2 + g*q.2 ≤ vertical g q p := by
  have hh := pow_le_pow_left₀ (abs_nonneg (p.1 0)) (le_max_left |p.1 0| |p.2 0|) 2
  rw [sq_abs] at hh
  unfold vertical
  linarith

theorem cut_mono {l r : ℝ} (κ : ℝ) (a : ℝ≥0∞) (h : l ≤ r) :
    cut κ l a ≤ cut κ r a := by
  unfold cut
  split_ifs with hh h'
  · exact le_rfl
  · exact (h' (hh.trans h)).elim
  all_goals exact zero_le

theorem high_loss_le (I : Set ℝ) (f : Gas) (g κ : ℝ) :
    highLoss I f g κ ≤ number I f full g κ := by
  apply lintegral_mono
  intro z
  simp only [intensity,full,one_mul]
  exact cut_mono κ _ ((le_vertical g z.1 z.2.1).trans (le_max_left _ _))

theorem high_gain_le (hf : Admissible f full) (I : Set ℝ) (g κ : ℝ) :
    highGain I f g κ ≤ number I f full g κ := by
  have hm : Measurable (fun z : History => cut κ ((z.2.1.1 0)^2/2 + g*z.1.2)
      (ENNReal.ofReal (pairMass f z.1 z.2.2))) :=
    cut_meas κ (a := fun z : History => (z.2.1.1 0)^2/2 + g*z.1.2)
      (by fun_prop) (ENNReal.measurable_ofReal.comp ((mass_meas hf).comp turn_meas))
  unfold highGain
  rw [exchange I _ hm]
  apply lintegral_mono
  intro z
  simp only [turn,intensity,full,one_mul]
  exact cut_mono κ _ ((le_vertical g z.1 z.2.2).trans (le_max_right _ _))

end
end Column.Mirror
