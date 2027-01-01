-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Frequency
public import Column.Production

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {b : Factor}

def before (I : Set ℝ) (f : Gas) (b : Factor) (g κ : ℝ) :=
  ∫⁻ z, first g κ f b z ∂collisions I

theorem switch_bound (h : Admissible f b) (z : History) :
    ENNReal.ofReal (intensity f b z) ≤ ENNReal.ofReal (intensity f b (turn z)) +
      ENNReal.ofReal |intensity f b z - intensity f b (turn z)| := by
  rw [← ENNReal.ofReal_add (intensity_nn h _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (intensity f b z -
    intensity f b (turn z))])

theorem count_point (h : Admissible f b) (g κ : ℝ) (z : History) :
    counted g κ f b z ≤ first g κ f b z + first g κ f b (turn z) + changes g κ f b z := by
  unfold counted changes cut
  split_ifs with hh
  · rcases le_max_iff.mp hh with h1|h2
    · unfold first cut
      rw [ite_eq_left h1]
      exact le_add_right (le_add_right le_rfl)
    · have h2' : κ ≤ vertical g (turn z).1 (turn z).2.1 := h2
      unfold first cut
      rw [ite_eq_left h2']
      exact (switch_bound h z).trans (add_le_add_left (le_add_left le_rfl) _)
  exact zero_le

theorem count_before (h : Admissible f b) (I : Set ℝ) (g κ : ℝ) :
    number I f b g κ ≤ 2*before I f b g κ + variation I f b g κ := by
  have hm := first_meas g κ h
  calc
    number I f b g κ ≤ ∫⁻ z, first g κ f b z + first g κ f b (turn z) +
        changes g κ f b z ∂collisions I :=
      lintegral_mono (count_point h g κ)
    _ = _ := by
      have hm' : Measurable (fun z => first g κ f b z + first g κ f b (turn z)) :=
        hm.add (hm.comp turn_meas)
      rw [lintegral_add_left hm',lintegral_add_left hm,
        ← exchange I _ hm,two_mul]
      rfl

theorem change_le (h : Admissible f b) (I : Set ℝ) (g κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    variation I f b g κ ≤ ENNReal.ofReal ε * number I f b g κ +
      ENNReal.ofReal (1/log (1+ε)) * entropyLoss I f b := by
  let c := ENNReal.ofReal (1/log (1+ε))
  let d (z : History) := production (intensity f b z) (intensity f b (turn z))
  have hm := counted_meas g κ h
  calc
    variation I f b g κ ≤ ∫⁻ z, ENNReal.ofReal ε * counted g κ f b z + c * d z ∂collisions I := by
      apply lintegral_mono
      intro z
      simp only [counted,cut]
      split_ifs
      · exact split_production hε
      exact zero_le
    _ = _ := by
      have hm' : Measurable (fun z => ENNReal.ofReal ε * counted g κ f b z) :=
        measurable_const.mul hm
      rw [lintegral_add_left hm',lintegral_const_mul _ hm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl

end
end Column.Mirror
