-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CutEstimate
public import Column.ScalarCost

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {I : Set ℝ} {f : Gas} {b : Factor} {g κ a : ℝ}

theorem turn_max (g : ℝ) (z : History) : highest g (turn z) = highest g z :=
  max_comm _ _

def both (f : Gas) (b : Factor) (g κ : ℝ) (z : History) :=
  counted g κ f b z + counted g κ f b (turn z)

theorem both_meas (h : Admissible f b) (g κ : ℝ) : Measurable (both f b g κ) :=
  (counted_meas g κ h).add ((counted_meas g κ h).comp turn_meas)

theorem both_total (h : Admissible f b) (I : Set ℝ) (g κ : ℝ) :
    (∫⁻ z, both f b g κ z ∂collisions I) = 2 * number I f b g κ := by
  unfold both
  rw [lintegral_add_left (counted_meas g κ h),← exchange I _ (counted_meas g κ h),two_mul]
  rfl

theorem variation_le (h : Admissible f b) (I : Set ℝ) (g κ : ℝ) :
    variation I f b g κ ≤ 2 * number I f b g κ := by
  rw [← both_total h]
  apply lintegral_mono
  intro z
  simp only [both,counted,turn_max,cut]
  split_ifs
  · rw [← ENNReal.ofReal_add (intensity_nn h _) (intensity_nn h _)]
    apply ENNReal.ofReal_le_ofReal
    apply abs_sub_le_iff.mpr
    constructor <;> linarith [intensity_nn h z, intensity_nn h (turn z)]
  simp

theorem quadratic (h : Admissible f b) (I : Set ℝ) (g κ : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal (2*a) * variation I f b g κ ≤
      ENNReal.ofReal (a^2) * (2*number I f b g κ) + entropyLoss I f b := by
  let c := ENNReal.ofReal (a^2)
  have hm : Measurable (fun z => c * both f b g κ z) :=
    measurable_const.mul (both_meas h g κ)
  rw [← both_total h, ← lintegral_const_mul _ (both_meas h g κ)]
  unfold entropyLoss
  rw [← lintegral_add_left hm]
  change ENNReal.ofReal (2*a) * (∫⁻ z, changes g κ f b z ∂collisions I) ≤ _
  rw [← lintegral_const_mul _ (changes_meas g κ h)]
  apply lintegral_mono
  intro z
  simp only [both,counted,changes,turn_max,cut]
  split_ifs
  · exact scalar_cost (intensity_nn h _) (intensity_nn h _) ha
  simp

theorem variation_square (h : Admissible f b) (hN : number I f b g κ ≠ ⊤)
    (hD : entropyLoss I f b ≠ ⊤) :
    (variation I f b g κ).toReal ^ 2 ≤
      (2 * (number I f b g κ).toReal) * (entropyLoss I f b).toReal := by
  let A := (2:ℝ) * (number I f b g κ).toReal
  let K := (variation I f b g κ).toReal
  have h₂ := ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hN
  have hle : K ≤ A := by
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono h₂ (variation_le h I g κ)
  have hk : 0 ≤ K := ENNReal.toReal_nonneg
  rcases (hk.trans hle).eq_or_lt with ha|ha
  · have hz : K = 0 := le_antisymm (hle.trans ha.ge) hk
    change K^2 ≤ A * _
    simp [hz,← ha]
  let r := K / A
  have hr : 0 ≤ r := div_nonneg hk ha.le
  have hmul := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := r^2)) h₂
  have hi := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmul,hD⟩)
    (quadratic h I g κ hr)
  rw [ENNReal.toReal_mul,ENNReal.toReal_add hmul hD,ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r),
    ENNReal.toReal_ofReal (sq_nonneg r)] at hi
  change 2*r*K ≤ r^2*A + _ at hi
  change K^2 ≤ A * _
  unfold r at hi
  field_simp at hi
  linarith only [hi]

end
end Column.Mirror
