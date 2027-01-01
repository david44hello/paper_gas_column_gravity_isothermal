-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Column.DriftMoment

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {θ m : ℝ} {w : V}

theorem shift_mass (m θ : ℝ) (w : V) :
    mass (cloud m 1 θ w) = mass (cloud m 1 θ 0) := by
  have hm := ENNReal.measurable_ofReal.comp (cloud_meas m 1 θ w)
  have hF : Measurable (fun z => ENNReal.ofReal (cloud m 1 θ w z)) := hm
  rw [mass, ← translated _ hF w]
  simp [mass,cloud]

theorem shift_relative (m θ : ℝ) (w a : V) :
    relative (cloud m 1 θ w) a = amount 1 (cloud m 1 θ (w-a)) := by
  let F := fun z : Point =>
    ENNReal.ofReal (energy 1 z.1 (z.2-a) * cloud m 1 θ w z)
  have hm : Measurable F := by unfold F energy; have := cloud_meas m 1 θ w; fun_prop
  change (∫⁻ z, F z ∂space) = _
  rw [← translated F hm a,amount]
  apply lintegral_congr
  intro z
  simp only [F,cloud,E,add_sub_cancel_right,sub_sub_eq_add_sub]

def peakHeight (m θ : ℝ) := m / θ * (2*π*θ)^(-(3:ℝ)/2)

theorem cloud_form (m θ : ℝ) (w : V) (z : Point) :
    cloud m 1 θ w z = peakHeight m θ * exp (-energy 1 z.1 (z.2-w)/θ) := by
  simp only [cloud,barometric,peakHeight,mul_one]

theorem peak_pos (hm : 0 < m) (ht : 0 < θ) : 0 < peakHeight m θ := by
  unfold peakHeight
  positivity

theorem log_lower (hm : 0 < m) (ht : 0 < θ) (w : V) :
    ENNReal.ofReal (log (peakHeight m θ)) * mass (cloud m 1 θ w) ≤
    entropySize (cloud m 1 θ w) +
      ENNReal.ofReal (1/θ) * relative (cloud m 1 θ w) w := by
  let M := cloud m 1 θ w
  have hM : Measurable M := cloud_meas _ _ _ _
  have hm' : Measurable (fun z => ENNReal.ofReal (M z * |log (M z)|)) :=
    ENNReal.measurable_ofReal.comp (hM.mul
      (continuous_abs.measurable.comp (Real.measurable_log.comp hM)))
  unfold mass entropySize relative
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hm']
  apply lintegral_mono
  intro z
  have hpos : 0 < M z := by
    rw [show M = cloud m 1 θ w from rfl,cloud_form]
    exact mul_pos (peak_pos hm ht) (exp_pos _)
  have he : log (M z) = log (peakHeight m θ)-energy 1 z.1 (z.2-w)/θ := by
    unfold M
    rw [cloud_form,Real.log_mul (peak_pos hm ht).ne' (exp_pos _).ne', Real.log_exp]
    ring
  by_cases hp : 0 ≤ log (peakHeight m θ)
  · dsimp only
    rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/θ)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    change log (peakHeight m θ) * M z ≤ M z * |log (M z)| +
      1/θ * (energy 1 z.1 (z.2-w) * M z)
    have hl := mul_le_mul_of_nonneg_left (le_abs_self (log (M z))) hpos.le
    rw [he] at hl ⊢
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [hl]
  simp [ENNReal.ofReal_eq_zero.mpr (not_le.mp hp).le]

end
end Column.Isolated
