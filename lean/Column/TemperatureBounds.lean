-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Relatives
public import Column.DriftIdentity

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {θ m H M : ℝ} {w u : V}

def minimumTemp (m H : ℝ) :=
  min 1 (m*(2*π)^(-(3:ℝ)/2) / exp (H/m+5/2))

def maximumTemp (m M : ℝ) := 2+M/m

theorem minimum_pos (hm : 0 < m) (H : ℝ) : 0 < minimumTemp m H := by
  unfold minimumTemp
  positivity

theorem minimum_lt (hm : 0 < m) (hM : 0 ≤ M) (H : ℝ) :
    minimumTemp m H < maximumTemp m M := by
  unfold minimumTemp maximumTemp
  exact (min_le_left _ _).trans_lt (by linarith [div_nonneg hM hm.le])

theorem small_peak (hm : 0 < m) (ht : 0 < θ) (hp : log (peakHeight m θ) ≤ H/m+5/2) :
    minimumTemp m H ≤ θ := by
  unfold minimumTemp
  rcases le_total 1 θ with hθ|hθ
  · exact (min_le_left _ _).trans hθ
  apply (min_le_right _ _).trans
  rw [div_le_iff₀ (exp_pos _),mul_comm θ]
  have hq := (Real.log_le_iff_le_exp (peak_pos hm ht)).mp hp
  have hr : (2*π)^(-(3:ℝ)/2) ≤ (2*π*θ)^(-(3:ℝ)/2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_of_le_one_right (by positivity) hθ) (by norm_num)
  have hstep := (mul_le_mul_of_nonneg_left hr (div_pos hm ht).le).trans hq
  rw [div_mul_eq_mul_div] at hstep
  exact (div_le_iff₀ ht).mp hstep

theorem lower_temp (hm : 0 < m) (ht : 0 < θ) (hh : 0 ≤ H)
    (hMass : mass (cloud m 1 θ 0) = ENNReal.ofReal m)
    (hE : amount 1 (cloud m 1 θ 0) = ENNReal.ofReal (m*(5/2*θ)))
    (hs : entropySize (cloud m 1 θ u) ≤ ENNReal.ofReal H) :
    minimumTemp m H ≤ θ := by
  have hl := log_lower hm ht u
  rw [shift_mass,hMass,shift_relative,sub_self,hE] at hl
  have hprod := hl.trans (add_le_add_left hs _)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/θ),
    ← ENNReal.ofReal_add hh (by positivity)] at hprod
  have hs' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ H+1/θ*(m*(5/2*θ)))] at hs'
  apply small_peak hm ht
  have hlow : log (peakHeight m θ) ≤ (ENNReal.ofReal (log (peakHeight m θ))).toReal := by
    rcases le_total (log (peakHeight m θ)) 0 with h|h
    · exact h.trans ENNReal.toReal_nonneg
    · exact (ENNReal.toReal_ofReal h).ge
  have hq := (mul_le_mul_of_nonneg_right hlow hm.le).trans hs'
  rw [show 1/θ*(m*(5/2*θ)) = 5/2*m by field_simp] at hq
  rw [← sub_le_iff_le_add, le_div_iff₀ hm]
  linarith only [hq]

theorem drift_and_upper (hm : 0 < m) (ht : 0 < θ) (hM : 0 ≤ M)
    (hw : w 0 = 0) (hu : u 0 = 0)
    (hE : ∀ a : V, amount 1 (cloud m 1 θ a) = ENNReal.ofReal (m*(‖a‖^2/2+5/2*θ)))
    (hrel : ∀ a : V, a 0 = 0 → relative (cloud m 1 θ u) a ≤
      ENNReal.ofReal (M+m*(‖w-a‖^2/2))) :
    u = w ∧ θ ≤ maximumTemp m M := by
  have h (a : V) (ha : a 0 = 0) :
      m*(‖u-a‖^2/2+5/2*θ) ≤ M+m*(‖w-a‖^2/2) := by
    have hv := hrel a ha
    rwa [shift_relative,hE,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv
  have hu' : u = w := drift_unique hm hu hw (fun a ha =>
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hm.le).trans (h a ha))
  refine ⟨hu',?_⟩
  have hs := h w hw
  rw [hu',sub_self,norm_zero] at hs
  unfold maximumTemp
  rw [← sub_le_iff_le_add',le_div_iff₀ hm]
  nlinarith only [hs,hm,mul_pos hm ht]

end
end Column.Isolated
