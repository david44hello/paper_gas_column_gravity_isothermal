-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeLocal
public import Column.RateUpper

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

open Rates

variable {g θ q : ℝ}

theorem space_pos : ∀ᵐ z ∂space, 0 < z.1 := by
  unfold space
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

theorem weight_integrable (hg : 0 < g) (hθ : 0 < θ) (hq : 5 < q) :
    Integrable (weight g θ q) space := by
  obtain ⟨a,_,h⟩ := profile_integral hg hθ (by norm_num : (0:ℝ) ≤ 0)
    (by linarith : 0 < q) (by linarith : 5+(0:ℝ)-0 < q)
  have H := (h 2 le_rfl).mul (show 0 ≤ (3:ℝ)^q by positivity)
  let F := fun z : Point => (3:ℝ)^q * profile θ 0 q 2 (energy g z.1 z.2)
  have hF : (∫⁻ z, ENNReal.ofReal (F z) ∂space) < ⊤ := by
    have hmeas : Measurable (fun z => ENNReal.ofReal (F z)) := by
      unfold F profile kernel energy
      fun_prop
    rw [space,lintegral_prod _ hmeas.aemeasurable]
    simpa only [F,integralWeight,Rates.weighted,momentWeight,zero_div,Real.rpow_zero,one_mul]
      using! H.estimate.trans_lt ENNReal.ofReal_lt_top
  have hmeas : Measurable (weight g θ q) := by unfold weight energy; fun_prop
  refine ⟨hmeas.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  apply lt_of_le_of_lt _ hF
  apply lintegral_mono_ae
  filter_upwards [space_pos] with z hz
  have hE : 0 < energy g z.1 z.2 := by unfold energy; positivity
  let s := 1+2*energy g z.1 z.2/θ
  have hs : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  have hs' := zero_lt_one.trans_le hs
  have hl : 1 ≤ sqrt s := Real.le_sqrt_of_sq_le (by linarith)
  apply ENNReal.ofReal_le_ofReal
  change ‖s^(-q/2)‖ ≤ 3^q * (s^(-(0:ℝ)/2) * (sqrt s+2)^(-q))
  rw [Real.norm_eq_abs,abs_of_pos (by positivity),neg_zero,zero_div,Real.rpow_zero,one_mul]
  rw [show s^(-q/2) = (sqrt s)^(-q) by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hs'.le]; congr 1; ring]
  exact rescale_power (by norm_num) (by positivity) (by linarith) (by positivity) (by linarith)

theorem dominated_tail {w : ℝ → State} {v : State} (hv : Integrable v space)
    (hw : ∀ᶠ t in atTop, Integrable (w t) space)
    (h : ∀ᶠ t in atTop, ∀ᵐ z ∂space, |w t z| ≤ v z) : localized atTop w := by
  intro ε hε
  filter_upwards [(tail_small hv).eventually (gt_mem_nhds hε)] with R hR
  filter_upwards [hw,h] with t hi he
  apply lt_of_le_of_lt _ hR
  apply integral_mono_ae hi.abs.integrableOn hv.abs.integrableOn
  filter_upwards [ae_restrict_of_ae he] with z hz
  exact hz.trans (le_abs_self _)

end
end Column.Shape
