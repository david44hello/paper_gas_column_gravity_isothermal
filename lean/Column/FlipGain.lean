-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.OddPair

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma gain_integrable {q : ℝ} (hq : 5 ≤ q) {f : Direction → ℝ}
    (hf : Measurable f) (bf : ∀ v, |f v| ≤ 1) (v : Direction) :
    Integrable (fun w => scattering q v w * f w) angular := by
  have hq' : 2 < q := by linarith
  have hs := (scattering_integral hq' v).1
  refine hs.mono ((measurable_scattering q v).mul hf).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro w
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (bf w)

private lemma half_diff_integral {g h : Direction → ℝ}
    (hg : Integrable g angular) (hh : Integrable h angular) :
    Integrable (fun w => (g w - h w) / 2) angular ∧
    (∫ w, (g w - h w) / 2 ∂angular) =
      ((∫ w, g w ∂angular) - (∫ w, h w ∂angular)) / 2 := by
  simp only [div_eq_mul_inv]
  constructor
  · exact (hg.sub hh).mul_const (2 : ℝ)⁻¹
  · rw [integral_mul_const, integral_sub hg hh]

theorem gain_flip {q : ℝ} (hq : 5 ≤ q) {f : Direction → ℝ}
    (hf : Measurable f) (bf : ∀ v, |f v| ≤ 1) (v : Direction) :
    angularGain q (fun w => f (reflected w)) v = angularGain q f (reflected v) := by
  have hi : Integrable (fun w => scattering q v w * f (reflected w)) angular :=
    gain_integrable hq (hf.comp reflected_mp.measurable)
      (fun w => bf (reflected w)) v
  unfold angularGain
  rw [← integral_reflected hi]
  simp only [reflected_twice, scattering_flip q v]

theorem gain_odd {q : ℝ} (hq : 5 ≤ q) {f : Direction → ℝ}
    (hf : Measurable f) (bf : ∀ v, |f v| ≤ 1) (v : Direction) :
    (∫ w, oddKernel q v w * ((f w-f (reflected w))/2) ∂angular) =
      (angularGain q f v - angularGain q f (reflected v))/2 := by
  have h (u : Direction) :
      Integrable (fun w => scattering q u w * ((f w-f (reflected w))/2)) angular ∧
      (∫ w, scattering q u w * ((f w-f (reflected w))/2) ∂angular) =
        (angularGain q f u - angularGain q f (reflected u))/2 := by
    have hi := gain_integrable hq hf bf u
    have hj : Integrable (fun w => scattering q u w * f (reflected w)) angular :=
      gain_integrable hq (hf.comp reflected_mp.measurable)
        (fun w => bf (reflected w)) u
    rw [← gain_flip hq hf bf u]
    unfold angularGain
    simp only [← mul_div_assoc, mul_sub]
    exact half_diff_integral hi hj
  simp only [oddKernel, div_mul_eq_mul_div, sub_mul]
  rw [(half_diff_integral (h v).1 (h (reflected v)).1).2,
    (h v).2, (h (reflected v)).2, reflected_twice]
  ring

end
end Column.Slab
