-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Exhaustion

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

theorem init_control {f : Gas} {δ m : ℝ} (hm : 0 < m) (hd : δ ∈ Ioc (0:ℝ) 1)
    (h₀ : Integrable (val f 0) space) (hf : Measurable (val f 0)) (hn : ∀ z, 0 ≤ val f 0 z)
    (hH : entropy f m 0 ≠ ⊤)
    (hi : Integrable (fun z : Point => reference (energy 1 z.1 z.2)) space)
    (hpt : ∀ y E : ℝ, 0 ≤ y → heat δ E y ≤
      relativeDensity y (factor m*reference E) + (|log (factor m)|+1)*y + reference E) :
    Integrable (ent δ f 0) space ∧
    (∫ z, ent δ f 0 z ∂space) ≤ (entropy f m 0).toReal +
      (|log (factor m)|+1)*(∫ z, val f 0 z ∂space) +
        ∫ z, reference (energy 1 z.1 z.2) ∂space := by
  let D : Point → ℝ := fun z =>
    relativeDensity (val f 0 z) (factor m * reference (energy 1 z.1 z.2))
  have hE : Measurable (fun z : Point => energy 1 z.1 z.2) :=
    Isolated.E_meas 1
  have hr : Measurable (fun z : Point => reference (energy 1 z.1 z.2)) :=
    hE.neg.exp
  have hb : Measurable (fun z : Point => factor m * reference (energy 1 z.1 z.2)) :=
    measurable_const.mul hr
  have hDm : Measurable D := by
    exact ((hf.mul (hf.div hb).log).sub hf).add hb
  have hDn : ∀ᵐ z ∂space, 0 ≤ D z := by
    exact ae_of_all _ fun z =>
      density_nn (hn z) (mul_pos (factor_pos hm) (ref_pos (energy 1 z.1 z.2)))
  have hDeq : (∫⁻ z, ENNReal.ofReal (D z) ∂space) = entropy f m 0 := by
    simp only [D, entropy, barometric, factor, reference, mul_one, div_one]
  have hDi : Integrable D space := by
    refine ⟨hDm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hDn, hDeq]
    exact lt_top_iff_ne_top.mpr hH
  have hDint : (∫ z, D z ∂space) = (entropy f m 0).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hDn hDm.aestronglyMeasurable, hDeq]
  have hem : Measurable (ent δ f 0) := by
    have ha : Measurable (fun z : Point => (δ, energy 1 z.1 z.2, val f 0 z)) :=
      measurable_const.prodMk (hE.prodMk hf)
    exact heat_meas.comp ha
  let C : ℝ := |log (factor m)| + 1
  let B : Point → ℝ := fun z =>
    D z + C * val f 0 z + reference (energy 1 z.1 z.2)
  have hCi : Integrable (fun z => C * val f 0 z) space :=
    h₀.const_mul C
  have hsum : Integrable (fun z => D z + C * val f 0 z) space :=
    hDi.add hCi
  have hBi : Integrable B space := hsum.add hi
  have hle : ∀ z, ent δ f 0 z ≤ B z := by
    intro z
    exact hpt (val f 0 z) (energy 1 z.1 z.2) (hn z)
  have hei : Integrable (ent δ f 0) space := by
    refine hBi.mono' hem.aestronglyMeasurable (ae_of_all _ ?_)
    intro z
    have hen : 0 ≤ ent δ f 0 z :=
      heat_pos hd.1 (hn z) (energy 1 z.1 z.2)
    rw [Real.norm_of_nonneg hen]
    exact hle z
  refine ⟨hei, (integral_mono hei hBi hle).trans_eq ?_⟩
  dsimp only [B]
  rw [integral_add hsum hi, integral_add hDi hCi, integral_const_mul, hDint]

end
end Column.HTheorem
