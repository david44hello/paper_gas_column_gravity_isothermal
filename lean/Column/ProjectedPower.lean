-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabFlight
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem positive_power_integral {q : ℝ} (hq : 2 < q) :
    (∫ t in Ioc (0 : ℝ) 1, 8 * t^(q-3)) = 8/(q-2) := by
  have hr : -1 < q - 3 := by linarith
  have hn : q - 3 + 1 ≠ 0 := by linarith
  rw [integral_const_mul,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow hn,
    sub_zero, show q - 3 + 1 = q - 2 by ring]
  ring

theorem projected_power {v : Direction}
    (hu : Measure.map (fun w : Direction => inner ℝ v.val w.val) angular =
      ENNReal.ofReal (1/2) • volume.restrict (Ioc (-1:ℝ) 1))
    {q : ℝ} (hq : 2 < q) :
    Integrable (scattering q v) angular ∧ (∫ w, scattering q v w ∂angular) = 4/(q-2) := by
  let p : Direction → ℝ := fun w => inner ℝ v.val w.val
  let f : ℝ → ℝ := fun t => 8 * t^(q-3)
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator f
  have hp : Measurable p := by
    have hc : Continuous p := by
      unfold p
      fun_prop
    exact hc.measurable
  have hf : Measurable f := by
    unfold f
    fun_prop
  have hg : Measurable g := hf.indicator measurableSet_Ioi
  have hsc : scattering q v = fun w => g (p w) := by
    funext w
    by_cases ht : 0 < inner ℝ v.val w.val <;>
      simp [scattering, g, f, p, ht]
  have hs : Ioi (0 : ℝ) ∩ Ioc (-1 : ℝ) 1 = Ioc (0 : ℝ) 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨h, _, h'⟩
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, by linarith, h'⟩
  change Measure.map p angular =
    ENNReal.ofReal (1/2) • volume.restrict (Ioc (-1 : ℝ) 1) at hu
  have he : (∫ w, scattering q v w ∂angular) = 4/(q-2) := by
    rw [hsc, ← integral_map hp.aemeasurable hg.aestronglyMeasurable, hu,
      integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    unfold g
    rw [integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, hs]
    unfold f
    rw [positive_power_integral hq]
    ring
  refine ⟨?_, he⟩
  by_contra hn
  rw [integral_undef hn] at he
  exact (div_pos (by norm_num : (0 : ℝ) < 4) (sub_pos.mpr hq)).ne he

end
end Column.Slab
