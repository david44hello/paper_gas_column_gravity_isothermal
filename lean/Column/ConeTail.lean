-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabFlight
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma upper_caps {μ : Measure ℝ}
    (htail : ∀ t ∈ Icc (0:ℝ) 1, μ (Ioi t) = ENNReal.ofReal ((1-t)/2))
    (t : ℝ) (ht : 0 ≤ t) :
    μ (Ioi t) = ENNReal.ofReal ((1 - min t 1)/2) := by
  rcases le_total t 1 with h | h
  · rw [min_eq_left h]
    exact htail t ⟨ht,h⟩
  · have h₁ : μ (Ioi 1) = 0 := by
      simpa using htail 1 ⟨zero_le_one,le_rfl⟩
    rw [min_eq_right h, sub_self, zero_div, ENNReal.ofReal_zero]
    exact measure_mono_null (Ioi_subset_Ioi h) h₁

private lemma lower_caps {μ : Measure ℝ}
    (hsym : ∀ t : ℝ, μ (Iio (-t)) = μ (Ioi t))
    (htail : ∀ t ∈ Icc (0:ℝ) 1, μ (Ioi t) = ENNReal.ofReal ((1-t)/2))
    (a : ℝ) (ha : a ≤ 0) :
    μ (Iio a) = ENNReal.ofReal ((1+a)/2) := by
  have h := hsym (-a)
  rw [neg_neg, upper_caps htail (-a) (by linarith)] at h
  rw [h]
  rcases le_total (-a) 1 with h' | h'
  · rw [min_eq_left h', sub_neg_eq_add]
  · rw [min_eq_right h', sub_self, zero_div, ENNReal.ofReal_zero,
      ENNReal.ofReal_of_nonpos (by linarith : (1+a)/2 ≤ 0)]

private lemma closed_lower_caps {μ : Measure ℝ}
    (hlo : ∀ x : ℝ, x ≤ 0 → μ (Iio x) = ENNReal.ofReal ((1+x)/2))
    (a : ℝ) (ha : a < 0) :
    μ (Iic a) = ENNReal.ofReal ((1+a)/2) := by
  apply le_antisymm
  · have hc : Continuous (fun x : ℝ => ENNReal.ofReal ((1+x)/2)) := by
      have hf : Continuous (fun x : ℝ => (1+x)/2) := by fun_prop
      exact ENNReal.continuous_ofReal.comp hf
    have hlim : Tendsto (fun x : ℝ => ENNReal.ofReal ((1+x)/2))
        (𝓝[>] a) (𝓝 (ENNReal.ofReal ((1+a)/2))) :=
      (hc.tendsto a).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hlim
    have hright : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
    have hneg : ∀ᶠ x in 𝓝[>] a, x < 0 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)
    filter_upwards [hright,hneg] with x hax hx
    rw [← hlo x hx.le]
    apply measure_mono
    intro y hy
    exact lt_of_le_of_lt (show y ≤ a from hy) hax
  · rw [← hlo a ha.le]
    apply measure_mono
    intro y hy
    exact le_of_lt (show y < a from hy)

private lemma uniform_caps_Iic (a : ℝ) :
    (ENNReal.ofReal (1/2) • volume.restrict (Ioc (-1:ℝ) 1)) (Iic a) =
      ENNReal.ofReal ((1 + min a 1)/2) := by
  have hi : Iic a ∩ Ioc (-1 : ℝ) 1 = Ioc (-1) (min a 1) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,
      fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  rw [smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic, hi, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  congr 1
  ring

theorem law_from_caps {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : ∀ t : ℝ, μ (Iio (-t)) = μ (Ioi t))
    (htail : ∀ t ∈ Icc (0:ℝ) 1, μ (Ioi t) = ENNReal.ofReal ((1-t)/2)) :
    μ = ENNReal.ofReal (1/2) • volume.restrict (Ioc (-1:ℝ) 1) := by
  let _ : IsProbabilityMeasure
      (ENNReal.ofReal (1/2) • volume.restrict (Ioc (-1:ℝ) 1)) := by
    constructor
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
      show (1/2 : ℝ) * (1 - (-1)) = 1 by ring, ENNReal.ofReal_one]
  apply Measure.ext_of_Iic
  intro a
  rw [uniform_caps_Iic]
  rcases lt_or_ge a 0 with ha | ha
  · rw [min_eq_left (by linarith : a ≤ 1)]
    exact closed_lower_caps (lower_caps hsym htail) a ha
  · have hn : 0 ≤ (1 - min a 1)/2 := by
      linarith [min_le_right a (1:ℝ)]
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ _),
      measure_univ, upper_caps htail a ha, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hn]
    congr 1
    ring

end
end Column.Slab
