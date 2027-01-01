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

def diskSq (t z : ℝ) := if z ≤ t then z^2/t^2-z^2 else 1-z^2

private theorem disk_piece {t a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : Continuous f)
    (he : ∀ z ∈ Ioc a b, diskSq t z * π = f z)
    (hn : ∀ z ∈ Ioc a b, 0 ≤ f z) :
    (∫⁻ z in Ioc a b, ENNReal.ofReal (diskSq t z * π)) =
      ENNReal.ofReal (∫ z in a..b, f z) ∧
    0 ≤ (∫ z in a..b, f z) := by
  have hi : Integrable f (volume.restrict (Ioc a b)) := by
    have hcc : IntegrableOn f (Icc a b) volume :=
      hf.continuousOn.integrableOn_Icc
    exact hcc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact hn z hz
  rw [intervalIntegral.integral_of_le hab]
  constructor
  · rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact congrArg ENNReal.ofReal (he z hz)
  · exact integral_nonneg_of_ae hnn

private theorem disk_sq_le_one {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    z^2 ≤ 1 := by
  nlinarith [hz.2, mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]

open intervalIntegral in
private theorem disk_square_integral (a b : ℝ) :
    (∫ z in a..b, z^2) = (b^3-a^3)/3 := by
  rw [integral_pow]
  norm_num

private theorem disk_polynomial_integral (t : ℝ) :
    (∫ z in (0:ℝ)..t, z^2 * (1/t^2-1) * π) +
      (∫ z in t..(1:ℝ), (1-z^2) * π) =
      (1-t)*2*π/3 := by
  have hc : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume t 1 :=
    continuous_const.intervalIntegrable _ _
  have hs : IntervalIntegrable (fun z : ℝ => z^2) volume t 1 :=
    (show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub hc hs,
    intervalIntegral.integral_const,
    disk_square_integral, disk_square_integral]
  by_cases ht : t = 0
  · subst t
    norm_num [smul_eq_mul]
    ring
  · norm_num [smul_eq_mul]
    field_simp
    ring

theorem disk_integral {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫⁻ z in Ioc (0:ℝ) 1, ENNReal.ofReal (diskSq t z * π)) =
      ENNReal.ofReal ((1-t)*2*π/3) := by
  have hl := disk_piece (t := t) ht.1
    (fun z => z^2 * (1/t^2-1) * π) (by fun_prop)
    (by
      intro z hz
      rw [diskSq, ite_eq_left hz.2]
      ring)
    (by
      intro z hz
      have htp : 0 < t := lt_of_lt_of_le hz.1 hz.2
      have hcoeff : 0 ≤ 1/t^2-1 := by
        apply sub_nonneg.mpr
        apply (le_div_iff₀ (pow_pos htp 2)).mpr
        rw [one_mul]
        exact disk_sq_le_one ht
      exact mul_nonneg (mul_nonneg (sq_nonneg z) hcoeff) Real.pi_pos.le)
  have hr := disk_piece (t := t) ht.2
    (fun z => (1-z^2) * π) (by fun_prop)
    (by
      intro z hz
      rw [diskSq, ite_eq_right (not_le.mpr hz.1)])
    (by
      intro z hz
      have hz' : z ∈ Icc (0:ℝ) 1 :=
        ⟨ht.1.trans hz.1.le, hz.2⟩
      exact mul_nonneg (sub_nonneg.mpr (disk_sq_le_one hz')) Real.pi_pos.le)
  have hu : Ioc (0:ℝ) 1 = Ioc 0 t ∪ Ioc t 1 := by
    ext z
    simp only [mem_union, mem_Ioc]
    constructor
    · intro hz
      rcases le_or_gt z t with h | h
      · exact Or.inl ⟨hz.1, h⟩
      · exact Or.inr ⟨h, hz.2⟩
    · rintro (hz | hz)
      · exact ⟨hz.1, hz.2.trans ht.2⟩
      · exact ⟨lt_of_le_of_lt ht.1 hz.1, hz.2⟩
  have hd : Disjoint (Ioc (0:ℝ) t) (Ioc t 1) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact (not_lt_of_ge hz.2) hz'.1
  rw [hu, lintegral_union measurableSet_Ioc hd, hl.1, hr.1,
    ← ENNReal.ofReal_add hl.2 hr.2, disk_polynomial_integral]

end
end Column.Slab
