-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.KernelOrder
public import Column.Coordinates

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

/-- A cross-section of the solid under a cap is a disk. Below
the latitude of the cap edge, the cone bounds it. Above it, the unit ball does. -/
theorem cone_section {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1)
    (y u : ℝ) :
    let v : V := !₂[z,y,u]
    (‖v‖ < 1 ∧ t*‖v‖ < z) ↔
      y^2+u^2 < (if z ≤ t then z^2/t^2-z^2 else 1-z^2) := by
  intro v
  have hv : ‖v‖^2 = z^2+y^2+u^2 := Falling.realV_sq _
  have hn := norm_nonneg v
  have ht' := ht.1
  have hz' := hz.1
  split
  next h =>
    have htpos := hz'.trans_le h
    have he : y^2+u^2 < z^2/t^2-z^2 ↔ ‖v‖ < z/t := by
      rw [← sq_lt_sq₀ hn (div_pos hz' htpos).le, div_pow, hv]
      constructor <;> intro hi <;> linarith
    rw [he,lt_div_iff₀ htpos,mul_comm t]
    exact ⟨fun hh => hh.2, fun hh => ⟨lt_of_mul_lt_mul_right (by simpa using hh.trans_le h) htpos.le,hh⟩⟩
  next h =>
    have he : y^2+u^2 < 1-z^2 ↔ ‖v‖ < 1 := by
      rw [← sq_lt_sq₀ hn zero_le_one,hv]
      constructor <;> intro hi <;> linarith
    rw [he]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, (mul_le_of_le_one_right ht' hh.le).trans_lt
      (lt_of_not_ge h)⟩⟩

theorem cone_section_nonneg {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
    0 ≤ (if z ≤ t then z^2/t^2-z^2 else 1-z^2) := by
  split
  next h =>
    have he := hz.1.trans_le h
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (by positivity : 0 < t^2)).mpr
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)
  next => exact sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2)

theorem cone_section_empty {t z : ℝ} (ht : 0 ≤ t) (hz : z ∉ Ioc (0:ℝ) 1) (y u : ℝ) :
    let v : V := !₂[z,y,u]
    ¬(‖v‖ < 1 ∧ t*‖v‖ < z) := by
  intro v he
  have hv : ‖v‖^2 = z^2+y^2+u^2 := Falling.realV_sq _
  have hz' := (mul_nonneg ht (norm_nonneg v)).trans_lt he.2
  exact hz ⟨hz',by nlinarith [sq_nonneg y, sq_nonneg u, he.1, norm_nonneg v]⟩

end
end Column.Slab
