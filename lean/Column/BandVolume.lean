-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SpeedBox

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {A H : ℝ}

private lemma band_box_measure {a b : ℝ} (ha : 0 ≤ a) (s : Set V) :
    space (Ioc a b ×ˢ s) = ENNReal.ofReal (b-a) * volume s := by
  have hs : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hx => lt_of_le_of_lt ha hx.1
  rw [space,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left hs,Real.volume_Ioc]

private lemma inner_subset (hH : H ∈ Ioc (0:ℝ) A) :
    Ioc (A^2) (2*A^2) ×ˢ speedBox 0 A H ⊆ strip A H := by
  rintro ⟨x,v⟩ ⟨⟨hl,hu⟩,⟨h0,h1⟩,hv⟩
  refine ⟨⟨?_,?_⟩,hv⟩
  · change A^2 ≤ ‖v‖^2/2 + 1*x
    linarith [sq_nonneg ‖v‖]
  have hs : ‖v‖^2 = (v 0)^2+(v 1)^2+(v 2)^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,sq_abs,add_assoc]
  change ‖v‖^2/2 + 1*x ≤ 4*A^2
  linarith [pow_le_pow_left₀ h0.le h1 2,horizontal_bound hv,
    pow_le_pow_left₀ hH.1.le hH.2 2,sq_nonneg A]

private lemma outer_le (hA : 1 ≤ A) (H : ℝ) :
    space (strip A H) ≤ space (Ioc 0 (4*A^2) ×ˢ speedBox (-3*A) (3*A) H) := by
  apply measure_mono_ae
  filter_upwards [Shape.space_pos] with z hz
  intro h
  have hu : ‖z.2‖^2/2 + 1*z.1 ≤ 4*A^2 := h.1.2
  exact ⟨⟨hz,by linarith [sq_nonneg ‖z.2‖]⟩,(in_speedBox hA hz.le h).1⟩

theorem band_volume (hA : 1 ≤ A) (hH : H ∈ Ioc (0:ℝ) A) :
    Integrable (bandMark A H) space ∧
    A^3*H^2 ≤ (∫ z, bandMark A H z ∂space) ∧
    (∫ z, bandMark A H z ∂space) ≤ 24*(A^3*H^2) := by
  have h := outer_le hA H
  rw [band_box_measure le_rfl,sub_zero] at h
  have hf := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := 4*A^2))
    (box_finite (-3*A) (3*A) H)
  have hm := strip_meas A H
  unfold bandMark
  rw [integrable_indicator_iff hm,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  refine ⟨integrableOn_const (h.trans_lt hf).ne,?_,?_⟩
  · refine le_trans ?_ (ENNReal.toReal_mono (h.trans_lt hf).ne (measure_mono (inner_subset hH)))
    rw [band_box_measure (sq_nonneg A),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by nlinarith [sq_nonneg A] : 0 ≤ 2*A^2-A^2),
      ← measureReal_def,box_real (zero_le_one.trans hA) hH.1.le]
    exact le_of_eq (by ring)
  · refine le_trans (ENNReal.toReal_mono hf.ne h) ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← measureReal_def,
      box_real (by linarith) hH.1.le]
    exact le_of_eq (by ring)

end
end Column.HTheorem
