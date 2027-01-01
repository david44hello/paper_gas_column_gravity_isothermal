-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.WindowLinear
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Metric

namespace Grid
variable (G : Grid)

theorem scale_pos (n : ℕ) : 0 < G.scale n :=
  add_pos_of_pos_of_nonneg G.pos (Nat.cast_nonneg n)

theorem large : Tendsto G.scale atTop atTop :=
  tendsto_atTop_add_const_left _ G.start tendsto_natCast_atTop_atTop

def volumeFactor : ℝ := 2*G.η^4*volume.real (ball (0:V) 1)

theorem factor_pos : 0 < G.volumeFactor := by
  have hη := G.small.1
  have hB : 0 < volume.real (ball (0:V) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne
  unfold volumeFactor
  positivity

theorem width_pos (n : ℕ) : 0 < (G.box n).width := by
  have h := G.small.1
  have h' := G.scale_pos n
  change 0 < 2*G.η*G.scale n
  positivity

theorem area_volume (n : ℕ) :
    space ((G.box n).area) =
      volume (closedBall (G.scale n • (!₂[-1,3,1] : V)) (G.η*G.scale n)) := by
  have h : Ioc (0:ℝ) 1 ∩ Ioi 0 = Ioc 0 1 :=
    inter_eq_left.mpr fun _ hx => hx.1
  simp only [space,box,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,h,
    Real.volume_Ioc,sub_zero,ENNReal.ofReal_one,one_mul]

theorem area_finite (n : ℕ) : space ((G.box n).area) < ⊤ := by
  rw [area_volume]
  exact (isCompact_closedBall _ _).measure_lt_top

theorem volume_formula (n : ℕ) :
    (G.box n).width * space.real (G.box n).area = G.volumeFactor * G.scale n ^ 4 := by
  have hη := G.small.1
  have hL := G.scale_pos n
  have hdim : Module.finrank ℝ V = 3 := by simp [V]
  rw [measureReal_def,G.area_volume,← measureReal_def,
    Measure.addHaar_real_closedBall _ _ (mul_pos hη hL).le,hdim]
  unfold volumeFactor box
  dsimp
  ring

theorem box_value (D : State) (n : ℕ) :
    observe (fixed D) (G.box n) =
      (G.box n).width * ∫ z in (G.box n).area, D z ∂space := by
  have h := G.width_pos n
  simp only [observe,clock,ite_eq_left h,spatial,fixed,setIntegral_const,smul_eq_mul,
    Real.volume_real_Icc_of_le (neg_nonpos.mpr h.le),zero_sub,neg_neg]

theorem box_lower {D : State} (hd : Integrable D space) (n : ℕ) (c : ℝ)
    (h : ∀ᵐ z ∂space, z ∈ (G.box n).area → c ≤ D z) :
    G.volumeFactor * G.scale n ^ 4 * c ≤ observe (fixed D) (G.box n) := by
  have : IsFiniteMeasure (space.restrict (G.box n).area) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact G.area_finite n⟩
  rw [G.box_value,← G.volume_formula,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (G.width_pos n).le
  simpa only [setIntegral_const,smul_eq_mul] using
    setIntegral_mono_on_ae (integrable_const c) hd.integrableOn (G.box n).measurable h

theorem box_upper {D : State} (hd : Integrable D space) (n : ℕ) (c : ℝ)
    (h : ∀ᵐ z ∂space, z ∈ (G.box n).area → D z ≤ c) :
    observe (fixed D) (G.box n) ≤ G.volumeFactor * G.scale n ^ 4 * c := by
  have : IsFiniteMeasure (space.restrict (G.box n).area) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact G.area_finite n⟩
  rw [G.box_value,← G.volume_formula,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (G.width_pos n).le
  simpa only [setIntegral_const,smul_eq_mul] using
    setIntegral_mono_on_ae hd.integrableOn (integrable_const c) (G.box n).measurable h

end Grid

end
end Column.Ancient
