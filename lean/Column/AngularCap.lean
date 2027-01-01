-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Exchange

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def cap : Set Direction := {σ | 1/2 < |σ.val 0|}

private lemma cap_open : IsOpen cap := by
  have h : Continuous (fun σ : Direction => σ.val 0) := by
    fun_prop
  unfold cap
  exact isOpen_lt continuous_const h.abs

theorem cap_measurable : MeasurableSet cap := by
  exact cap_open.measurableSet

private lemma cap_nonempty : cap.Nonempty := by
  let e : Direction :=
    ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
      simp [EuclideanSpace.single]⟩
  refine ⟨e, ?_⟩
  change (1 : ℝ) / 2 < |(EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0|
  norm_num [EuclideanSpace.single]

open MeasureTheory.Measure in
private lemma sphere_ball_pos (σ : Direction) {r : ℝ}
    (hr : 0 < r) :
    0 < (volume : Measure V).toSphere (Metric.ball σ r) := by
  have hu : 0 < (volume : Measure V) (Metric.ball (0 : V) 1) :=
    Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self one_pos⟩
  refine lt_of_lt_of_le ?_
    (Measure.toSphereBallBound_mul_measure_unitBall_le_toSphere_ball volume hr σ)
  exact ENNReal.mul_pos (ENNReal.coe_pos.mpr (toSphereBallBound_pos _ _)).ne' hu.ne'

private lemma sphereArea_cap_pos : 0 < Stability.sphereArea cap := by
  obtain ⟨σ, hσ⟩ := cap_nonempty
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp cap_open σ hσ
  unfold Stability.sphereArea
  exact lt_of_lt_of_le (sphere_ball_pos σ hr) (measure_mono hsub)

theorem cap_pos : 0 < angular cap := by
  change 0 < Stability.sphereProb cap
  rw [Stability.sphereProb, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine pos_iff_ne_zero.mpr (mul_ne_zero ?_ sphereArea_cap_pos.ne')
  simpa only [Ne, ENNReal.inv_eq_zero] using Stability.sphereArea_univ_ne_top

end
end Column.Mirror
