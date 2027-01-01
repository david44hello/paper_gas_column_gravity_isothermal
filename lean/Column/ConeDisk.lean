-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabFlight
public import Column.Coordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem disk_volume {r : ℝ} (hr : 0 ≤ r) :
    volume {p : ℝ × ℝ | p.1^2+p.2^2 < r} = ENNReal.ofReal (r*π) := by
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => !₂[p.1,p.2]
  have hF : MeasurePreserving F := by
    have h : MeasurePreserving
        (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) := by
      apply PiLp.volume_preserving_toLp
    convert h.comp (volume_preserving_finTwoArrow ℝ).symm using 1
    funext p
    ext i
    fin_cases i <;> rfl
  have hd : {p : ℝ × ℝ | p.1^2+p.2^2 < r} =
      F ⁻¹' Metric.ball 0 (√r) := by
    ext p
    rw [mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_zero_right,
      Real.lt_sqrt (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change p.1^2+p.2^2 < r ↔ ‖p.1‖^2+‖p.2‖^2 < r
    simp only [Real.norm_eq_abs, sq_abs]
  have hs : ENNReal.ofReal (√r) ^ 2 = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg r), Real.sq_sqrt hr]
  rw [hd, ← Measure.map_apply hF.measurable measurableSet_ball, hF.map_eq,
    EuclideanSpace.volume_ball_fin_two]
  rw [hs, ENNReal.ofReal_mul hr]

end
end Column.Slab
