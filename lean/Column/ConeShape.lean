-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabFlight

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open scoped Pointwise in
theorem cone_eq {t : ℝ} (ht : 0 ≤ t) :
    (Ioo (0 : ℝ) 1 • (Subtype.val '' {w : Direction | t < w.val 0})) =
      {v : V | ‖v‖ < 1 ∧ t*‖v‖ < v 0} := by
  ext v
  constructor
  · rintro ⟨r, hr, u, ⟨w, hw, rfl⟩, rfl⟩
    change t < w.val 0 at hw
    have hw1 : ‖w.val‖ = 1 := by simp
    have hn : ‖r • w.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hw1, mul_one]
    change ‖r • w.val‖ < 1 ∧ t * ‖r • w.val‖ < (r • w.val) 0
    rw [hn]
    refine ⟨hr.2, ?_⟩
    change t * r < r * w.val 0
    rw [mul_comm t r]
    exact mul_lt_mul_of_pos_left hw hr.1
  · rintro ⟨hv, h⟩
    have hpos : 0 < v 0 :=
      lt_of_le_of_lt (mul_nonneg ht (norm_nonneg v)) h
    have hp : 0 < ‖v‖ := by
      apply norm_pos_iff.mpr
      intro he
      rw [he] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hcoord : t < (‖v‖⁻¹ • v) 0 := by
      change t < ‖v‖⁻¹ * v 0
      rw [mul_comm, ← div_eq_mul_inv]
      exact (lt_div_iff₀ hp).2 h
    refine ⟨‖v‖, ⟨hp, hv⟩, ‖v‖⁻¹ • v,
      ⟨⟨‖v‖⁻¹ • v, hu⟩, hcoord, rfl⟩, ?_⟩
    change ‖v‖ • (‖v‖⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

end
end Column.Slab
