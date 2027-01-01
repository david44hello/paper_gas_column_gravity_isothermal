-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TransportData

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem odd_pair_bound {d u v : ℝ} (hs : 0 ≤ d*(u*v)) (hu : u ≠ 0) (hv : v ≠ 0) (a b : ℝ) :
    2*d*a*b ≤ (d*v)*(a^2/u) + (d*u)*(b^2/v) := by
  apply sub_nonneg.mp
  calc
    0 ≤ d*(u*v)*(a/u-b/v)^2 := mul_nonneg hs (sq_nonneg _)
    _ = (d*v)*(a^2/u) + (d*u)*(b^2/v) - 2*d*a*b := by
      field_simp [hu, hv]
      ring

theorem odd_moment {q : ℝ} (hq : 5 ≤ q) (v : Direction) :
    Integrable (fun w => oddKernel q v w * w.val 0) angular ∧
    (∫ w, oddKernel q v w * w.val 0 ∂angular) = 4/(q-1)*v.val 0 := by
  have hq' : 2 < q := by linarith
  have hi := scattering_vel_int (scattering_integral hq' v).1
  have hj := scattering_vel_int (scattering_integral hq' (reflected v)).1
  have he : (fun w : Direction => oddKernel q v w * w.val 0) =
      (fun w : Direction =>
        (scattering q v w * w.val 0 - scattering q (reflected v) w * w.val 0) *
          (2 : ℝ)⁻¹) := by
    funext w
    unfold oddKernel
    ring
  rw [he]
  constructor
  · exact (hi.sub hj).mul_const _
  · rw [integral_mul_const, integral_sub hi hj, scattering_vector hq' v,
      scattering_vector hq' (reflected v), reflected_vertical]
    ring

end
end Column.Slab
