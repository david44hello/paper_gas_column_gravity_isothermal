-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Spatial

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem wall_cancels {k : V → ℝ} {α : ℝ}
    (h : ∀ᵐ q ∂rays, reconciled k α q)
    (hi : Integrable (fun q => q.1 * k (minus q)) rays) :
    (∫ q, q.1 * k (plus q) ∂rays) = (∫ q, q.1 * k (minus q) ∂rays) := by
  calc
    (∫ q, q.1 * k (plus q) ∂rays) =
        ∫ q, (1-α) * (q.1 * k (minus q)) + rate q * (α * flux k) ∂rays := by
      apply integral_congr_ae
      filter_upwards [h] with q hq
      unfold reconciled at hq
      rw [hq]
      unfold rate
      ring
    _ = (∫ q, q.1 * k (minus q) ∂rays) := by
      rw [integral_add (hi.const_mul (1-α)) (rate_integrable.mul_const (α * flux k)),
        integral_const_mul, integral_mul_const, rate_integral]
      unfold flux
      ring

theorem edge_formula (f : Gas) (t : ℝ) (q : Ray) :
    edge (val f) (fun _ => 0) (t,q) = q.1 * f t 0 (plus q) ∧
    edge (val f) duration (t,q) = q.1 * f t 0 (minus q) := by
  simp [edge, along, val, point, duration, plus, minus, wallSpeed, height]

end
end Column.Ancient
