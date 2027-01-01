-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Spatial

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem density_increment {T α p P : ℝ} {f : Gas} (hf : OnInterval T α p P f) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → 0 ≤ d+l → d+r ≤ T →
      along (val f (d+r)) (a,y,z) r - along (val f (d+l)) (a,y,z) l =
        ∫ u in l..r, along (net f (d+u)) (a,y,z) u := by
  filter_upwards [hf.flights] with a ha
  intro ha0
  filter_upwards [ha ha0] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd
  intro l r hl hlr hr hdl hdr
  obtain ⟨hac, hder⟩ := hd.2 l r hl hlr hr hdl hdr
  have hinc :
      traceVal f 1 a y z d r - traceVal f 1 a y z d l =
        ∫ u in l..r, net f (d+u) (point (a,y,z) u) := by
    rw [← hac.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder] with u hu hmem
    have hm : u ∈ uIcc l r := ⟨hmem.1.le, hmem.2⟩
    rw [(hu hm).deriv]
    simp only [net, point, Q_eq, loss, traceVal, slice, div_one]
  unfold along
  rw [← mul_sub, intervalIntegral.integral_const_mul]
  simpa only [val, point, traceVal, slice, div_one] using
    congrArg (fun x : ℝ => a * x) hinc

end
end Column.Ancient
