-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SegmentIntegral
public import Column.TransportCalculus
public import Column.ScalarEnergy

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {a m : ℝ}

theorem transport_deriv (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (F : C(Site,ℝ)) (w : Direction)
    (hw : w.val 0 ≠ 0) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => transport a m F z w)
      (m*(sourceAt F x w-transport a m F x w)/w.val 0) x := by
  let b := legStart w
  let H := fun y : ℝ => exp (-m*((y-b)/w.val 0)) *
      (transport a m F b w+m*∫ t in (-(y-b)/w.val 0)..0,
        exp (-m*t)*sourceAt F (b-t*w.val 0) w)
  have hd : HasDerivAt H (m*(sourceAt F x w-H x)/w.val 0) x :=
    leg_derivative (m := m) (b := b) (c := transport a m F b w)
      (sourceAt_cont F w) hw x
  have he : (fun z => transport a m F z w) =ᶠ[𝓝 x] H := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    dsimp only [H,b]
    rw [neg_div,segment_integral ha hm F hy w hw]
  rw [show transport a m F x w = H x from he.eq_of_nhds]
  exact hd.congr_of_eventuallyEq he

end
end Column.Slab
