-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {m α : ℝ} {u : History}

theorem Linear.translate (hu : Linear m α u) (b : Past) :
    Linear m α (earlier b u) := by
  have hb : b.val ≤ 0 := b.property
  constructor
  · have hshift : Measurable (fun p : ℝ × Point => (p.1 + b.val, p.2)) :=
      (measurable_fst.add measurable_const).prodMk measurable_snd
    exact hu.measurable.comp hshift
  · filter_upwards [hu.paths] with a ha
    intro hpos
    filter_upwards [ha hpos] with y hy
    filter_upwards [hy] with z hz
    filter_upwards
      [(measurePreserving_add_right volume b.val).quasiMeasurePreserving.ae hz]
      with d hd
    change reflection α u a y z (d + b.val) ∧
      onFlight m u a y z (d + b.val) at hd
    constructor
    · intro hneg
      exact hd.1 (lt_of_le_of_lt (add_le_of_nonpos_right hb) hneg)
    · have hval : value (earlier b u) a d = value u a (d + b.val) := by
        funext s v
        unfold value earlier
        rw [add_right_comm d s b.val]
      have hray : ray (earlier b u) a y z d = ray u a y z (d + b.val) := by
        funext s
        exact congrFun (congrFun hval s) (vel a y z s)
      intro l r hl hlr hr hdr
      have htime : d + b.val + r ≤ 0 := by
        rw [add_right_comm d b.val r]
        exact add_nonpos hdr hb
      rw [hray, hval]
      exact hd.2 l r hl hlr hr htime

end
end Column.Ancient
