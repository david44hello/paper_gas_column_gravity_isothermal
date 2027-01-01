-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorInvariants
public import Column.WindowLimit

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Mirror Falling

/-- In unit gravity this map takes a falling-frame label to its
physical position. It also advances a physical point by time s if
no wall contact intervenes. -/
def drift (s : ℝ) (z : Point) : Point :=
  (z.1 + s * z.2 0 - s^2/2, !₂[z.2 0-s,z.2 1,z.2 2])

theorem drift_add (s t : ℝ) (z : Point) : drift t (drift s z) = drift (s+t) z := by
  apply Prod.ext
  · change z.1 + s * z.2 0 - s^2/2 + t * (z.2 0 - s) - t^2/2 =
      z.1 + (s+t) * z.2 0 - (s+t)^2/2
    ring
  ext i
  fin_cases i
  · change z.2 0 - s - t = z.2 0 - (s+t)
    ring
  · rfl
  · rfl

theorem drift_original (G : Gas) (s : ℝ) (z : Point) :
    original G s (drift s z) = G s (z.1+s*z.2 0) z.2 := by
  have hv : fallingVelocity s (drift s z).2 = z.2 := by
    ext i
    fin_cases i
    · exact sub_add_cancel _ _
    · rfl
    · rfl
  rw [original,hv]
  exact congrArg (fun x => G s x z.2) (sub_add_cancel _ _)

theorem drift_active {s : ℝ} {z : Point} (hs : active s z) : 0 < (drift s z).1 :=
  sub_pos.mpr hs.2


end
end Column.Isolated
