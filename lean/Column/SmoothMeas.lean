-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Version

@[expose] public section
namespace Column.Versions
open MeasureTheory Filter Set Real Column.Stability
open scoped ENNReal Topology
noncomputable section

theorem smoothValue_meas {B : Launch → ℝ → ℝ} {R : Launch → ℝ}
    (hb : Measurable (Function.uncurry B)) (hr : Measurable R) :
    Measurable (Function.uncurry (smoothValue B R)) := by
  let F (n : ℕ) (p : (Launch × ℝ) × ℝ) :=
    B p.1.1 (shrink (start p.1.1) (R p.1.1) p.1.2 n p.2)
  have hF (n : ℕ) : Measurable (F n) := by
    have hq : Measurable (fun p : (Launch × ℝ) × ℝ => p.1.1) :=
      measurable_fst.comp measurable_fst
    have hs : Measurable (fun p : (Launch × ℝ) × ℝ =>
        shrink (start p.1.1) (R p.1.1) p.1.2 n p.2) := by
      unfold shrink
      fun_prop
    exact hb.comp (hq.prodMk hs)
  let A (n : ℕ) (p : Launch × ℝ) :=
    ∫ s in Ioo (0 : ℝ) 1, F n (p, s)
  have hA (n : ℕ) : Measurable (A n) := by
    exact ((hF n).stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable
  exact Measurable.limsup (f := A) hA

end
end Column.Versions
