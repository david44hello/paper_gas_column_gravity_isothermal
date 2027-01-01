-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LocalMass
public import Column.WallLimit
public import Column.PhysicalUnique

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

def reference (E : ℝ) := exp (-E)
def shifted (δ E y : ℝ) := y + δ*reference E
def heat (δ E y : ℝ) := relativeDensity (shifted δ E y) (reference E)
def slope (δ E y : ℝ) := log (shifted δ E y/reference E)
def ent (δ : ℝ) (f : Gas) (t : ℝ) (z : Point) := heat δ (energy 1 z.1 z.2) (val f t z)
def prod (δ : ℝ) (f : Gas) (t : ℝ) (z : Point) :=
  slope δ (energy 1 z.1 z.2) (val f t z) * net f t z
def inc (x : ℝ) (k : V → ℝ) (v : V) := reference (energy 1 x v) + k v
def pointWeight (x : ℝ) (v : V) := 1+x+‖v‖^2
def first (k : V → ℝ) (v : V) := (1+‖v‖)*k v
def testLog (δ x : ℝ) (k : V → ℝ) (v : V) := slope δ (energy 1 x v) (k v)
def dom (P δ : ℝ) := |log δ|+P+3

theorem ref_pos (E : ℝ) : 0 < reference E := exp_pos _

theorem shifted_pos {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) (E : ℝ) :
    0 < shifted δ E y := add_pos_of_nonneg_of_pos hy (mul_pos hδ (ref_pos E))

theorem heat_pos {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) (E : ℝ) : 0 ≤ heat δ E y :=
  density_nn (shifted_pos hδ hy E).le (ref_pos E)

theorem slope_form {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) (E : ℝ) :
    slope δ E y = log (shifted δ E y) + E := by
  rw [slope,Real.log_div (shifted_pos hδ hy E).ne' (ref_pos E).ne',reference,Real.log_exp,sub_neg_eq_add]

theorem slope_bound {δ y P E : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1) (hy : 0 ≤ y)
    (hP : y ≤ P) (hE : 0 ≤ E) : |slope δ E y| ≤ dom P δ + E := by
  have hl : log δ ≤ slope δ E y := by
    apply Real.log_le_log hδ.1
    apply (le_div_iff₀ (ref_pos E)).mpr
    exact le_add_of_nonneg_left hy
  have hu : shifted δ E y ≤ P+1 := by
    have he : reference E ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hE)
    exact add_le_add hP ((mul_le_of_le_one_left (ref_pos _).le hδ.2).trans he)
  have ht := Real.log_le_sub_one_of_pos (shifted_pos hδ.1 hy E)
  rw [slope_form hδ.1 hy E] at hl ⊢
  unfold dom
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (log δ),neg_le_abs (log δ)]

theorem heat_meas : Measurable (fun p : ℝ × ℝ × ℝ => heat p.1 p.2.1 p.2.2) := by
  unfold heat shifted reference relativeDensity
  fun_prop

end
end Column.HTheorem
