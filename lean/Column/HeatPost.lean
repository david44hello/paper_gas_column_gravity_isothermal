-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {k : V → ℝ} {δ x : ℝ}

def pairCost (k : V → ℝ) := uqPost (fun _ _ => 1) k

theorem first_nonneg (hk : ∀ v, 0 ≤ k v) (v : V) : 0 ≤ first k v :=
  mul_nonneg (by positivity) (hk v)

theorem pair_cost_ub (hk : ∀ v, 0 ≤ k v) (p : UqConfig) :
    pairCost k p ≤ first k p.1.1 * first k p.1.2 := by
  let v := p.1.1
  let w := p.1.2
  have h : ‖v-w‖ ≤ (1+‖v‖)*(1+‖w‖) := by
    linarith [norm_sub_le v w,mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  simp only [pairCost,uqPost,one_mul,first]
  exact (mul_le_mul_of_nonneg_right h (mul_nonneg (hk v) (hk w))).trans_eq
    (mul_mul_mul_comm _ _ _ _)

theorem pair_cost_int (hk : ∀ v, 0 ≤ k v) (hkm : Measurable k) (hi : Integrable (first k)) :
    Integrable (pairCost k) uqMeasure := by
  have hm : Measurable (pairCost k) := by unfold pairCost uqPost; fun_prop
  refine (uq_pair_product hi hi).1.mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  have hn : 0 ≤ pairCost k p := by
    simp only [pairCost,uqPost,one_mul]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hk _) (hk _))
  rw [Real.norm_of_nonneg hn]
  exact pair_cost_ub hk p

def raised (δ x : ℝ) (k : V → ℝ) := fun v => shifted δ (energy 1 x v) (k v)

theorem pair_diff_point (hd : δ ∈ Ioc (0:ℝ) 1) (hk : ∀ v, 0 ≤ k v) (x : ℝ) (p : UqConfig) :
    pairCost (raised δ x k) p - pairCost k p ≤
      δ * (first (inc x k) p.1.1 * first (inc x k) p.1.2) := by
  have hb (r s u v : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (r+δ*u)*(s+δ*v)-r*s ≤ δ*((u+r)*(v+s)) := by
    have hn := mul_nonneg hd.1.le (mul_nonneg hr hs)
    have hm := mul_nonneg (mul_nonneg hd.1.le (sub_nonneg.mpr hd.2)) (mul_nonneg hu hv)
    linarith only [hn,hm]
  have hi : ∀ v, 0 ≤ inc x k v := fun v => add_nonneg (ref_pos _).le (hk v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_cost_ub hi p) hd.1.le)
  simp only [pairCost,uqPost,one_mul,raised,shifted,inc,← mul_sub]
  rw [mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (hb _ _ _ _ (hk _) (hk _) (ref_pos _).le (ref_pos _).le)
    (norm_nonneg _)

theorem cost_first_int (hd : δ ∈ Ioc (0:ℝ) 1) (hk : ∀ v, 0 ≤ k v) (hkm : Measurable k)
    (hi : Integrable (first (inc x k))) :
    Integrable (first k) ∧ Integrable (first (raised δ x k)) := by
  constructor
  · refine hi.mono' (by unfold first; fun_prop) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (first_nonneg hk v)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ref_pos _).le) (by positivity)
  · refine hi.mono' (by unfold first raised shifted reference energy; fun_prop) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (first_nonneg (k := raised δ x k) (fun w => (shifted_pos hd.1 (hk w) _).le) v)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change k v+δ*reference (energy 1 x v) ≤ reference (energy 1 x v)+k v
    rw [add_comm]
    exact add_le_add (mul_le_of_le_one_left (ref_pos _).le hd.2) le_rfl

end
end Column.HTheorem
