-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FastBound

@[expose] public section
namespace Column.Weights
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {m l b c : ℝ}

theorem remove_fast (hl : 0 < l) (hb : 0 < b) (hc : c ∈ Ioc (0:ℝ) 1)
    {r t d K : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hw : fastWeight l b c t r * d ≤ K) :
    d ≤ K * exp (-(b*c^(l/(1+l))/2)*(r^l+t^(l/(1+l)))) := by
  let u := l/(1+l)
  have hu : 0 < u := by unfold u; positivity
  have hr' : 0 < r := by linarith
  have hc' := hc.1
  have hct : c^u * t^u ≤ (1+c*t)^u := by
    rw [← Real.mul_rpow hc'.le ht]
    exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left one_pos.le) hu.le
  have hcr : c^u * r^l ≤ r^l :=
    mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hc'.le hc.2 hu.le)
  have hsum : b*c^u/2*(r^l+t^u) ≤ b*max (r^l) ((1+c*t)^u) := by
    have hi := add_le_add (hcr.trans (le_max_left (r^l) ((1+c*t)^u)))
      (hct.trans (le_max_right (r^l) _))
    linarith only [mul_le_mul_of_nonneg_left hi hb.le]
  have he := Real.exp_le_exp.mpr hsum
  have hw' : exp (b*c^u/2*(r^l+t^u)) ≤ fastWeight l b c t r :=
    he.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hr (by norm_num)))
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right hw' hd).trans hw

/-- Theorem 6.2(i) from the propagated exponential tail, the estimate
on large energies with the exponential weight, and the bounded-energy estimate. -/
theorem fast_profile (hl : 0 < l) (hb : 0 < b) (hc : c ∈ Ioc (0:ℝ) 1)
    (htail : tailBound f m l (8*b)) (hh : high f m (fastWeight l b c)) (hs : low f m 7) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ᵐ z ∂space,
      error f m t z ≤ C * exp (-B*(radius z^l+t^(l/(1+l)))) := by
  have hc' := hc.1
  obtain ⟨K,hK,hk⟩ := uniform_weight hh hs (fast_slow hl hb hc')
    (fast_finite hl hb hc' htail)
  refine ⟨b*c^(l/(1+l))/2,K,by positivity,hK,fun t ht => ?_⟩
  filter_upwards [radius_ge,hk t ht] with z hz hh
  exact remove_fast hl hb hc hz ht (abs_nonneg _) hh

end
end Column.Weights
