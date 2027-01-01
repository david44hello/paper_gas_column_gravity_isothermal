-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatPost

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {δ p P x : ℝ} {k : V → ℝ}

theorem pair_integral (hk : ∀ v, 0 ≤ k v) (hkm : Measurable k)
    (hd : δ ∈ Ioc (0:ℝ) 1) (hi : Integrable (first (inc x k)))
    (hp : Integrable (uqPair (testLog δ x k) k) uqMeasure)
    (hle : ∀ p : UqConfig, uqPair (testLog δ x k) k p ≤
      (uqGain (fun _ _ => 1) (raised δ x k) p - pairCost k p) / 2) :
    (∫ p, uqPair (testLog δ x k) k p ∂uqMeasure) ≤
      δ * ((∫ v, first (inc x k) v) * ∫ v, first (inc x k) v) / 2 := by
  obtain ⟨hi₀,hiδ⟩ := cost_first_int hd hk hkm hi
  have hm : Measurable (raised δ x k) := by unfold raised shifted reference energy; fun_prop
  have hi₁ := pair_cost_int hk hkm hi₀
  have hi₂ := pair_cost_int (k := raised δ x k) (fun v => (shifted_pos hd.1 (hk _) _).le) hm hiδ
  obtain ⟨hig,he⟩ := uq_exchange (b := fun _ _ => 1) measurable_const hm hi₂
  have hb : Integrable (fun p => uqGain (fun _ _ => 1) (raised δ x k) p - pairCost k p)
      uqMeasure := hig.sub hi₁
  refine (integral_mono hp (hb.div_const 2) hle).trans ?_
  rw [integral_div,integral_sub hig hi₁,he]
  obtain ⟨hj,hj'⟩ := uq_pair_product hi hi
  rw [← hj',← integral_const_mul]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  change (∫ p, pairCost (raised δ x k) p ∂uqMeasure)-(∫ p, pairCost k p ∂uqMeasure) ≤ _
  rw [← integral_sub hi₂ hi₁]
  exact integral_mono (hi₂.sub hi₁) (hj.const_mul δ) (pair_diff_point hd hk x)

theorem log_weight (hd : δ ∈ Ioc (0:ℝ) 1) (hP : 0 ≤ P)
    (hx : 0 < x) {v : V} (hn : 0 ≤ k v) (hb : k v ≤ P) :
    |testLog δ x k v| ≤ dom P δ * pointWeight x v := by
  have ha : 0 ≤ energy 1 x v := by unfold energy; positivity
  refine (slope_bound hd hn hb ha).trans ?_
  have h : 1 ≤ dom P δ := by unfold dom; linarith [abs_nonneg (log δ)]
  unfold energy pointWeight
  linarith [mul_le_mul_of_nonneg_right h hx.le, mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖),
    sq_nonneg ‖v‖]

theorem testLog_meas (δ x : ℝ) (h : Measurable k) : Measurable (testLog δ x k) := by
  unfold testLog slope shifted reference energy
  fun_prop

theorem bounded_log_pair (hk : Fiber k p P x) (hp : 6 < p)
    (hd : δ ∈ Ioc (0:ℝ) 1) (hP : 0 ≤ P) (hx : 0 < x) (hb : ∀ v, k v ≤ P) :
    Integrable (uqPair (testLog δ x k) k) uqMeasure ∧
    (∫ v, testLog δ x k v * Q k v) = ∫ p, uqPair (testLog δ x k) k p ∂uqMeasure := by
  have hc : 0 ≤ dom P δ := by unfold dom; positivity
  refine (uq_weak_single hk.meas hk.pos (hk.cubic hp hx).1 (testLog_meas δ x hk.meas)
    (B := dom P δ * (1+x)) (by positivity) ?_).2
  intro v
  refine (log_weight hd hP hx (hk.pos v) (hb v)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  unfold pointWeight
  linarith [mul_nonneg hx.le (sq_nonneg ‖v‖),norm_nonneg v,mul_nonneg hx.le (norm_nonneg v)]

end
end Column.HTheorem
