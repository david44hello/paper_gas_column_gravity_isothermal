-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatTrace
public import Column.HeatWeight

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {δ x p P D : ℝ} {k : V → ℝ}

theorem inc_fiber (hk : Fiber k p P x)
    (hr : Fiber (fun v => reference (energy 1 x v)) p D x) :
    Fiber (inc x k) p (D+P) x := by
  refine ⟨hr.meas.add hk.meas,fun v => add_nonneg (hr.pos _) (hk.pos v),?_⟩
  filter_upwards [hr.bound,hk.bound] with v hv hv'
  rw [inc,mul_add]
  exact add_le_add hv hv'

def prodDom (δ p P : ℝ) := dom P δ * (4*uqM p P)

theorem prodDom_nonneg (δ p : ℝ) (hP : 0 ≤ P) : 0 ≤ prodDom δ p P :=
  mul_nonneg (by unfold dom; positivity) (mul_nonneg (by norm_num) (uqM_nonneg p P))

theorem fiber_heat (hk : Fiber k p P x) (hp : 6 < p)
    (hd : δ ∈ Ioc (0:ℝ) 1) (hP : 0 ≤ P) (hx : 0 < x)
    (hr : Fiber (fun v => reference (energy 1 x v)) p D x) :
    Integrable (fun v => testLog δ x k v * Q k v) ∧
      (∫ v, ‖testLog δ x k v * Q k v‖) ≤ prodDom δ p P * ∫ v, first (inc x k) v ∧
      (∫ v, testLog δ x k v * Q k v) ≤ δ * uqM p (D+P) * ∫ v, first (inc x k) v := by
  obtain ⟨hi,hb⟩ := first_int (inc_fiber hk hr) hp hx
  obtain ⟨hw,hb'⟩ := first_weighted hk hp hx
  have h₁ := (first_int hk hp hx).1
  obtain ⟨hs,hh⟩ := net_log_bound hk hp hd hP hx h₁ hw hb'
  refine ⟨hs,hh.trans (mul_le_mul_of_nonneg_left
    (integral_mono h₁ hi ?_) (prodDom_nonneg δ p hP)),?_⟩
  · intro v
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ref_pos _).le) (by positivity)
  have hn : 0 ≤ ∫ v, first (inc x k) v := integral_nonneg (first_nonneg (inc_fiber hk hr).pos)
  refine (collision_heat_le hk hp hd hP hx hi).trans ?_
  rw [← mul_assoc]
  refine (half_le_self (mul_nonneg (mul_nonneg hd.1.le hn) hn)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hd.1.le) hn

variable {T α t : ℝ} {f : Gas}

def incCost (f : Gas) (t : ℝ) (z : Point) := first (inc z.1 (f t z.1)) z.2

theorem time_heat (hf : OnInterval T α p P f) (hp : 6 < p) (hP : 0 ≤ P)
    (ht : t ∈ Icc (0:ℝ) T) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hr : ∀ x : ℝ, 0 < x → Fiber (fun v => reference (energy 1 x v)) p D x)
    (hc : Integrable (incCost f t) space) :
    Integrable (prod δ f t) space ∧
    (∫ z, ‖prod δ f t z‖ ∂space) ≤ prodDom δ p P * (∫ z, incCost f t z ∂space) ∧
    (∫ z, prod δ f t z ∂space) ≤ δ*uqM p (D+P)*(∫ z, incCost f t z ∂space) := by
  have ht' : Measurable (fun z : Point => (t,z)) := measurable_const.prodMk measurable_id
  have hm := (heat_net_meas (δ := δ) hf).comp ht'
  change Measurable (prod δ f t) at hm
  rw [space,integral_prod _ hc]
  refine aggregate (A := prodDom δ p P) (B := δ*uqM p (D+P)) hm hc.integral_prod_left ?_
  filter_upwards [hf.fiber ht,ae_restrict_mem measurableSet_Ioi] with x hk hx
  exact fiber_heat hk hp hd hP hx (hr x hx)

end
end Column.HTheorem
