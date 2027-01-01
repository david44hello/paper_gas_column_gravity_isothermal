-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PowerTail
public import Column.BandHot
public import Column.BandStretched

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Versions
variable {f : Gas} {α p m c β q k d : ℝ}

theorem log_cost (ha : α ∈ Ioc (0:ℝ) 1) : 0 ≤ -log (1-α) :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr ha.2) (sub_le_self _ ha.1.le))

/-- Theorem 4.1(i) for a solution with a possibly different bound on every finite interval. -/
theorem local_hot (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f) (hp : 6 < p)
    (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hα : α < 1) (hc : 0 < c) (hβ : β < 1)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, c * exp (-β * energy 1 x v) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C*t^((2:ℝ)/3)) ≤ comparison f 1 1 m t := by
  obtain ⟨C,hC,h⟩ := tune_hot hβ hc hm (lossBudget_nn f m (log_cost ha))
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t hh ht
  obtain ⟨A,K,l,hA,hK,hl,ht',hle,hb⟩ := hh
  have hn (e : ℝ) : 0 < barometric m 1 1 e := by unfold barometric; positivity
  have hmeas : Measurable (barometric m 1 1) := by unfold barometric; fun_prop
  refine hle.trans ((band_local hf ht.le hp ha hm hH hA ⟨zero_lt_one,hA⟩ hK hl hn hmeas
    (Or.inr ⟨hα,rfl⟩) (fun e he => (hb e he).1) (fun _ _ => le_rfl) ht' ?_).elim fun h₁ h₂ => h₁.trans h₂)
  filter_upwards [h₀] with x hx hx'
  filter_upwards [hx hx'] with v hv _ he
  exact (hb _ he).2.trans hv

/-- Theorem 4.1(ii), including full accommodation and the order constraint. -/
theorem local_power (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f) (hp : 6 < p)
    (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hc : 0 < c) (hq : 7 < q)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, c*(1+2*energy 1 x v)^(-q/2) ≤ f 0 x v) :
    p ≤ q ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      C*t^(5-q) ≤ comparison f 1 1 m t := by
  obtain ⟨P₀,h₁⟩ := hf 1 zero_lt_one
  obtain ⟨C,hC,h⟩ := local_tail hf hp ha hm hH hc (by linarith : 0 < q) h₀
  refine ⟨order_initial h₁ hc h₀,C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  obtain ⟨A,-,h₁,h₂⟩ := h t (zero_le_one.trans ht)
  rw [max_eq_right ht] at h₁
  exact h₁.trans h₂

theorem local_stretched (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f) (hp : 6 < p)
    (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hα : α < 1) (hc : 0 < c) (hd : 0 < d) (hk : 0 < k) (hk' : k < 2)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, horizontal 1 v → 1 ≤ energy 1 x v → c*exp (-d*(energy 1 x v)^(k/2)) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C*t^(k/(1+k))) ≤ comparison f 1 1 m t := by
  obtain ⟨C,hC,h⟩ := tune_stretched hk hk' hd hc hm (lossBudget_nn f m (log_cost ha))
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t hh ht
  obtain ⟨A,K,l,hA,hK,hl,ht',hle,hb⟩ := hh
  refine hle.trans ((band_local (b := fun _ => l) hf ht.le hp ha hm hH hA ⟨zero_lt_one,hA⟩ hK hl
    (fun _ => hl) measurable_const (Or.inr ⟨hα,rfl⟩) (fun _ _ => le_rfl)
    (fun e he => (hb e he).1) ht' ?_).elim fun h₁ h₂ => h₁.trans h₂)
  filter_upwards [h₀] with x hx hx'
  filter_upwards [hx hx'] with v hv hh he
  exact (hb _ he).2.trans (hv hh ((one_le_pow₀ hA).trans he.1))

/-- The cylindrical hypothesis in Theorem 6.2(ii). -/
theorem local_cylinder (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f) (hp : 6 < p)
    (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hα : α < 1) (hc : 0 < c) (hd : 0 < d) (hk : 0 < k) (hk' : k < 2)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1^2 + v 2^2 ≤ 1 →
      c*exp (-d*(1+2*energy 1 x v)^(k/2)) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C*t^(k/(1+k))) ≤ comparison f 1 1 m t := by
  refine local_stretched hf hp ha hm hH hα hc (by positivity : 0 < d*3^(k/2)) hk hk' ?_
  filter_upwards [h₀] with x hx hx'
  filter_upwards [hx hx'] with v hv hhor he
  refine le_trans ?_ (hv (by linarith only [horizontal_bound hhor]))
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply Real.exp_le_exp.mpr
  have hE := zero_le_one.trans he
  have hh := Real.rpow_le_rpow (by positivity) (show 1+2*energy 1 x v ≤ 3*energy 1 x v by linarith)
    (by positivity : 0 ≤ k/2)
  rw [Real.mul_rpow (by norm_num) hE] at hh
  linarith only [mul_le_mul_of_nonneg_left hh hd.le]

end
end Column.HTheorem
