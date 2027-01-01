-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Equation
public import Column.Lower

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p S m : ℝ}

theorem power_order (hf : BoundedSolution f g θ α p S)
    {q c : ℝ} (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy g x v)^(-q/2) ≤ f 0 x v) :
    p ≤ q := by
  by_contra! h
  have hg := hf.gravity
  have hpq : 0 < (p-q)/2 := by linarith
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hpq).eventually (eventually_gt_atTop (S/c)))
  let X := max 0 (R/(2*g))
  have hx : volume (Ioi X) ≠ 0 := by simp
  obtain ⟨x,hx',h₁,h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hx
    (ae_restrict_of_ae (h₀.and (hf.bound 0 le_rfl)))
  have hxp : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx'
  have hxR : R < x*(2*g) := (div_lt_iff₀ (by positivity)).mp
    (lt_of_le_of_lt (le_max_right _ _) hx')
  obtain ⟨v, hv, hw⟩ := ((h₁ hxp).and (h₂ hxp)).exists
  let T := 1+2*g*x+‖v‖^2
  have hT : 0 < T := by unfold T; positivity
  have hlarge := (div_lt_iff₀ hc).mp (hR T (by unfold T; nlinarith [sq_nonneg ‖v‖]))
  have hb := mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hT (-p/2))
  rw [mul_right_comm, ← Real.rpow_add hT, show (p-q)/2 + -p/2 = -q/2 by ring,
    mul_comm _ c] at hb
  rw [show 1+2*energy g x v = T by unfold energy T; ring] at hv
  exact (not_lt_of_ge (hv.trans hw)) hb

/-- Theorem 1.2(i) for a uniformly bounded solution. -/
theorem slow_hot (hf : Solution f g θ α p) (hm : 0 < m)
    (ha : α < 1) {c θ₀ : ℝ} (hc : 0 < c) (hhot : θ < θ₀)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * exp (-energy g x v / θ₀) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C * t ^ ((2:ℝ)/3)) ≤ comparison f g θ m t := by
  obtain ⟨S, hS⟩ := hf.bounded
  exact hot_physical hS hm ha hc hhot h₀

/-- Theorem 1.2(ii) for a uniformly bounded solution. -/
theorem slow_power (hf : Solution f g θ α p) (hm : 0 < m)
    {q c : ℝ} (hq : 7 < q) (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+‖v‖^2+x)^(-q/2) ≤ f 0 x v) :
    p ≤ q ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      C*t^(5-q) ≤ comparison f g θ m t := by
  obtain ⟨S, hS⟩ := hf.bounded
  obtain ⟨d, hd, hi⟩ := change_weight hS hq hc h₀
  exact ⟨power_order hS hd hi, algebraic_physical hS hm hq hd hi⟩

/-- Theorem 4.1(i), with inverse temperature β and the wall at unit temperature. -/
theorem unit_hot (hf : Solution f 1 1 α p) (hm : 0 < m)
    (ha : α < 1) {c β : ℝ} (hc : 0 < c) (hb : 0 < β) (hhot : β < 1)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * exp (-β * energy 1 x v) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C * t ^ ((2:ℝ)/3)) ≤ comparison f 1 1 m t := by
  apply slow_hot hf hm ha hc (one_lt_inv₀ hb |>.mpr hhot)
  simpa only [div_inv_eq_mul, neg_mul, mul_comm β] using h₀

/-- Theorem 4.1(ii) in the energy weight, including a fully diffuse wall. -/
theorem unit_power (hf : Solution f 1 1 α p) (hm : 0 < m)
    {q c : ℝ} (hq : 7 < q) (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy 1 x v)^(-q/2) ≤ f 0 x v) :
    p ≤ q ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      C*t^(5-q) ≤ comparison f 1 1 m t := by
  obtain ⟨S, hS⟩ := hf.bounded
  exact ⟨power_order hS hc h₀, algebraic_physical hS hm hq hc h₀⟩

/-- Theorem 6.2(ii), in fact at arbitrary positive gravity and temperature. -/
theorem cylinder (hf : Solution f g θ α p) (hm : 0 < m)
    (ha : α < 1) {c b k : ℝ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hk' : k < 2)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1 ^ 2 + v 2 ^ 2 ≤ 1 →
      c * exp (-(b*(1+2*energy g x v)^(k/2))) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C * t^(k/(1+k))) ≤ comparison f g θ m t := by
  obtain ⟨S, hS⟩ := hf.bounded
  exact cylinder_lower hS hm ha hc hb hk hk' h₀

/-- Theorem 1.4(ii) with the physical initial weight. -/
theorem stretched (hf : Solution f g θ α p) (hm : 0 < m)
    (ha : α < 1) {c b k : ℝ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hk' : k < 2)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * exp (-b*(energy g x v)^(k/2)) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C * t^(k/(1+k))) ≤ comparison f g θ m t := by
  have hg := hf.gravity
  apply cylinder hf hm ha hc hb hk hk'
  filter_upwards [h₀] with x hx hxp
  filter_upwards [hx hxp] with v hv _
  have he : 0 ≤ energy g x v := by unfold energy; positivity
  apply le_trans _ hv
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (rpow_le_rpow he (by linarith) (by positivity)) hb.le))) hc.le

end
end Column
