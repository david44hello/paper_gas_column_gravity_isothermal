-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandInitial
public import Column.BandScale
public import Column.UnitSlow

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Column.Units Versions

variable {f : Gas} {g θ α p m c θ₀ q k d : ℝ}

private theorem return_exp {b r : ℝ} (hg : 0 < g) (hb : 0 < b)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop,
      exp (-C*s^r) ≤ comparison (convertGas g b f) 1 1 m s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C*t^r) ≤ comparison f g (b^2) m t := by
  obtain ⟨C,hC,hs⟩ := h
  refine ⟨C*(g/b)^r,by positivity,?_⟩
  filter_upwards [(rescale_late hg hb).eventually hs,eventually_ge_atTop (0:ℝ)] with t ht ht'
  change exp (-C*(g*t/b)^r) ≤ comparison (convertGas g b f) 1 1 m (g*t/b) at ht
  rw [scale_comparison hg hb,show g*t/b = g/b*t by ring,
    Real.mul_rpow (by positivity) ht'] at ht
  rw [← mul_assoc,neg_mul] at ht
  exact ht

/-- Theorem 1.2(i), with physical gravity and temperature. -/
theorem physical_hot (hg : 0 < g) (hθ : 0 < θ)
    (hf : ∀ T : ℝ, 0 < T → ∃ P, PhysicalLocal T g θ α p P f)
    (hp : 6 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hH : (∫⁻ z : Point, ENNReal.ofReal (relativeDensity (val f 0 z)
        (barometric m g θ (energy g z.1 z.2))) ∂space) ≠ ⊤)
    (hα : α < 1) (hc : 0 < c) (hhot : θ < θ₀)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * exp (-energy g x v / θ₀) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C*t^((2:ℝ)/3)) ≤ comparison f g θ m t := by
  let b := sqrt θ
  have hb : 0 < b := Real.sqrt_pos.mpr hθ
  have hs : b^2 = θ := Real.sq_sqrt hθ.le
  rw [← hs] at hf hH ⊢
  rw [← scale_entropy hg hb] at hH
  have he : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * exp (-(1/θ₀)*(energy g x v)^((2:ℝ)/2)) ≤ f 0 x v := by
    filter_upwards [h₀] with x hx hx'
    filter_upwards [hx hx'] with v hv
    simpa only [div_self (two_ne_zero (α := ℝ)),Real.rpow_one,neg_mul,
      div_mul_eq_mul_div,one_mul,neg_div] using hv
  obtain ⟨a,ha',h⟩ := scale_exp_initial hg hb hc he
  rw [div_self (two_ne_zero (α := ℝ)),Real.rpow_one] at h
  have hβ : 1/θ₀*b^2 < 1 := by
    rw [hs,div_mul_eq_mul_div,one_mul,div_lt_one (hθ.trans hhot)]
    exact hhot
  refine return_exp hg hb (local_hot (local_scale hg hb hf) hp ha hm hH hα ha' hβ ?_)
  simpa only [Real.rpow_one] using h

/-- Theorem 1.2(ii), with the unscaled power tail of the introduction. -/
theorem physical_power (hg : 0 < g) (hθ : 0 < θ)
    (hf : ∀ T : ℝ, 0 < T → ∃ P, PhysicalLocal T g θ α p P f)
    (hp : 6 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hH : (∫⁻ z : Point, ENNReal.ofReal (relativeDensity (val f 0 z)
        (barometric m g θ (energy g z.1 z.2))) ∂space) ≠ ⊤)
    (hc : 0 < c) (hq : 7 < q)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, c*(1+‖v‖^2+x)^(-q/2) ≤ f 0 x v) :
    p ≤ q ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      C*t^(5-q) ≤ comparison f g θ m t := by
  let b := sqrt θ
  have hb : 0 < b := Real.sqrt_pos.mpr hθ
  have hs : b^2 = θ := Real.sq_sqrt hθ.le
  rw [← hs] at hf hH ⊢
  rw [← scale_entropy hg hb] at hH
  obtain ⟨a,ha',h⟩ := scale_power_initial hg hb hq hc h₀
  obtain ⟨hpq,C,hC,hc'⟩ := local_power (local_scale hg hb hf) hp ha hm hH ha' hq h
  refine ⟨hpq,C*(g/b)^(5-q),by positivity,?_⟩
  filter_upwards [(rescale_late hg hb).eventually hc',eventually_ge_atTop (0:ℝ)] with t ht ht'
  change C*(g*t/b)^(5-q) ≤ comparison (convertGas g b f) 1 1 m (g*t/b) at ht
  rw [scale_comparison hg hb,show g*t/b = g/b*t by ring,
    Real.mul_rpow (by positivity) ht',← mul_assoc] at ht
  exact ht

/-- The lower bound of Theorem 1.4(ii). -/
theorem physical_stretched (hg : 0 < g) (hθ : 0 < θ)
    (hf : ∀ T : ℝ, 0 < T → ∃ P, PhysicalLocal T g θ α p P f)
    (hp : 6 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hH : (∫⁻ z : Point, ENNReal.ofReal (relativeDensity (val f 0 z)
        (barometric m g θ (energy g z.1 z.2))) ∂space) ≠ ⊤)
    (hα : α < 1) (hc : 0 < c) (hd : 0 < d) (hk : 0 < k) (hk' : k < 2)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c*exp (-d*(energy g x v)^(k/2)) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C*t^(k/(1+k))) ≤ comparison f g θ m t := by
  let b := sqrt θ
  have hb : 0 < b := Real.sqrt_pos.mpr hθ
  have hs : b^2 = θ := Real.sq_sqrt hθ.le
  rw [← hs] at hf hH ⊢
  rw [← scale_entropy hg hb] at hH
  obtain ⟨a,ha',h⟩ := scale_exp_initial hg hb hc h₀
  refine return_exp hg hb (local_stretched (local_scale hg hb hf) hp ha hm hH hα ha'
    (mul_pos hd (Real.rpow_pos_of_pos (sq_pos_of_pos hb) (k/2))) hk hk' ?_)
  filter_upwards [h] with x hx hx'
  filter_upwards [hx hx'] with v hv _ _
  exact hv

end
end Column.HTheorem
