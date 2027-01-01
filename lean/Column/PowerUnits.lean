-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PowerClosure
public import Column.FastUnits

@[expose] public section
namespace Column.Weights
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Column.Units Stability Rates
variable {f : Gas} {m q p c g a θ : ℝ}

theorem change_time {x t r d : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hr : 0 < r) (hd : 0 < d) :
    (x+d*t)^(-r) ≤ (min 1 d)^(-r)*(x+t)^(-r) := by
  by_cases h : x+t = 0
  · have ht' : t = 0 := by linarith
    simp [show x = 0 by linarith,ht', Real.zero_rpow (neg_ne_zero.mpr hr.ne')]
  have hl : 0 < x+t := lt_of_le_of_ne (by positivity) (Ne.symm h)
  rw [← Real.mul_rpow (by positivity) hl.le]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  rw [mul_add]
  exact add_le_add (mul_le_of_le_one_left hx (min_le_left _ _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) ht)

theorem change_profile (hg : 0 < g) (ha : 0 < a) (hp : q < p)
    {z : Point} (hz : 1 ≤ radius z) {t : ℝ} (ht : 0 ≤ t) :
    Rates.profile 1 q (p-q) (g*t/a) (energy 1 z.1 z.2) ≤
      (min 1 (g/a))^(-(p-q)) *
      Rates.profile (a^2) q (p-q) t (energy g (a^2/g*z.1) (a • z.2)) := by
  have hh := change_time (sqrt_nonneg (1+2*energy 1 z.1 z.2)) ht (sub_pos.mpr hp) (div_pos hg ha)
  have hr := Real.one_le_sqrt.mp hz
  have hn : 0 ≤ 1+2*energy 1 z.1 z.2 := by linarith
  unfold Rates.profile Rates.kernel
  rw [div_one,mul_div_assoc (2:ℝ) (energy g _ _) _,energy_scale hg ha,
    mul_left_comm ((min 1 (g/a))^(-(p-q)))]
  rw [div_mul_eq_mul_div] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem scaled_power (hg : 0 < g) (ha : 0 < a) (hp : q < p)
    (h : powerProfile (convertGas g a f) 1 1 m p q) :
    powerProfile f g (a^2) m p q := by
  obtain ⟨K,hK,hk⟩ := h
  let D := (min 1 (g/a))^(-(p-q))
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 < a^5/g := by positivity
  have hx : 0 < a^2/g := by positivity
  refine ⟨K*D/(a^5/g),by positivity,fun t ht => ?_⟩
  have hi := (hk (g*t/a) (by positivity)).and radius_ge
  filter_upwards [(space_map (inv_pos.mpr hx) (inv_pos.mpr ha)).ae hi] with z hz
  obtain ⟨h1,h2⟩ := hz
  have hh : error (convertGas g a f) m (g*t/a) ((a^2/g)⁻¹*z.1,a⁻¹ • z.2) ≤ _ := h1
  have hb := hh.trans (mul_le_mul_of_nonneg_left (change_profile hg ha hp h2 ht) hK.le)
  rw [scale_error hg ha,mul_inv_cancel_left₀ hx.ne',smul_inv_smul₀ ha.ne',← mul_assoc K] at hb
  rw [div_mul_eq_mul_div,le_div_iff₀ hA,mul_comm]
  exact hb

end
end Column.Weights
