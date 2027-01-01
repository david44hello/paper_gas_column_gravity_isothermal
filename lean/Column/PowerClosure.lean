-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PowerWeight

@[expose] public section
namespace Column.Weights
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Rates
variable {f : Gas} {m p q c : ℝ}

theorem remove_power (hp : q < p) (hc : c ∈ Ioc (0:ℝ) 1)
    {t r d C : ℝ} (ht : 0 ≤ t) (hr : 1 ≤ r) (hd : 0 ≤ d)
    (hh : powerWeight p q c t r * d ≤ C) :
    d ≤ (C/c^(p-q))*(r^(-q)*(r+t)^(-(p-q))) := by
  have hc' := hc.1
  have hr' : 0 < r := by linarith
  have hs : c*(r+t) ≤ r+(1+c*t) := by nlinarith [mul_le_of_le_one_left hr'.le hc.2]
  have he := Real.rpow_le_rpow (by positivity) hs (sub_nonneg.mpr hp.le)
  rw [Real.mul_rpow hc'.le (by positivity)] at he
  have h := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hr'.le q)) hd).trans hh
  rw [Real.rpow_neg hr'.le, Real.rpow_neg (by positivity : 0 ≤ r+t)]
  field_simp
  convert h using 1
  ring

/-- The pointwise estimate of Theorem 6.1(i), given finite weighted bounds
on bounded time intervals and the two estimates at large and bounded energies. -/
theorem power_profile (hq : 6 < q) (hp : q < p) (hc : c ∈ Ioc (0:ℝ) 1)
    (h : finiteOn f m (powerWeight p q c))
    (hh : high f m (powerWeight p q c)) (hl : low f m q) :
    powerProfile f 1 1 m p q := by
  obtain ⟨K,hK,hk⟩ := uniform_weight hh hl (power_slow hc.1 (by linarith) hp) h
  have hc' := hc.1
  refine ⟨K/c^(p-q),by positivity,fun t ht => ?_⟩
  filter_upwards [hk t ht,radius_ge] with z hz hr
  have he : 1 ≤ 1+2*energy 1 z.1 z.2 := Real.one_le_sqrt.mp hr
  have hr' : radius z^(-q) = (1+2*energy 1 z.1 z.2)^(-q/2) := by
    rw [radius, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith),
      show 1/2*(-q) = -q/2 by ring]
  have hh' := remove_power hp hc ht hr (abs_nonneg _) hz
  rw [hr'] at hh'
  simpa only [profile,kernel,div_one,radius,error,val] using hh'

end
end Column.Weights
