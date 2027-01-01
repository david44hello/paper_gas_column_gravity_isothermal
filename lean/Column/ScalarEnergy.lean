-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TransportData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma scaled_derivative_integral {u : ℝ} (hu : u ≠ 0)
    {F D : ℝ → ℝ} (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (D x / u) x) :
    (∫ x in Ioc (0:ℝ) 1, D x) = u * (F 1 - F 0) := by
  have hc : Continuous (fun x => D x / u) := hD.div_const u
  have hftc : (∫ x in (0:ℝ)..1, D x / u) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      zero_le_one hF.continuousOn hd (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  rw [← hftc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm u, div_mul_cancel₀ _ hu]

theorem transport_increment {u m : ℝ} (hu : u ≠ 0) {f h : ℝ → ℝ}
    (hf : Continuous f) (hh : Continuous h)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (m*(h x-f x)/u) x) :
    m*(∫ x in Ioc (0:ℝ) 1, h x-f x) = u*(f 1-f 0) := by
  have hc : Continuous (fun x => m * (h x - f x)) :=
    continuous_const.mul (hh.sub hf)
  rw [← integral_const_mul]
  exact scaled_derivative_integral hu hf hc hd

theorem transport_product {u m n : ℝ} (hu : u ≠ 0) {f h g k : ℝ → ℝ}
    (hf : Continuous f) (hh : Continuous h) (hg : Continuous g) (hk : Continuous k)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (m*(h x-f x)/u) x)
    (he : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (n*(k x-g x)/u) x) :
    m*(∫ x in Ioc (0:ℝ) 1, (h x-f x)*g x) + n*(∫ x in Ioc (0:ℝ) 1, f x*(k x-g x)) =
      u*(f 1*g 1 - f 0*g 0) := by
  have hc₁ : Continuous (fun x => m * ((h x - f x) * g x)) :=
    continuous_const.mul ((hh.sub hf).mul hg)
  have hc₂ : Continuous (fun x => n * (f x * (k x - g x))) :=
    continuous_const.mul (hf.mul (hk.sub hg))
  have hi₁ : IntegrableOn (fun x => m * ((h x - f x) * g x)) (Ioc (0:ℝ) 1) :=
    (hc₁.intervalIntegrable 0 1).1
  have hi₂ : IntegrableOn (fun x => n * (f x * (k x - g x))) (Ioc (0:ℝ) 1) :=
    (hc₂.intervalIntegrable 0 1).1
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi₁ hi₂]
  refine scaled_derivative_integral hu (hf.mul hg) (hc₁.add hc₂) ?_
  intro x hx
  convert (hd x hx).mul (he x hx) using 1
  ring

end
end Column.Slab
