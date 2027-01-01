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

open Column.Units Versions ReturnUnits

theorem scale_power_on {S : V → Prop} {g b q c : ℝ} {f : Gas} (hg : 0 < g) (hb : 0 < b)
    (hq : 0 < q) (hc : 0 < c)
    (h : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, S v → c * (1+‖v‖^2+x)^(-q/2) ≤ f 0 x v) :
    ∃ k : ℝ, 0 < k ∧ ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      S (b • v) → k * (1+2*energy 1 x v)^(-q/2) ≤ convertGas g b f 0 x v := by
  let B := max 1 (max (b^2) (b^2/g))
  have hB : 1 ≤ B := le_max_left _ _
  have hB' := zero_lt_one.trans_le hB
  have h₁ : b^2 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : b^2/g ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have ha : 0 < b^2/g := by positivity
  have hA : 0 < b^5/g := by positivity
  refine ⟨b^5/g*(c*B^(-q/2)),by positivity,?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne').ae h]
    with x hx hx'
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure V) hb.ne').ae
    (hx (mul_pos ha hx'))] with v hv' hv₀
  have hv := hv' hv₀
  change c * (1+‖b • v‖^2+b^2/g*x)^(-q/2) ≤ f 0 _ _ at hv
  rw [convertGas,velocity,mul_zero,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  refine le_trans ?_ hv
  rw [mul_assoc,← Real.mul_rpow hB'.le (by unfold energy; positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by positivity) ?_ (by linarith : -q/2 ≤ 0)) hc.le
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_pow]
  unfold energy
  linarith only [hB,mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right h₂ hx'.le,mul_nonneg hB'.le hx'.le]

theorem scale_power_initial {g b q c : ℝ} {f : Gas} (hg : 0 < g) (hb : 0 < b)
    (hq : 7 < q) (hc : 0 < c)
    (h : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, c * (1+‖v‖^2+x)^(-q/2) ≤ f 0 x v) :
    ∃ k : ℝ, 0 < k ∧ ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      k * (1+2*energy 1 x v)^(-q/2) ≤ convertGas g b f 0 x v := by
  simpa using scale_power_on (f := f) (S := fun _ => True) hg hb
    (by linarith : 0 < q) hc (by simpa using h)

theorem scale_cylinder {g b p c : ℝ} {f : Gas} (hg : 0 < g) (hb : 0 < b)
    (hp : 6 < p) (hc : 0 < c)
    (h : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1^2+v 2^2 ≤ b^2 →
      c * (1+‖v‖^2+x)^(-p/2) ≤ f 0 x v) :
    ∃ k : ℝ, 0 < k ∧ ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1^2+v 2^2 ≤ 1 →
      k * (1+2*energy 1 x v)^(-p/2) ≤ convertGas g b f 0 x v := by
  obtain ⟨k,hk,h₀⟩ := scale_power_on (f := f) (S := fun v => v 1^2+v 2^2 ≤ b^2)
    hg hb (by linarith : 0 < p) hc h
  refine ⟨k,hk,?_⟩
  filter_upwards [h₀] with x hx hx'
  filter_upwards [hx hx'] with v hv hv'
  apply hv
  change (b*v 1)^2+(b*v 2)^2 ≤ b^2
  rw [mul_pow,mul_pow,← mul_add]
  exact mul_le_of_le_one_right (sq_nonneg _) hv'

theorem scale_exp_initial {g b k c d : ℝ} {f : Gas} (hg : 0 < g) (hb : 0 < b)
    (hc : 0 < c)
    (h : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, c * exp (-d*(energy g x v)^(k/2)) ≤ f 0 x v) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      a * exp (-(d*(b^2)^(k/2))*(energy 1 x v)^(k/2)) ≤ convertGas g b f 0 x v := by
  have ha : 0 < b^2/g := by positivity
  have hA : 0 < b^5/g := by positivity
  refine ⟨b^5/g*c,by positivity,?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne').ae h]
    with x hx hx'
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure V) hb.ne').ae
    (hx (mul_pos ha hx'))] with v hv
  change c * exp (-d*(energy g (b^2/g*x) (b • v))^(k/2)) ≤ f 0 _ _ at hv
  have he := (div_eq_iff (sq_pos_of_pos hb).ne').mp (energy_scale hg hb x v)
  have hn : 0 ≤ energy 1 x v := by unfold energy; positivity
  rw [he,Real.mul_rpow hn (sq_nonneg _)] at hv
  rw [convertGas,velocity,mul_zero,mul_assoc,show -(d*(b^2)^(k/2))*(energy 1 x v)^(k/2) =
    -d*((energy 1 x v)^(k/2)*(b^2)^(k/2)) by ring]
  exact mul_le_mul_of_nonneg_left hv hA.le

end
end Column.HTheorem
