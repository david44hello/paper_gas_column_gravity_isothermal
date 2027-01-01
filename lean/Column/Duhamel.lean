-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

theorem ac_exp {l r : ℝ} {F : ℝ → ℝ}
    (h : AbsolutelyContinuousOnInterval F l r) :
    AbsolutelyContinuousOnInterval (fun x => exp (F x)) l r := by
  obtain ⟨M,hM⟩ := h.exists_bound
  have hmap : MapsTo F (uIcc l r) (Icc (-M) M) := by
    intro x hx
    apply abs_le.mp
    simpa only [Real.norm_eq_abs] using hM x hx
  obtain ⟨K,hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_Icc (-M) M) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval hmap h

/-- Variation of constants for absolutely continuous data, with an
integrable collision frequency and an almost-everywhere differential law. -/
theorem duhamel {g l r : ℝ} {N Q F : ℝ → ℝ} (hg : 0 < g)
    (hN : IntervalIntegrable N volume l r)
    (hF : AbsolutelyContinuousOnInterval F l r)
    (hd : ∀ᵐ x : ℝ, x ∈ uIcc l r → HasDerivAt F ((Q x - N x * F x)/g) x) :
    F r = exp (-(∫ s in l..r, N s)/g)*F l +
      (∫ x in l..r, exp (-(∫ s in x..r, N s)/g)*Q x)/g := by
  let A (x : ℝ) := exp (g⁻¹ * ∫ s in r..x, N s)
  have hA : AbsolutelyContinuousOnInterval A l r :=
    ac_exp ((hN.absolutelyContinuousOnInterval_intervalIntegral (c := r)
      (by simp)).const_mul g⁻¹)
  have hEq (x : ℝ) : exp (-(∫ s in x..r, N s)/g) = A x := by
    unfold A
    rw [← intervalIntegral.integral_symm x r, div_eq_inv_mul]
  have hD : (∫ x in l..r, A x * Q x) / g = A r * F r - A l * F l := by
    rw [← hA.integral_deriv_mul_eq_sub hF, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd, hN.ae_hasDerivAt_integral] with x hx hI hx'
    have hx'' := uIoc_subset_uIcc hx'
    have hAx : HasDerivAt A (A x * (g⁻¹ * N x)) x :=
      ((hI hx'' r (by simp)).const_mul g⁻¹).exp
    rw [hAx.deriv, (hx hx'').deriv]
    field_simp
    ring
  have hr : A r = 1 := by simp [A]
  simp_rw [hEq]
  rw [hD,hr,one_mul]
  ring

end
end Column
