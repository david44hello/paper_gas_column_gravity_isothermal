-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ConeSlice

@[expose] public section
namespace Column.ConeRate
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Rates
variable {f : Gas} {g θ m p Q k c t A ε σ L U B : ℝ}

theorem log_area (hL : 0 < L) (hU : L ≤ U) (hB : 0 ≤ B) :
    (∫⁻ x in Ioc L U, ENNReal.ofReal (B*x⁻¹)) =
      ENNReal.ofReal (B*(log U-log L)) := by
  have hU' := hL.trans_le hU
  have h : ContinuousOn (fun x : ℝ => B*x⁻¹) (Icc L U) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => (hL.trans_le hx.1).ne'))
  have hi : IntegrableOn (fun x : ℝ => B*x⁻¹) (Ioc L U) :=
    h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc L U)] (fun x : ℝ => B*x⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg hB (inv_nonneg.mpr (hL.trans hx.1).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,← intervalIntegral.integral_of_le hU,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hL hU', Real.log_div hU'.ne' hL.ne']

theorem constant_pos (hg : 0 < g) (hθ : 0 < θ) (hc : 0 < c) (Q k : ℝ) :
    0 < constant g θ Q k c := by
  unfold constant outerScale
  positivity

/-- The integration variable is height. At the critical exponent the
velocity integral contributes a constant times the reciprocal height. -/
theorem across (hg : 0 < g) (hθ : 0 < θ) (ht : 0 < t)
    (hQ : 0 < Q) (hk : 0 ≤ k) (hc : 0 < c) (hB : 0 < B)
    (hL : 0 < L) (hU : L ≤ U) (h1 : θ ≤ g*L)
    (h2 : A*(correction Q t)^σ ≤ innerScale g θ*sqrt L)
    (h3 : outerScale g θ*sqrt U ≤ ε*t)
    (h4 : ∀ x ∈ Ioc L U, B ≤ x^((5+k-Q)/2))
    (h : ∀ᵐ x : ℝ, 0 < x → lowerAt f g θ m p Q c A ε σ t x) :
    ENNReal.ofReal (constant g θ Q k c * t^(-(p-Q)) * B * (log U-log L)) ≤
      moment f g θ m t (momentWeight k) := by
  have hd := constant_pos hg hθ hc Q k
  rw [← log_area hL hU (by positivity)]
  refine le_trans ?_ (lintegral_mono_set (show Ioc L U ⊆ Ioi (0:ℝ) from
    fun x hx => hL.trans hx.1))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae h] with x hx hh
  have hx0 := hL.trans hx.1
  have hl := h1.trans (mul_le_mul_of_nonneg_left hx.1.le hg.le)
  have hmin := h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.1.le)
    (show 0 ≤ innerScale g θ by unfold innerScale; positivity))
  have hmax := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2)
    (show 0 ≤ outerScale g θ by unfold outerScale; positivity)).trans h3
  refine le_trans ?_ (slice_lower hg hθ hx0 ht hQ hk hc hl hmin hmax (hh hx0))
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h4 x hx) (by positivity)) (by positivity))

end
end Column.ConeRate
