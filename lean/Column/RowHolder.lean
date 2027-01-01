-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RowOrder
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace Y]
  {μ : Measure Y} {p : X → Y → X} {k l j : X → Y → ℝ} {A B D : Action X}
  {a b : ℝ}

/-- The integral of a geometric interpolation is at most the
interpolation of the two integrals, including when either is zero. -/
theorem integral_interpolation {f g u : Y → ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (hf : Integrable f μ) (hg : Integrable g μ) (hu : Integrable u μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g) (hu₀ : 0 ≤ᵐ[μ] u)
    (hle : ∀ᵐ y ∂μ, u y ≤ (f y)^a * (g y)^b) :
    (∫ y, u y ∂μ) ≤ (∫ y, f y ∂μ)^a * (∫ y, g y ∂μ)^b := by
  have hpq : Real.HolderConjugate a⁻¹ b⁻¹ := by
    rw [Real.holderConjugate_iff,inv_inv,inv_inv]
    exact ⟨one_lt_inv₀ ha |>.mpr (by linarith),hab⟩
  let F := fun y => ENNReal.ofReal (f y)
  let G := fun y => ENNReal.ofReal (g y)
  have hF : AEMeasurable F μ := hf.aemeasurable.ennreal_ofReal
  have hG : AEMeasurable G μ := hg.aemeasurable.ennreal_ofReal
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hF.pow_const a) (hG.pow_const b)
  simp only [← ENNReal.rpow_mul,mul_inv_cancel₀ ha.ne',mul_inv_cancel₀ hb.ne',
    ENNReal.rpow_one,one_div,inv_inv,Pi.mul_apply] at h
  have h₁ := integral_nonneg_of_ae hf₀
  have h₂ := integral_nonneg_of_ae hg₀
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hu hu₀, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg h₁ ha.le,← ENNReal.ofReal_rpow_of_nonneg h₂ hb.le,
    ofReal_integral_eq_lintegral_ofReal hf hf₀,ofReal_integral_eq_lintegral_ofReal hg hg₀]
  apply le_trans _ h
  apply lintegral_mono_ae
  filter_upwards [hf₀,hg₀,hle] with y hy hy' hy''
  change 0 ≤ f y at hy
  change 0 ≤ g y at hy'
  dsimp only [F,G]
  rw [ENNReal.ofReal_rpow_of_nonneg hy ha.le,ENNReal.ofReal_rpow_of_nonneg hy' hb.le,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hy''

theorem Represents.row_interpolate (hA : Represents μ p k A)
    (hB : Represents μ p l B) (hD : Represents μ p j D)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (hk : ∀ x, ∀ᵐ y ∂μ, k x y ≤ (l x y)^a * (j x y)^b) (n : ℕ) (x : X) :
    row A n x ≤ (row B n x)^a * (row D n x)^b := by
  induction n generalizing x with
  | zero => simp only [row_zero,Real.one_rpow,one_mul,le_refl]
  | succ n ih =>
    rw [hA.row_next,hB.row_next,hD.row_next]
    have hn {K : X → Y → ℝ} {T : Action X} (h : Represents μ p K T) :
        ∀ᵐ y ∂μ, 0 ≤ K x y * row T n (p x y) :=
      (h.positive x).mono fun _ hy => mul_nonneg hy (h.row_nonneg _ _)
    apply integral_interpolation ha hb hab (hB.row_integrable n x) (hD.row_integrable n x)
      (hA.row_integrable n x) (hn hB) (hn hD) (hn hA)
    filter_upwards [hk x,hB.positive x,hD.positive x] with y hy hy₁ hy₂
    rw [Real.mul_rpow hy₁ (hB.row_nonneg _ _),Real.mul_rpow hy₂ (hD.row_nonneg _ _),
      mul_mul_mul_comm]
    exact mul_le_mul hy (ih _) (hA.row_nonneg _ _) (by positivity)

theorem Represents.rad_interpolate [Nonempty X] (hA : Represents μ p k A)
    (hB : Represents μ p l B) (hD : Represents μ p j D)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (hk : ∀ x, ∀ᵐ y ∂μ, k x y ≤ (l x y)^a * (j x y)^b) :
    rad A ≤ (rad B)^a * (rad D)^b := by
  apply rad_log_bound ha hb
  intro n
  apply hA.norm_le n (by positivity)
  intro x
  apply (hA.row_interpolate hB hD ha hb hab hk n x).trans
  exact mul_le_mul (Real.rpow_le_rpow (hB.row_nonneg _ _) (row_le _ _ _) ha.le)
    (Real.rpow_le_rpow (hD.row_nonneg _ _) (row_le _ _ _) hb.le)
    (Real.rpow_nonneg (hD.row_nonneg _ _) _) (by positivity)

end
end Column.Slab
