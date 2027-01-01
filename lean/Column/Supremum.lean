-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Integrable
public import Column.Peak

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p m t q : ℝ}

theorem sup_finite (hf : Solution f g θ α p) (hm : 0 < m)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hp : q ≤ p) : supError f g θ m t q < ⊤ := by
  obtain ⟨S,hS⟩ := hf.bounded
  obtain ⟨C,hC,h⟩ := perturbation_bound hS hm ht
  let K := max 1 (1/θ)
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 0 < K := by linarith
  have hg := hf.gravity
  have hθ := hf.temp
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := K^(q/2)*C))
  refine essSup_le_of_ae_le _ ?_
  refine (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × V =>
    ENNReal.ofReal (weightedError f g θ m t q z.1 z.2) ≤ ENNReal.ofReal (K^(q/2)*C)) ?_).mpr ?_
  · have hm' := slice_meas hS t
    apply measurableSet_le _ measurable_const
    unfold weightedError barometric energy
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae h] with x hx h'
  have hx' : 0 < x := hx
  filter_upwards [h' hx'] with v hv
  have he : 0 ≤ energy g x v := by unfold energy; positivity
  have hw : 1+2*energy g x v/θ ≤ K*(1+2*energy g x v) := by
    rw [div_eq_mul_one_div]
    nlinarith [mul_le_mul_of_nonneg_left (show 1/θ ≤ K from le_max_right _ _) he]
  apply ENNReal.ofReal_le_ofReal
  unfold weightedError
  have hw' := rpow_le_rpow (by positivity) hw (show 0 ≤ q/2 by positivity)
  rw [Real.mul_rpow hK'.le (by positivity)] at hw'
  have h₁ := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+2*energy g x v)
    (by linarith : q/2 ≤ p/2)
  apply le_trans (mul_le_mul (hw'.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    hv (abs_nonneg _) (by positivity))
  rw [neg_div, Real.rpow_neg (by positivity : 0 ≤ 1+2*energy g x v)]
  exact le_of_eq (by field_simp)

/-- Physical polynomial lower estimate on a horizontal cylinder as in Theorem 1.3. -/
theorem peak_physical (hf : Solution f g θ α p) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) (hq : 6 < q) (hqp : q < p)
    (hi : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1^2+v 2^2 ≤ θ →
      c*(1+‖v‖^2+x)^(-p/2) ≤ f 0 x v) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ in atTop,
      D*t^(-(p-q)) ≤ (supError f g θ m t q).toReal := by
  have hg := hf.gravity
  have hp := hf.power
  let K := max 1 (1/(2*g))
  have hK : 1 ≤ K := le_max_left _ _
  have hk' : 0 < K := by linarith
  have hk : 1 ≤ K*(2*g) := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have hb : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1^2+v 2^2 ≤ θ →
      c*K^(-p/2)*(1+2*energy g x v)^(-p/2) ≤ f 0 x v := by
    filter_upwards [hi] with x hx hxp
    filter_upwards [hx hxp] with v hv hvel
    have he : 0 ≤ energy g x v := by unfold energy; positivity
    have hcomp : 1+‖v‖^2+x ≤ K*(1+2*energy g x v) := by
      unfold energy
      nlinarith [mul_le_mul_of_nonneg_right hK (sq_nonneg ‖v‖),
        mul_le_mul_of_nonneg_right hk hxp.le]
    rw [mul_assoc, ← Real.mul_rpow hk'.le (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hcomp (by linarith : -p/2 ≤ 0)) hc.le)
      (hv hvel)
  obtain ⟨D,hD,h⟩ := (peak hf hm (by linarith : 0 ≤ q) (by positivity) hb).1
  refine ⟨D,hD,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with t he ht
  have ht' : 0 < t := by linarith
  have hx := ENNReal.toReal_mono (sup_finite hf hm ht'.le (by linarith : 0 ≤ q) hqp.le).ne he
  rwa [ENNReal.toReal_ofReal (by positivity)] at hx

end
end Column
