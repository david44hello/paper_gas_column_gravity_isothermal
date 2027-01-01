-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Finite

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- The space has effective dimension five for the energy weight. -/
theorem split_five {r X : ℝ} (hr : 5 < r) (hx : 1 ≤ X) (w : V) :
    (X+‖w‖^2)^(-r/2) ≤
      X^(-((r-1)/4)) * (1+‖w‖^2)^(-((r+1)/2)/2) := by
  have hx' : 0 < X := by linarith
  have h₁ : 0 < 1+‖w‖^2 := by positivity
  have h₂ : 0 < X+‖w‖^2 := by positivity
  calc
    _ = (X+‖w‖^2)^(-((r-1)/4)) * (X+‖w‖^2)^(-((r+1)/2)/2) := by
      rw [← Real.rpow_add h₂]
      congr 1
      ring
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hx' (by nlinarith [sq_nonneg ‖w‖]) (by linarith))
      (Real.rpow_le_rpow_of_nonpos h₁ (by linarith) (by linarith))
      (by positivity) (by positivity)

theorem integral_finite_of_decay {g r C : ℝ} (hg : 0 < g) (hr : 5 < r) (hC : 0 ≤ C)
    {F : ℝ → V → ℝ}
    (hb : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, F x v ≤ C*(1+2*energy g x v)^(-r/2)) :
    (∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, ENNReal.ofReal (F x v)) < ⊤ := by
  let H (x : ℝ) := C*(1+2*g*x)^(-((r-1)/4))
  let J (v : V) := (1+‖v‖^2)^(-((r+1)/2)/2)
  have hh : IntegrableOn H (Ioi 0) := by
    have h := integrableOn_add_rpow_Ioi_of_lt
      (show -((r-1)/4) < -1 by linarith)
      (show -(1/(2*g)) < (0:ℝ) by exact neg_lt_zero.mpr (by positivity))
    apply (h.const_mul (C*(2*g)^(-((r-1)/4)))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxp : 0 < x := hx
    dsimp only [H]
    rw [mul_assoc, ← mul_rpow (by positivity : 0 ≤ 2*g) (by positivity),
        show 2*g*(x+1/(2*g))=1+2*g*x by field_simp; ring]
  have hv : Integrable J := by
    apply integrable_rpow_neg_one_add_norm_sq
    simp only [V,finrank_euclideanSpace,Fintype.card_fin]
    norm_num
    linarith
  have h₁ : (∫⁻ v : V, ENNReal.ofReal (J v)) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hv.1
      (Eventually.of_forall fun _ => by unfold J; positivity)).mpr hv
  have h₂ : (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (H x)) ≠ ⊤ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hh.1 _).mpr hh
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxp : 0 < x := hx
    change 0 ≤ H x
    unfold H
    positivity
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top h₂.lt_top h₁.lt_top)
  rw [← lintegral_mul_const' _ _ h₁]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hb] with x hx h
  have hxp : 0 < x := hx
  have hHx : 0 ≤ H x := by unfold H; positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h hx] with v hv'
  rw [← ENNReal.ofReal_mul hHx]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans hv'
  unfold H
  rw [mul_assoc, show 1+2*energy g x v = 1+2*g*x+‖v‖^2 by unfold energy; ring]
  exact mul_le_mul_of_nonneg_left
    (split_five hr (by nlinarith [mul_pos hg hxp]) v) hC

variable {f : Gas} {g θ α p S m t k : ℝ}

theorem perturbation_bound (hf : BoundedSolution f g θ α p S)
    (hm : 0 < m) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      |f t x v - barometric m g θ (energy g x v)| ≤ C*(1+2*energy g x v)^(-p/2) := by
  have hg := hf.gravity
  have hθ := hf.temp
  have hs := hf.size
  obtain ⟨C,hC,hM⟩ := gaussian_envelope hg hθ hm (show 0 < p by linarith [hf.power])
  refine ⟨S+C,by positivity,?_⟩
  filter_upwards [hf.bound t ht] with x hx hxp
  filter_upwards [hx hxp] with v hv
  have he : 0 ≤ barometric m g θ (energy g x v) := by unfold barometric; positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (hf.nonneg _ _ _),abs_of_nonneg he,add_mul,
    show 1+2*energy g x v = 1+2*g*x+‖v‖^2 by unfold energy; ring]
  exact add_le_add hv (hM x hxp v)



theorem moment_finite (hf : BoundedSolution f g θ α p S)
    (hm : 0 < m) (ht : 0 ≤ t) (hk : k < p-5) {W : ℝ → ℝ}
    (hw : ∀ E : ℝ, 0 ≤ E → W E ≤ momentWeight k E) :
    moment f g θ m t W < ⊤ := by
  have hg := hf.gravity
  obtain ⟨C,hC,hb⟩ := perturbation_bound hf hm ht
  apply integral_finite_of_decay hg (show 5 < p-k by linarith) hC.le
  filter_upwards [hb] with x hx hx'
  filter_upwards [hx hx'] with v hv
  have he : 0 ≤ energy g x v := by unfold energy; positivity
  refine le_trans (mul_le_mul (hw _ he) hv (abs_nonneg _) (by unfold momentWeight; positivity)) ?_
  unfold momentWeight
  rw [← mul_assoc,mul_comm _ C,mul_assoc,← Real.rpow_add (by positivity)]
  exact le_of_eq (by rw [show k/2 + -p/2 = -(p-k)/2 by ring])

end
end Column
