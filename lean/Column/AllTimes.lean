-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RateUpper

@[expose] public section
namespace Column.Rates
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

variable {f : Gas} {g θ m p q k t E : ℝ}

theorem bracket (hθ : 0 < θ) (he : 0 ≤ E) :
    1 ≤ sqrt (1+2*E/θ) :=
  (Real.sqrt_one.symm.le).trans (sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))

/-- Supremum bound in Theorems 1.3 and 6.1(i), from the pointwise bound. -/
theorem sup_upper (hg : 0 < g) (hθ : 0 < θ) (hp : q < p)
    (h : powerProfile f g θ m p q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      supError f g θ m t q ≤ ENNReal.ofReal (C * (1+t)^(-(p-q))) := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨C,hC,fun t ht => ?_⟩
  refine essSup_le_of_ae_le _ ?_
  have hx : ∀ᵐ z ∂space, 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hx,hf t ht] with z hz hv
  have he : 0 ≤ energy g z.1 z.2 := by unfold energy; positivity
  let s := 1+2*energy g z.1 z.2/θ
  have hs : 0 < s := by unfold s; positivity
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hs.le (q/2))).trans ?_
  change s^(q/2) * (C * (s^(-q/2) * (sqrt s+t)^(-(p-q)))) ≤ _
  rw [neg_div,Real.rpow_neg hs.le,mul_left_comm,mul_inv_cancel_left₀
    (Real.rpow_pos_of_pos hs _).ne']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add (bracket hθ he) le_rfl) (by linarith)) hC.le

theorem profile_shift (hθ : 0 < θ) (hp : q < p) (ht : 0 ≤ t) (he : 0 ≤ E) :
    profile θ q (p-q) t E ≤ (3:ℝ)^(p-q) * profile θ q (p-q) (2+t) E := by
  have hb := bracket hθ he
  have hst : 0 < sqrt (1+2*E/θ) + t := by linarith
  have hh := rescale_power (by norm_num : (0:ℝ) < 3)
    (show 0 < sqrt (1+2*E/θ) + (2+t) by linarith)
    (by linarith : sqrt (1+2*E/θ) + (2+t) ≤ 3*(sqrt (1+2*E/θ) + t)) hst
    (sub_nonneg.mpr hp.le)
  unfold profile kernel
  rw [mul_left_comm ((3:ℝ)^(p-q))]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem shift_bound (hθ : 0 < θ) (hg : 0 < g) (hp : q < p)
    (h : powerProfile f g θ m p q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      dominated f g θ m t (fun E => C * profile θ q (p-q) (2+t) E) := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨C * (3:ℝ)^(p-q), by positivity,fun t ht => ?_⟩
  have h₁ := Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ioi 0)) (ν := volume) (hf t ht)
  rw [ae_restrict_iff' measurableSet_Ioi] at h₁
  filter_upwards [h₁] with x hx hpos
  filter_upwards [hx hpos] with v hv
  have he : 0 ≤ energy g x v := by unfold energy; positivity
  rw [mul_assoc]
  exact hv.trans (mul_le_mul_of_nonneg_left (profile_shift hθ hp ht he) hC.le)

/-- Moment estimate in Theorem 6.1(i). For each k the pointwise estimate
is used at one exponent strictly between 6 and 5+k. -/
theorem all_moments (hg : 0 < g) (hθ : 0 < θ) (hk : 1 < k) (hk' : k < p-5)
    (hs : ∀ q : ℝ, 6 < q → q < p → powerProfile f g θ m p q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      moment f g θ m t (momentWeight k) ≤ ENNReal.ofReal (C * (1+t)^(-(p-5-k))) := by
  obtain ⟨q,hq,hq'⟩ := exists_between (show 6 < 5+k by linarith)
  have hqp : q < p := by linarith
  obtain ⟨A,hA,ha⟩ := shift_bound hθ hg hqp (hs q hq hqp)
  obtain ⟨B,hB,hb⟩ := profile_integral hg hθ (by linarith : 0 ≤ q)
    (sub_pos.mpr hqp) (by linarith : 5+k-q < p-q)
  refine ⟨A*B,by positivity,fun t ht => ?_⟩
  have hh := ((hb (2+t) (by linarith)).mul hA.le).bound_enn hg (ha t ht)
  rw [scale,ite_eq_left (by linarith : 0 < 5+k-q),show 5+k-q-(p-q) = -(p-5-k) by ring,
    ← mul_assoc] at hh
  exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (by positivity)))

theorem energy_upper (hg : 0 < g) (hθ : 0 < θ) (hp : 7 < p)
    (hs : ∀ q : ℝ, 6 < q → q < p → powerProfile f g θ m p q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      moment f g θ m t id ≤ ENNReal.ofReal (C * t^(-(p-7))) := by
  obtain ⟨C,hC,h⟩ := all_moments hg hθ (by norm_num : (1:ℝ) < 2) (by linarith) hs
  refine ⟨C,hC,fun t ht => ?_⟩
  have ht' : 0 < t := by linarith
  have hh := h t ht'.le
  rw [show p-5-2=p-7 by ring] at hh
  refine le_trans ?_ (hh.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht'
      (le_add_of_nonneg_left zero_le_one) (by linarith)) hC.le)))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  apply lintegral_mono
  intro v
  have he : 0 ≤ energy g x v := by unfold energy; positivity
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  norm_num [momentWeight]
  linarith

end
end Column.Rates
