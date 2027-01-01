-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightWeight

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private def axialQuarter : V ≃ₗᵢ[ℝ] V where
  toFun x := !₂[x 0, -x 2, x 1]
  invFun x := !₂[x 0, x 2, -x 1]
  left_inv x := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact neg_neg (x 2)
  right_inv x := by
    ext i
    fin_cases i
    · rfl
    · exact neg_neg (x 1)
    · rfl
  map_add' x y := by
    ext i
    fin_cases i
    · rfl
    · change -(x 2 + y 2) = -x 2 + -y 2
      ring
    · rfl
  map_smul' c x := by
    ext i
    fin_cases i
    · rfl
    · change -(c * x 2) = c * (-x 2)
      ring
    · rfl
  norm_map' x := by
    change ‖(!₂[x 0, -x 2, x 1] : V)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Falling.realV_sq, Falling.realV_sq]
    change (x 0)^2 + (-x 2)^2 + (x 1)^2 = _
    ring

private lemma axial_dot (x y : V) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  have h := norm_add_sq_real x y
  have hadd (i : Fin 3) : (x + y) i = x i + y i := rfl
  simp only [Falling.realV_sq, hadd] at h
  linear_combination (-1 / 2) * h

private lemma axial_unit (w : Direction) :
    (w.val 0)^2 + (w.val 1)^2 + (w.val 2)^2 = 1 := by
  rw [← Falling.realV_sq]
  simp

private lemma axial_algebra (a b c x y z t : ℝ)
    (hv : a^2 + b^2 + c^2 = 1) (hw : x^2 + y^2 + z^2 = 1) :
    (a*x + b*y + c*z)^2 * t +
      (a*x + b*(-z) + c*y)^2 * t +
      ((a*x + b*(-y) + c*(-z))^2 * t +
        (a*x + b*(-(-z)) + c*(-y))^2 * t) =
      4 * (a^2 * (x^2 * t) + (1-a^2)/2 * ((1-x^2) * t)) := by
  rw [show 1-a^2 = b^2+c^2 by linarith,
      show 1-x^2 = y^2+z^2 by linarith]
  ring

private lemma axial_four_point (v w : Direction) (f : ℝ → ℝ) :
    let R := spin axialQuarter
    let g := fun u : Direction => (inner ℝ v.val u.val)^2 * f (u.val 0)
    g w + g (R w) + (g (R (R w)) + g (R (R (R w)))) =
      4 * ((v.val 0)^2 * ((w.val 0)^2 * f (w.val 0)) +
        (1-(v.val 0)^2)/2 * ((1-(w.val 0)^2) * f (w.val 0))) := by
  dsimp only
  simp only [axial_dot]
  exact axial_algebra (v.val 0) (v.val 1) (v.val 2)
    (w.val 0) (w.val 1) (w.val 2) (f (w.val 0))
    (axial_unit v) (axial_unit w)

private lemma axial_bounded_integrable {g : Direction → ℝ}
    (hg : Measurable g) (hb : ∀ w, |g w| ≤ 1) :
    Integrable g angular := by
  let _ := Column.angular_prob
  refine (integrable_const (μ := angular) (1 : ℝ)).mono'
    hg.aestronglyMeasurable ?_
  filter_upwards with w
  simpa only [Real.norm_eq_abs] using hb w

private lemma axial_mul_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a*b| ≤ 1 := by
  rw [abs_mul]
  calc
    |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul _

private lemma axial_sq_bound {a : ℝ} (ha : |a| ≤ 1) :
    |a^2| ≤ 1 := by
  rw [sq]
  exact axial_mul_bound ha ha

private lemma axial_inner_bound (v w : Direction) :
    |inner ℝ v.val w.val| ≤ 1 := by
  simpa using abs_real_inner_le_norm v.val w.val

private lemma axial_four_integral (U : V ≃ₗᵢ[ℝ] V) {g : Direction → ℝ}
    (hg : Measurable g) (hb : ∀ w, |g w| ≤ 1) :
    (∫ w, g w + g (spin U w) +
      (g (spin U (spin U w)) + g (spin U (spin U (spin U w)))) ∂angular) =
      4 * (∫ w, g w ∂angular) := by
  have hR := (spin_preserving U).measurable
  have h₀ := axial_bounded_integrable hg hb
  have h₁ : Integrable (fun w => g (spin U w)) angular :=
    axial_bounded_integrable (hg.comp hR) (fun w => hb (spin U w))
  have h₂ : Integrable (fun w => g (spin U (spin U w))) angular :=
    axial_bounded_integrable ((hg.comp hR).comp hR)
      (fun w => hb (spin U (spin U w)))
  have h₃ : Integrable (fun w => g (spin U (spin U (spin U w)))) angular :=
    axial_bounded_integrable (((hg.comp hR).comp hR).comp hR)
      (fun w => hb (spin U (spin U (spin U w))))
  have h₀₁ : Integrable (fun w => g w + g (spin U w)) angular :=
    h₀.add h₁
  have h₂₃ : Integrable (fun w =>
      g (spin U (spin U w)) + g (spin U (spin U (spin U w)))) angular :=
    h₂.add h₃
  rw [integral_add h₀₁ h₂₃, integral_add h₀ h₁, integral_add h₂ h₃,
      spin_integral U h₂, spin_integral U h₁, spin_integral U h₀]
  ring

theorem axial_moment (v : Direction) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ 1) :
    (∫ w : Direction, (inner ℝ v.val w.val)^2 * f (w.val 0) ∂angular) =
      (v.val 0)^2 * (∫ w : Direction, (w.val 0)^2 * f (w.val 0) ∂angular) +
      (1-(v.val 0)^2)/2 * (∫ w : Direction, (1-(w.val 0)^2) * f (w.val 0) ∂angular) := by
  let g := fun w : Direction => (inner ℝ v.val w.val)^2 * f (w.val 0)
  let a := fun w : Direction => (w.val 0)^2 * f (w.val 0)
  let b := fun w : Direction => (1-(w.val 0)^2) * f (w.val 0)
  have hproj (u : V) : Continuous (fun w : Direction => inner ℝ u w.val) := by
    fun_prop
  have hz : Measurable (fun w : Direction => w.val 0) := by fun_prop
  have hfm : Measurable (fun w : Direction => f (w.val 0)) := hf.comp hz
  have hzm : Measurable (fun w : Direction => (w.val 0)^2) := by
    simp only [sq]
    exact hz.mul hz
  have hcm : Measurable (fun w : Direction => 1-(w.val 0)^2) :=
    measurable_const.sub hzm
  have hdm : Measurable (fun w : Direction => (inner ℝ v.val w.val)^2) := by
    simp only [sq]
    exact (hproj v.val).measurable.mul (hproj v.val).measurable
  have hg : Measurable g := hdm.mul hfm
  have hgb : ∀ w, |g w| ≤ 1 := by
    intro w
    exact axial_mul_bound (axial_sq_bound (axial_inner_bound v w)) (hb (w.val 0))
  have ha : Integrable a angular := by
    refine axial_bounded_integrable (hzm.mul hfm) ?_
    intro w
    exact axial_mul_bound (axial_sq_bound (vertical_le w)) (hb (w.val 0))
  have hbi : Integrable b angular := by
    refine axial_bounded_integrable (hcm.mul hfm) ?_
    intro w
    have hw : (w.val 0)^2 ≤ 1 :=
      (le_abs_self _).trans (axial_sq_bound (vertical_le w))
    have hc : |1-(w.val 0)^2| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hw)]
      exact sub_le_self _ (sq_nonneg _)
    exact axial_mul_bound hc (hb (w.val 0))
  have he :
      (∫ w, 4 * ((v.val 0)^2 * a w +
        (1-(v.val 0)^2)/2 * b w) ∂angular) =
        4 * (∫ w, g w ∂angular) := by
    refine Eq.trans ?_ (axial_four_integral axialQuarter hg hgb)
    apply integral_congr_ae
    filter_upwards with w
    exact (axial_four_point v w f).symm
  rw [integral_const_mul,
      integral_add (ha.const_mul ((v.val 0)^2))
        (hbi.const_mul ((1-(v.val 0)^2)/2)),
      integral_const_mul, integral_const_mul] at he
  exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) he.symm

end
end Column.Slab
