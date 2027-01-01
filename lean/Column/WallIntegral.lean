-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- A horizontal Gaussian factor at wall temperature θ. -/
def bell (θ u : ℝ) := exp (-(u^2)/(2*θ))

theorem bell_integral {θ : ℝ} (ht : 0 < θ) :
    (∫⁻ u : ℝ, ENNReal.ofReal (bell θ u)) = ENNReal.ofReal (√(2*π*θ)) := by
  have h : bell θ = fun u : ℝ => exp (-(1/(2*θ))*u^2) := by
    funext u
    unfold bell
    congr 1
    ring
  rw [h, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*θ)))
    (Eventually.of_forall fun _ => (exp_pos _).le), integral_gaussian,
    show π/(1/(2*θ)) = 2*π*θ by field_simp]

/-- The first moment in the incoming normal direction. -/
theorem incoming_integral {θ : ℝ} (ht : 0 < θ) :
    (∫⁻ u in Iio (0:ℝ), ENNReal.ofReal (|u| *bell θ u)) = ENNReal.ofReal θ := by
  let T (u : ℝ) := u^2/(2*θ)
  have hder : ∀ u ∈ Iio (0:ℝ), HasDerivWithinAt T (u/θ) (Iio 0) u := by
    intro u _
    have h := ((hasDerivAt_id' u).pow 2).div_const (2*θ)
    convert h.hasDerivWithinAt using 1
    norm_num
    ring
  have hi : InjOn T (Iio 0) := by
    intro u hu v hv h
    have he : u^2=v^2 := (div_left_inj₀ (show (2:ℝ)*θ ≠ 0 by positivity)).mp h
    nlinarith [show u < 0 from hu,show v < 0 from hv]
  have him : T '' Iio 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hu' : u < 0 := hu
      exact div_pos (sq_pos_of_ne_zero hu'.ne) (by positivity)
    · intro hx
      have hx' : 0 < x := hx
      refine ⟨-√(x*(2*θ)), show -√(x*(2*θ)) < 0 by exact neg_lt_zero.mpr (by positivity), ?_⟩
      unfold T
      rw [neg_sq, Real.sq_sqrt (by positivity)]
      field_simp
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Iio hder hi
    (fun x => ENNReal.ofReal (exp (-x)))
  rw [him, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (Eventually.of_forall fun _ => (exp_pos _).le),integral_exp_neg_Ioi_zero,ENNReal.ofReal_one] at he
  calc
    _ = ∫⁻ u in Iio (0:ℝ), ENNReal.ofReal θ *
        (ENNReal.ofReal |u/θ| *ENNReal.ofReal (exp (-T u))) := by
      apply lintegral_congr
      intro u
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul ht.le,abs_div,
        abs_of_pos ht, ← mul_assoc, mul_div_cancel₀ _ ht.ne']
      simp only [bell,T,neg_div]
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← he,mul_one]

theorem horizontal {θ : ℝ} (ht : 0 < θ) (A : ℝ) (hA : 0 ≤ A) :
    (∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (A * bell θ y * bell θ z)) =
      ENNReal.ofReal (A * (2*π*θ)) := by
  have hb (x : ℝ) : 0 ≤ bell θ x := (exp_pos _).le
  have h : ∀ y : ℝ, (∫⁻ z : ℝ, ENNReal.ofReal (A*bell θ y*bell θ z)) =
      ENNReal.ofReal (A*bell θ y)*ENNReal.ofReal (√(2*π*θ)) := by
    intro y
    simp_rw [ENNReal.ofReal_mul (mul_nonneg hA (hb y))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,bell_integral ht]
  simp_rw [h,ENNReal.ofReal_mul hA]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    bell_integral ht,mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← sq,Real.sq_sqrt (by positivity)]

theorem split_bell (θ b y z : ℝ) :
    exp (-‖(!₂[b,y,z] : V)‖^2/(2*θ)) = bell θ b * bell θ y * bell θ z := by
  have h : ‖(!₂[b,y,z] : V)‖^2 = b^2+y^2+z^2 := by
    simpa only [sub_zero,vel] using vel_sq b y z 0
  unfold bell
  rw [h,← exp_add,← exp_add]
  congr 1
  ring

theorem wall_integral {θ A : ℝ} (ht : 0 < θ) (hA : 0 < A) :
    (∫ w in {w : V | w 0 < 0}, |w 0| * (A * exp (-‖w‖^2/(2*θ)))) =
      A * (2*π*θ^2) := by
  let S := {w : V | w 0 < 0}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  let F (v : V) := ENNReal.ofReal (|v 0| *(A*exp (-‖v‖^2/(2*θ))))
  have hm : Measurable F := by unfold F; fun_prop
  have h : (∫⁻ w in S, F w) = ENNReal.ofReal (A*(2*π*θ^2)) := by
    rw [← lintegral_indicator hS, ← vel_integral (hm.indicator hS)]
    calc
      _ = ∫⁻ b in Iio (0:ℝ), ENNReal.ofReal (|b| *bell θ b) *
          ENNReal.ofReal (A*(2*π*θ)) := by
        rw [← lintegral_indicator measurableSet_Iio]
        apply lintegral_congr
        intro b
        by_cases hb : b < 0
        · rw [indicator_of_mem (show b ∈ Iio (0:ℝ) from hb),
            ← ENNReal.ofReal_mul (show 0 ≤ |b| *bell θ b by unfold bell; positivity),
            ← mul_assoc, ← horizontal ht _ (by unfold bell; positivity)]
          refine lintegral_congr fun y => lintegral_congr fun z => ?_
          rw [indicator_of_mem (show (!₂[b,y,z] : V) ∈ S from hb)]
          unfold F
          rw [split_bell]
          change ENNReal.ofReal (|b| *_) = _
          congr 1
          ring
        · rw [indicator_of_notMem (show b ∉ Iio (0:ℝ) from hb)]
          have hzero (y z : ℝ) : S.indicator F !₂[b,y,z] = 0 :=
            indicator_of_notMem (show (!₂[b,y,z] : V) ∉ S from hb) _
          simp [hzero]
      _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,incoming_integral ht,
          ← ENNReal.ofReal_mul ht.le]
        congr 1
        ring
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w =>
      mul_nonneg (abs_nonneg _) (mul_nonneg hA.le (exp_pos _).le)) (by fun_prop)]
  exact congrArg ENNReal.toReal h |>.trans (ENNReal.toReal_ofReal (by positivity))

end
end Column
