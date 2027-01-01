-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Loss
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def level (g b a : ℝ) : ℝ := (a^2-b^2)/(2*g)

/-- At fixed vertical velocity b, the variable a ranges over (|b|,∞).
The derivative of height with respect to a is a/g. -/
theorem height_integral {g : ℝ} (hg : 0 < g) (b : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ a in Ioi |b|, ENNReal.ofReal (a/g) * F (level g b a)) =
      ∫⁻ x in Ioi (0:ℝ), F x := by
  have hder : ∀ a ∈ Ioi |b|, HasDerivWithinAt (level g b) (a/g) (Ioi |b|) a := by
    intro a _
    have h := (((hasDerivAt_id' a).pow 2).sub_const (b^2)).div_const (2*g)
    convert h.hasDerivWithinAt using 1
    · rfl
    norm_num
    ring
  have hinj : InjOn (level g b) (Ioi |b|) := by
    intro a ha c hc e
    have e' := (div_left_inj₀ (show (2:ℝ)*g ≠ 0 by positivity)).mp e
    nlinarith [show 0 < a from lt_of_le_of_lt (abs_nonneg _) ha,
      show 0 < c from lt_of_le_of_lt (abs_nonneg _) hc]
  have heq : level g b '' Ioi |b| = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : |b| < a := ha
      exact div_pos (by nlinarith [sq_abs b, abs_nonneg b]) (by positivity)
    · intro hx
      have hxp : 0 < x := hx
      refine ⟨√(b^2+2*g*x), ?_, ?_⟩
      · exact (Real.lt_sqrt (abs_nonneg b)).mpr (by nlinarith [sq_abs b,mul_pos hg hxp])
      · rw [level, Real.sq_sqrt (by positivity)]
        field_simp
        ring
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj F
  rw [heq] at h
  rw [h]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only
  rw [abs_of_pos (div_pos (lt_of_le_of_lt (abs_nonneg _) ha) hg)]

theorem speed_integral (a : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo 0 (2*a), F u) =
      ∫⁻ b : ℝ, if |b| < a then F (a-b) else 0 := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_sub_left_eq_self _ a]
  apply lintegral_congr
  intro b
  have he : a-b ∈ Ioo 0 (2*a) ↔ |b| < a := by
    rw [abs_lt, mem_Ioo]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  simp only [Set.indicator, he]

theorem vertical_integral {g : ℝ} (hg : 0 < g) {F : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry F)) :
    (∫⁻ a in Ioi (0:ℝ), ∫⁻ u in Ioo 0 (2*a),
      ENNReal.ofReal (a/g) * F (height g a u) (a-u)) =
      ∫⁻ x in Ioi (0:ℝ), ∫⁻ b : ℝ, F x b := by
  let G (a b : ℝ) := if |b| < a then ENNReal.ofReal (a/g) * F (level g b a) b else 0
  have hG : Measurable (Function.uncurry G) := by
    unfold Function.uncurry G
    apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_fst)
    · exact (by fun_prop : Measurable (fun v : ℝ × ℝ => ENNReal.ofReal (v.1/g))).mul
        (hf.comp (show Measurable (fun v : ℝ × ℝ => (level g v.2 v.1,v.2))
          by unfold level; fun_prop))
    · exact measurable_const
  calc
    _ = ∫⁻ a : ℝ, ∫⁻ b : ℝ, G a b := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro a
      by_cases ha : 0 < a
      · rw [indicator_of_mem (show a ∈ Ioi (0:ℝ) from ha), speed_integral]
        apply lintegral_congr
        intro b
        rw [show height g a (a-b) = level g b a by unfold height level; ring,
          sub_sub_cancel]
      · rw [indicator_of_notMem (show a ∉ Ioi (0:ℝ) from ha)]
        symm
        exact lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun b =>
          ite_eq_right (not_lt.mpr (le_trans (le_of_not_gt ha) (abs_nonneg b))))
    _ = ∫⁻ b : ℝ, ∫⁻ a : ℝ, G a b := lintegral_lintegral_swap hG.aemeasurable
    _ = ∫⁻ b : ℝ, ∫⁻ x in Ioi (0:ℝ), F x b := by
      apply lintegral_congr
      intro b
      rw [← height_integral hg b, ← lintegral_indicator measurableSet_Ioi]
      rfl
    _ = _ := (lintegral_lintegral_swap hf.aemeasurable).symm

end
end Column
