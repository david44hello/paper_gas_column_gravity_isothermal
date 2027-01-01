-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RateKernel

@[expose] public section
namespace Column.Rates
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section

theorem height_change {g : ℝ} (hg : 0 < g) (H : ℝ → ℝ≥0∞) (v : V) :
    (∫⁻ x in Ioi (0:ℝ), H (1+2*energy g x v)) =
      ENNReal.ofReal (1/(2*g)) * ∫⁻ s in Ioi (1+‖v‖^2), H s := by
  let F : ℝ → ℝ := fun x => 1 + ‖v‖^2 + 2*g*x
  have hpos : 0 < 2*g := by positivity
  have hF (x : ℝ) : 1 + 2*energy g x v = F x := by
    dsimp [F, energy]
    ring
  have hder : ∀ x ∈ Ioi (0:ℝ),
      HasDerivWithinAt F ((fun _ : ℝ => 2*g) x) (Ioi 0) x := by
    intro x _
    simpa only [F, mul_one] using
      (((hasDerivAt_id' x).const_mul (2*g)).const_add
        (1 + ‖v‖^2)).hasDerivWithinAt (s := Ioi (0:ℝ))
  have hinj : InjOn F (Ioi 0) := by
    intro x _ y _ hxy
    dsimp only [F] at hxy
    exact mul_left_cancel₀ hpos.ne' (add_left_cancel hxy)
  have himage : F '' Ioi (0:ℝ) = Ioi (1 + ‖v‖^2) := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact lt_add_of_pos_right _ (mul_pos hpos (mem_Ioi.mp hx))
    · intro hs
      refine ⟨(s - (1 + ‖v‖^2)) / (2*g), ?_, ?_⟩
      · exact div_pos (sub_pos.mpr (mem_Ioi.mp hs)) hpos
      · dsimp only [F]
        rw [mul_comm (2*g), div_mul_cancel₀ _ hpos.ne']
        ring
  have h := lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioi hder hinj H
  rw [himage] at h
  simp only [abs_of_pos hpos] at h
  simp only [hF]
  rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/(2*g)),
    div_mul_cancel₀ _ hpos.ne', ENNReal.ofReal_one, one_mul]

end
end Column.Rates
