-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Cancellation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- After scaling the height by r the weight becomes independent of r. -/
def residual (p r : ℝ) := ∫ u in Ioi (0:ℝ), exp (-u) * tail p (r*u)

theorem tail_range (p : ℝ) (hp : 6 < p) {x : ℝ} (hx : 0 ≤ x) :
    tail p x ∈ Icc (0:ℝ) 1 := by
  unfold tail
  exact ⟨by positivity, rpow_le_one_of_one_le_of_nonpos (by linarith)
    (neg_nonpos.mpr (remainder_pos hp).le)⟩

theorem residual_tends {p : ℝ} (hp : 6 < p) :
    Tendsto (residual p) atTop (𝓝 0) := by
  have hint := integrableOn_exp_neg_Ioi 0
  have h : Tendsto (residual p) atTop
      (𝓝 (∫ _u : ℝ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun r u : ℝ => exp (-u)*tail p (r*u)) (fun u => exp (-u)) ?_ ?_ hint ?_
    · exact Eventually.of_forall fun r => by unfold tail; fun_prop
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hh := tail_range p hp (mul_nonneg hr (le_of_lt hu))
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hh.1)]
      exact mul_le_of_le_one_right (exp_pos _).le hh.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0 < u := hu
      have hg : Tendsto (fun r : ℝ => 1+2*(r*u)) atTop atTop :=
        tendsto_atTop_mono (f := fun r : ℝ => 2*(r*u)) (fun _ => le_add_of_nonneg_left zero_le_one)
          ((tendsto_id.atTop_mul_const hu').const_mul_atTop (by norm_num))
      have hh := (tendsto_rpow_neg_atTop (remainder_pos hp)).comp hg
      simpa only [Function.comp_def,mul_zero,tail] using hh.const_mul (exp (-u))
  simpa using h

theorem residual_change {r : ℝ} (hr : 1 ≤ r) (p : ℝ) :
    (∫ x in Ioi (0:ℝ), exp (-(1/r)*x)*tail p x) = r*residual p r := by
  have h : 0 < r := by linarith
  have hd : ∀ u ∈ Ioi (0:ℝ), HasDerivWithinAt (fun u => r*u) r (Ioi 0) u := by
    intro u _
    simpa using ((hasDerivAt_id' u).const_mul r).hasDerivWithinAt (s := Ioi 0)
  have hi : InjOn (fun u : ℝ => r*u) (Ioi 0) :=
    fun _ _ _ _ he => mul_left_cancel₀ h.ne' he
  have he : (fun u => r*u) '' Ioi (0:ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact mul_pos h hu
    · intro hx
      exact ⟨x/r,div_pos hx h,mul_div_cancel₀ _ h.ne'⟩
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi
    (fun x => exp (-(1/r)*x)*tail p x)
  rw [he] at heq
  rw [heq, residual,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [abs_of_pos h,smul_eq_mul,show -(1/r)*(r*u) = -u by field_simp]

theorem res_int {r p : ℝ} (hp : 6 < p) (hr : 1 ≤ r) :
    IntegrableOn (fun x => exp (-(1/r)*x)*tail p x) (Ioi 0) := by
  have hr' : 0 < r := by linarith
  have hi := integrableOn_exp_mul_Ioi (show -(1/r) < 0 from neg_lt_zero.mpr (by positivity)) 0
  refine hi.mono' (by unfold tail; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h := tail_range p hp (le_of_lt hx)
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le h.1)]
  exact mul_le_of_le_one_right (exp_pos _).le h.2

end
end Column.Stability
