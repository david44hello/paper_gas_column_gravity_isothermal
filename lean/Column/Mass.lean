-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Equilibrium

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section



theorem velocity_gaussian {θ A : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    (∫⁻ v : V, ENNReal.ofReal (A * exp (-‖v‖^2/(2*θ)))) =
      ENNReal.ofReal (A * (2*π*θ)^((3:ℝ)/2)) := by
  rw [← vel_integral (G := fun v : V => ENNReal.ofReal (A*exp (-‖v‖^2/(2*θ))))
    (by fun_prop)]
  calc
    _ = ∫⁻ b : ℝ, ENNReal.ofReal (bell θ b) * ENNReal.ofReal (A*(2*π*θ)) := by
      apply lintegral_congr
      intro b
      have hb : 0 ≤ bell θ b := (exp_pos _).le
      rw [← ENNReal.ofReal_mul hb,← mul_assoc,← horizontal hθ _ (mul_nonneg hb hA.le)]
      refine lintegral_congr fun y => lintegral_congr fun z => ?_
      rw [split_bell]
      congr 1
      ring
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,bell_integral hθ,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
        show (3:ℝ)/2 = 1/2+1 by norm_num,Real.rpow_add_one (by positivity)]
      congr 1
      ring

variable {g θ m : ℝ}

/-- The equilibrium density is the barometric law at every height. -/
theorem equilibrium_density (hg : 0 < g) (hθ : 0 < θ) (hm : 0 < m) (t x : ℝ) :
    density (equilibrium m g θ) t x = ENNReal.ofReal (m*g/θ * exp (-(g/θ)*x)) := by
  let A := m*g/θ*(2*π*θ)^(-(3:ℝ)/2)*exp (-(g/θ)*x)
  have hA : 0 < A := by unfold A; positivity
  have heq (v : V) : equilibrium m g θ t x v = A*exp (-‖v‖^2/(2*θ)) := by
    unfold equilibrium barometric energy A
    rw [mul_assoc _ (exp _),← exp_add]
    congr 2
    ring
  unfold density
  simp_rw [heq]
  rw [velocity_gaussian hθ hA]
  unfold A
  congr 1
  rw [show -(3:ℝ)/2 = -(3/2:ℝ) by norm_num,Real.rpow_neg (by positivity : 0 ≤ 2*π*θ)]
  field_simp

theorem equilibrium_mass (hg : 0 < g) (hθ : 0 < θ) (hm : 0 < m) (t : ℝ) :
    totalMass (equilibrium m g θ) t = ENNReal.ofReal m := by
  have h : -(g/θ) < 0 := neg_lt_zero.mpr (by positivity)
  unfold totalMass
  simp_rw [equilibrium_density hg hθ hm,ENNReal.ofReal_mul (by positivity : 0 ≤ m*g/θ)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi h 0)
      (Eventually.of_forall fun _ => (exp_pos _).le), integral_exp_mul_Ioi h, mul_zero, exp_zero,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ m*g/θ)]
  congr 1
  field_simp

/-- A nonzero solution and its mass, for every permitted set of physical
parameters. This example has the wall temperature. -/
theorem equilibrium_example (hg : 0 < g) (hθ : 0 < θ) (hm : 0 < m)
    {α p : ℝ} (hα : α ∈ Ioc (0:ℝ) 1) (hp : 6 < p) :
    Solution (equilibrium m g θ) g θ α p ∧
    (∀ t, totalMass (equilibrium m g θ) t = ENNReal.ofReal m) ∧
    (∀ t, density (equilibrium m g θ) t = fun s =>
       ENNReal.ofReal (m*g/θ * exp (-(g/θ)*s))) := by
  exact ⟨equilibrium_solution hg hθ hm hα hp,equilibrium_mass hg hθ hm,
    fun t => funext (equilibrium_density hg hθ hm t)⟩

end
end Column
