-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Propagation
public import Column.Mass

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def temperature (M : Cell) : ℝ := 1/(2*M.c)
def center (M : Cell) : V :=
  !₂[M.b/(2*M.c), M.d/(2*M.c), M.e/(2*M.c)]
def amplitude (M : Cell) : ℝ :=
  M.a + (M.b^2+M.d^2+M.e^2)/(4*M.c)
def normal (M : Cell) : ℝ := (2*π*temperature M)^((3:ℝ)/2)

variable {t s κ m : ℝ} {F : ℝ → Cell} {M : Cell}

theorem temperature_pos (hc : 0 < M.c) : 0 < temperature M := by unfold temperature; positivity
theorem normal_pos (hc : 0 < M.c) : 0 < normal M := by
  have := temperature_pos hc
  unfold normal
  positivity

theorem realV_sq (v : V) : ‖v‖^2 = v 0^2+v 1^2+v 2^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,sq_abs,add_assoc]

/-- Complete the square. The cell has physical temperature 1/(2c). -/
theorem bell_form (hc : 0 < M.c) (v : V) :
    value M v = exp (amplitude M)*exp (-‖v-center M‖^2/(2*temperature M)) := by
  rw [value,ite_eq_left hc,← Real.exp_add,Real.exp_eq_exp,
    polynomial,amplitude,temperature,realV_sq,realV_sq]
  simp only [PiLp.sub_apply,show center M 0=M.b/(2*M.c) from rfl,
    show center M 1=M.d/(2*M.c) from rfl, show center M 2=M.e/(2*M.c) from rfl]
  field_simp
  ring

theorem cell_mass (hc : 0 < M.c) :
    (∫⁻ v : V, ENNReal.ofReal (value M v)) =
      ENNReal.ofReal (exp (amplitude M) * normal M) := by
  simp_rw [bell_form hc]
  rw [lintegral_sub_right_eq_self (fun v : V =>
    ENNReal.ofReal (exp (amplitude M)*exp (-‖v‖^2/(2*temperature M)))) (center M)]
  exact velocity_gaussian (temperature_pos hc) (exp_pos _)

theorem mass_formula (hc : 0 < M.c) (h : baseForm t F κ M) :
    frameMass t F = ENNReal.ofReal (exp (amplitude M) * normal M) *
      ∫⁻ x in Ioi (t^2/2), ENNReal.ofReal (exp (κ*x)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  have hn := normal_pos hc
  have h₁ : 0 < (F x).c := by rw [hx]; exact hc
  rw [cell_mass h₁,← ENNReal.ofReal_mul (by positivity),
    show normal (F x) = normal M by rw [hx]; rfl,
    show amplitude (F x) = amplitude M + κ*x by rw [hx]; unfold amplitude; dsimp only; ring,
    exp_add]
  congr 1
  ring

theorem negative_slope (hc : 0 < M.c) (h : baseForm t F κ M)
    (hM : frameMass t F = ENNReal.ofReal m) : κ < 0 := by
  by_contra! hκ
  have hh : (∫⁻ x in Ioi (t^2/2), ENNReal.ofReal (exp (κ*x))) = ⊤ := by
    apply top_unique
    have htop : (∫⁻ _x in Ioi (t^2/2), (1:ℝ≥0∞)) = ⊤ := by simp
    rw [← htop]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxp := lt_of_le_of_lt (by positivity : 0 ≤ t^2/2) hx
    exact ENNReal.one_le_ofReal.mpr (one_le_exp_iff.mpr (mul_nonneg hκ hxp.le))
  have hpos : 0 < exp (amplitude M)*normal M := mul_pos (exp_pos _) (normal_pos hc)
  rw [mass_formula hc h,hh,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at hM
  exact ENNReal.ofReal_ne_top hM.symm

def scale (M : Cell) (κ : ℝ) := normal M * (-1/κ)

theorem mass_real (hc : 0 < M.c) (h : baseForm t F κ M) (hκ : κ < 0) :
    frameMass t F = ENNReal.ofReal
      (scale M κ * exp (amplitude M + κ*(t^2/2))) := by
  have hn := normal_pos hc
  rw [mass_formula hc h, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi hκ _) (Eventually.of_forall fun _ => (exp_pos _).le),
    integral_exp_mul_Ioi hκ, ← ENNReal.ofReal_mul (by positivity),exp_add]
  unfold scale
  exact congrArg ENNReal.ofReal (by ring)

end
end Column.Falling
