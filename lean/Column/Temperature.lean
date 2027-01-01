-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CellMass

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {κ m : ℝ} {M : Cell}

def massExponent (M : Cell) (κ t : ℝ) :=
  amplitude (shift M κ t) + κ*(t^2/2)

theorem scale_pos (hc : 0 < M.c) (hκ : κ < 0) : 0 < scale M κ :=
  mul_pos (normal_pos hc) (div_pos_of_neg_of_neg (by norm_num) hκ)

/-- Constancy of total mass fixes both the inverse temperature and the
linear coefficient in the normal velocity. -/
theorem fix_coefficients (hc : 0 < M.c) (hκ : κ < 0)
    (hm : ∀ᵐ t ∂clock, scale M κ * exp (massExponent M κ t) = m) :
    κ = -2*M.c ∧ M.b = 0 ∧ scale M κ * exp (amplitude M) = m := by
  have hcont : Continuous (massExponent M κ) := by
    unfold massExponent amplitude shift
    dsimp only
    fun_prop
  have he := Measure.eqOn_open_of_ae_eq (μ := volume)
    (f := fun t => scale M κ*exp (massExponent M κ t)) (g := fun _ => m)
    (U := Ioo (0:ℝ) 1) hm isOpen_Ioo (by fun_prop) continuousOn_const
  have hcst (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
      (M.b-κ*u)^2 + 2*M.c*κ*u^2 = (M.b-κ*v)^2+2*M.c*κ*v^2 := by
    have hx : massExponent M κ u = massExponent M κ v :=
      Real.exp_eq_exp.mp (mul_left_cancel₀ (scale_pos hc hκ).ne'
        ((he hu).trans (he hv).symm))
    unfold massExponent amplitude shift at hx
    dsimp only at hx
    field_simp at hx
    linarith
  have h₁ := hcst (1/4) (1/2) (by norm_num) (by norm_num)
  have h₂ := hcst (1/2) (3/4) (by norm_num) (by norm_num)
  have ha : κ = -2*M.c := by
    apply mul_left_cancel₀ hκ.ne
    linarith only [h₁,h₂]
  have hb : M.b = 0 := by
    apply mul_left_cancel₀ hκ.ne
    linarith only [h₁,h₂]
  have heq (u : ℝ) : massExponent M κ u = amplitude M := by
    unfold massExponent amplitude shift
    dsimp only
    rw [ha,hb]
    field_simp
    ring
  have h := he (show (1:ℝ)/2 ∈ Ioo 0 1 by norm_num)
  dsimp only at h
  rw [heq] at h
  exact ⟨ha,hb,h⟩

theorem mass_rigidity {F : ℝ → ℝ → Cell}
    (hc : 0 < M.c) (h : ∀ᵐ t ∂clock, baseForm t (F t) κ (shift M κ t))
    (hM : ∀ᵐ t ∂clock, frameMass t (F t) = ENNReal.ofReal m) (hm : 0 < m) :
    κ = -2*M.c ∧ M.b = 0 ∧ scale M κ * exp (amplitude M) = m := by
  obtain ⟨t,ht,ht'⟩ := (h.and hM).exists
  have hκ := negative_slope (M := shift M κ t) hc ht ht'
  apply fix_coefficients hc hκ
  filter_upwards [h,hM] with s hs hs'
  have heq : ENNReal.ofReal (scale M κ * exp (massExponent M κ s)) = ENNReal.ofReal m :=
    (mass_real (M := shift M κ s) hc hs hκ).symm.trans hs'
  exact (ENNReal.ofReal_eq_ofReal_iff
    (mul_pos (scale_pos hc hκ) (exp_pos _)).le hm.le).mp heq

theorem normalize (hc : 0 < M.c) (ha : κ = -2*M.c) (hb : M.b = 0)
    (hconst : scale M κ * exp (amplitude M) = m) (t x : ℝ) (v : V) :
    value ⟨M.a+κ*(x+t^2/2),(shift M κ t).b,M.c,M.d,M.e⟩ (fallingVelocity t v) =
      barometric m 1 (temperature M) (energy 1 x (v-center M)) := by
  have h₁ : value ⟨M.a+κ*(x+t^2/2),(shift M κ t).b,M.c,M.d,M.e⟩ (fallingVelocity t v) =
      exp (κ*x)*value M v := by
    rw [value,ite_eq_left (show 0<M.c from hc),value,ite_eq_left hc,← exp_add,exp_eq_exp]
    simp only [polynomial,realV_sq,shift,ha,hb,
      show fallingVelocity t v 0 = v 0+t from rfl,
      show fallingVelocity t v 1 = v 1 from rfl,
      show fallingVelocity t v 2 = v 2 from rfl]
    ring
  have ht := temperature_pos hc
  have hn := normal_pos hc
  have h₂ : scale M κ = normal M * temperature M := by
    rw [scale,ha,temperature]
    ring
  have h₃ : barometric m 1 (temperature M) (energy 1 x (v-center M)) =
      exp (amplitude M)*exp (κ*x + -‖v-center M‖^2/(2*temperature M)) := by
    rw [barometric, mul_one, show -(3:ℝ)/2 = -(3/2:ℝ) by norm_num,
      rpow_neg (by positivity : 0 ≤ 2*π*temperature M)]
    change m / temperature M * (normal M)⁻¹ * _ = _
    rw [← hconst,h₂]
    have ht' : -(energy 1 x (v-center M))/temperature M =
        κ*x + -‖v-center M‖^2/(2*temperature M) := by
      unfold energy temperature
      rw [ha]
      field_simp
      ring
    rw [ht']
    field_simp
  rw [h₁,bell_form hc,h₃,exp_add]
  ring

end
end Column.Falling
