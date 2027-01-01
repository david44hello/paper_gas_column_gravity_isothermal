-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Physical

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p S m : ℝ}

/-- A Gaussian with any positive inverse temperature has a polynomial envelope. -/
theorem gaussian_weight {A β p : ℝ} (hA : 0 < A) (hb : 0 < β) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : ℝ, 0 ≤ E →
      A * exp (-β*E) ≤ C * (1+2*E)^(-p/2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p/2) (β/2)
      (by positivity)).eventually (gt_mem_nhds zero_lt_one))
  let B := A*exp (β/2)
  let K := max N 1
  have hK : 1 ≤ K := le_max_right _ _
  have hB : 0 < B := by unfold B; positivity
  have hK' : 0 < K := by linarith
  refine ⟨B*K^(p/2), by positivity, ?_⟩
  intro E hE
  let x := 1+2*E
  have hx : 0 < x := by unfold x; positivity
  have haux : x^(p/2) * exp (-(β/2)*x) ≤ K^(p/2) := by
    by_cases h : N ≤ x
    · exact (hN x h).le.trans (one_le_rpow hK (by positivity))
    · have hxK : x ≤ K := le_trans (le_of_not_ge h) (le_max_left _ _)
      exact (mul_le_of_le_one_right (by positivity : 0 ≤ x^(p/2))
        (exp_le_one_iff.mpr (by nlinarith : -(β/2)*x ≤ 0))).trans
        (rpow_le_rpow hx.le hxK (by positivity))
  have hEq : A*exp (-β*E) = B*exp (-(β/2)*x) := by
    unfold B x
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  rw [hEq, neg_div, Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left haux hB.le using 1
  unfold x
  ring

theorem gaussian_envelope (hg : 0 < g) (hθ : 0 < θ) (hm : 0 < m) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ∀ v : V,
      barometric m g θ (energy g x v) ≤ C*(1+2*g*x+‖v‖^2)^(-p/2) := by
  obtain ⟨C,hC,h⟩ := gaussian_weight
    (show 0 < m*g/θ*(2*π*θ)^(-(3:ℝ)/2) by positivity)
    (show 0 < 1/θ by positivity) hp
  refine ⟨C,hC,fun x hx v => ?_⟩
  have hE : 0 ≤ energy g x v := by unfold energy; positivity
  rw [barometric, show -energy g x v/θ = -(1/θ)*energy g x v by ring,
    show 1+2*g*x+‖v‖^2 = 1+2*energy g x v by unfold energy; ring]
  exact h _ hE

theorem weight_bound {p X : ℝ} (hp : 6 < p) (hx : 1 ≤ X) (w : V) :
    (X+‖w‖^2)^(-p/2) ≤ X^(-decay p)*kernel p w := by
  have h : 1 ≤ √(1+‖w‖^2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w‖])
  exact (split_power hp hx w).trans (mul_le_of_le_one_right
    (mul_nonneg (Real.rpow_nonneg (by linarith) _) (by unfold kernel; positivity))
      (inv_le_one_of_one_le₀ h))

theorem distance_finite (hf : BoundedSolution f g θ α p S)
    (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) : physicalDistance f g θ m t < ⊤ := by
  have hg := hf.gravity
  have hθ := hf.temp
  have hp := hf.power
  have hs := hf.size
  obtain ⟨C,hC,hM⟩ := gaussian_envelope hg hθ hm (show 0 < p by linarith)
  let H (x : ℝ) := (S+C)*(1+2*g*x)^(-decay p)
  have hh : IntegrableOn H (Ioi 0) := by
    have h := integrableOn_add_rpow_Ioi_of_lt
      (show -decay p < -1 by unfold decay; linarith)
      (show -(1/(2*g)) < (0:ℝ) by exact neg_lt_zero.mpr (by positivity))
    apply (h.const_mul ((S+C)*(2*g)^(-decay p))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxp : 0 < x := hx
    dsimp only [H]
    rw [mul_assoc, ← mul_rpow (by positivity : 0 ≤ 2*g) (by positivity),
        show 2*g*(x+1/(2*g))=1+2*g*x by field_simp; ring]
  have hv := kernel_int hp
  have h₁ : (∫⁻ v : V, ENNReal.ofReal (kernel p v)) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hv.1
      (Eventually.of_forall fun _ => by unfold kernel; positivity)).mpr hv
  have h₂ : (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (H x)) ≠ ⊤ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hh.1 _).mpr hh
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxp : 0 < x := hx
    change 0 ≤ H x
    unfold H
    positivity
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top h₂.lt_top h₁.lt_top)
  unfold physicalDistance
  rw [← lintegral_mul_const' _ _ h₁]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (hf.bound t ht)]
    with x hx h
  have hxp : 0 < x := hx
  have hHx : 0 < H x := by unfold H; positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h hx] with v hv'
  rw [← ENNReal.ofReal_mul hHx.le]
  apply ENNReal.ofReal_le_ofReal
  have he : 0 ≤ barometric m g θ (energy g x v) := by unfold barometric; positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (hf.nonneg _ _ _), abs_of_nonneg he]
  refine (add_le_add hv' (hM x hx v)).trans ?_
  rw [← add_mul]
  unfold H
  rw [mul_assoc (S+C)]
  exact mul_le_mul_of_nonneg_left (weight_bound hp (by nlinarith [mul_pos hg hxp]) v)
    (by positivity)

end
end Column
