-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Boxes

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p S m : ℝ}

theorem equilibrium_small (hg : 0 < g) (hθ : 0 < θ) (hm : 0 < m)
    (q : ℝ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ R : ℝ in atTop, ∀ E : ℝ, 2*R^2 ≤ E →
      barometric m g θ E ≤ D * R^(-q) := by
  let A := m*g/θ*(2*π*θ)^(-(3:ℝ)/2)
  have hA : 0 < A := by unfold A; positivity
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q (1/θ) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ), hlim.eventually (gt_mem_nhds (div_pos hD hA))]
    with R hR hsmall
  intro E hE
  have hpos : 0 < R := by linarith
  have he : -E/θ ≤ -(1/θ)*R := by
    rw [neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (by nlinarith) hθ.le
  calc
    _ ≤ A * exp (-(1/θ)*R) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hA.le
    _ ≤ _ := by
      rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity : 0 < R^q)).mpr
      have hb := (lt_div_iff₀ hA).mp hsmall
      convert hb.le using 1
      ring

theorem power_on_band {q R E : ℝ} (hq : 0 < q) (hR : 1 ≤ R) (hl : 2*R^2 ≤ E)
    (hh : E ≤ 6*R^2) :
    (13:ℝ)^(-q/2) * R^(-q) ≤ (1+2*E)^(-q/2) := by
  have hR' : 0 < R := by linarith
  have hp : 0 < 1+2*E := by nlinarith
  have hw : 1+2*E ≤ 13*R^2 := by nlinarith
  have h := Real.rpow_le_rpow_of_nonpos hp hw (by linarith : -q/2 ≤ 0)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hR'.le,
    show (↑(2:ℕ) : ℝ)*(-q/2) = -q by push_cast; ring] at h
  exact h

/-- No wall was reached on this band, even when the wall is fully diffuse. -/
theorem power_scale (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    {c q : ℝ} (hc : 0 < c) (hq : 7 < q)
    (h₀ : InitialFloor f g (fun E => c * (1+2*E)^(-q/2))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, 0 ≤ t → g*t ≤ R →
      ENNReal.ofReal (D * R^(5-q)) ≤ distance f g θ m t := by
  have hg := hf.gravity
  have hs : 0 < survival g p S := exp_pos _
  let D := survival g p S * c * (13:ℝ)^(-q/2)/2
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D/g, div_pos hd hg, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), equilibrium_small hg hf.temp hm q hd]
    with R hR hM
  intro t ht htr
  have hR' : 0 < R := by linarith
  have hEq : D/g * R^(5-q) = D * R^(-q) * R^3 * R^2 / g := by
    rw [sub_eq_add_neg, Real.rpow_add hR', show R^(5:ℝ) = R^(5:ℕ) by norm_cast]
    ring
  rw [hEq]
  apply band_lower hf h₀.band (fun E hE => by positivity) ht hR hR' le_rfl
    (by positivity) 0 (by simp; linarith)
  intro E hE hE'
  rw [pow_zero, mul_one]
  apply le_sub_iff_add_le.mpr
  calc
    _ ≤ D*R^(-q)+D*R^(-q) := add_le_add le_rfl (hM E hE)
    _ = survival g p S * (c*((13:ℝ)^(-q/2)*R^(-q))) := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (power_on_band (by linarith) hR hE hE') hc.le) hs.le

/-- Theorem 4.1(ii) in arbitrary gravity and wall temperature. -/
theorem power_lower (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    {c q : ℝ} (hc : 0 < c) (hq : 7 < q)
    (h₀ : InitialFloor f g (fun E => c * (1 + 2 * E) ^ (-q/2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      ENNReal.ofReal (C * t ^ (5-q)) ≤ distance f g θ m t := by
  obtain ⟨D, hD, H⟩ := power_scale hf hm hc hq h₀
  have hg := hf.gravity
  have ht : Tendsto (fun t : ℝ => (g+1)*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity : 0 < g+1)
  refine ⟨D*(g+1)^(5-q), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ), ht.eventually H] with t ht' h
  rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ g + 1) ht']
  exact h t ht' (by nlinarith)

end
end Column
