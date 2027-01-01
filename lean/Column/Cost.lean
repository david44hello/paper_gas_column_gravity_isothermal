-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RateHeight
public import Column.RateBall
public import Column.RateFubini
public import Column.RadialRate

@[expose] public section
namespace Column.Rates
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Integrating in height first leaves a ball of accessible velocities.
Its volume grows like s^(3/2), independent of time and of the solution. -/
theorem project_energy {g : ℝ} (hg : 0 < g) :
    ∃ A : ℝ, 0 < A ∧ ∀ H : ℝ → ℝ≥0∞, Measurable H →
      (∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, H (1+2*energy g x v)) ≤
        ENNReal.ofReal A * ∫⁻ s in Ioi (1:ℝ), ENNReal.ofReal (s^((3:ℝ)/2)) * H s := by
  obtain ⟨C,hC,hvol⟩ := velocity_volume
  refine ⟨1/(2*g) * C,by positivity,fun H hm => ?_⟩
  have he : Measurable (fun p : ℝ × V => H (1+2*energy g p.1 p.2)) :=
    hm.comp (by unfold energy; fun_prop)
  rw [lintegral_lintegral_swap (f := fun x v => H (1+2*energy g x v))
    he.aemeasurable]
  simp_rw [height_change hg H]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,weighted_sections H hm,
    ENNReal.ofReal_mul (by positivity),mul_assoc]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simpa only [ENNReal.ofReal_mul hC.le,mul_assoc] using
    (mul_le_mul_left (hvol s hs) (H s))

theorem radial_identity {s t : ℝ} (hs : 1 < s) (k q r : ℝ) :
    ENNReal.ofReal (s^((3:ℝ)/2)) * ENNReal.ofReal (s^(k/2) * kernel q r s t) =
    ENNReal.ofReal (radial (5+k-q) r t s) := by
  have hs' : 0 < s := by linarith
  rw [← ENNReal.ofReal_mul (by positivity)]
  unfold kernel radial
  congr 1
  rw [← mul_assoc,← mul_assoc,← Real.rpow_add hs',← Real.rpow_add hs']
  congr 2
  ring

theorem cost_bound {g k q r : ℝ} (hg : 0 < g) (hr : 0 < r) (hj : 5+k-q < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      cost g k q r t ≤ ENNReal.ofReal (C * scale (5+k-q) r t) := by
  obtain ⟨A,hA,ha⟩ := project_energy hg
  obtain ⟨B,hB,hb⟩ := radial_rate hr hj
  refine ⟨A*B,by positivity,fun t ht => ?_⟩
  let H := fun s : ℝ => ENNReal.ofReal (s^(k/2) * kernel q r s t)
  refine (ha H (by unfold H kernel; fun_prop)).trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul hA.le]
  apply mul_le_mul_right
  refine le_trans ?_ (hb t ht)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (radial_identity hs k q r).le

end
end Column.Rates
