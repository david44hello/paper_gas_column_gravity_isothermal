-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Transport

@[expose] public section
namespace Column.Falling
open MeasureTheory Filter Set Real
open scoped ENNReal Topology ContDiff
noncomputable section

private def driftGas (m θ : ℝ) (w : V) : Gas :=
  fun t z v =>
    barometric m 1 θ (energy 1 (z - t^2/2) (v - fallingVelocity t w))

private theorem velocity_as_sum (t : ℝ) (v : V) :
    fallingVelocity t v = v + t • (!₂[1,0,0] : V) := by
  ext i
  fin_cases i
  · change v 0 + t = v 0 + t * 1
    rw [mul_one]
  · change v 1 = v 1 + t * 0
    rw [mul_zero, add_zero]
  · change v 2 = v 2 + t * 0
    rw [mul_zero, add_zero]

private theorem characteristic_energy (b t : ℝ) (v w : V) (hw : w 0 = 0) :
    energy 1 (b + t * v 0 - t^2/2) (v - fallingVelocity t w) =
      energy 1 b (v - w) := by
  simp only [energy, realV_sq, PiLp.sub_apply]
  change ((v 0 - (w 0 + t))^2 + (v 1 - w 1)^2 + (v 2 - w 2)^2) / 2 +
      1 * (b + t * v 0 - t^2/2) =
    ((v 0 - w 0)^2 + (v 1 - w 1)^2 + (v 2 - w 2)^2) / 2 + 1 * b
  rw [hw]
  ring

private theorem drift_characteristic (m θ : ℝ) (w : V) (hw : w 0 = 0)
    (q : Label) :
    ∃ C : ℝ, ∀ t : ℝ, active t q →
      sample (driftGas m θ w) (shear (t,q)) = C := by
  refine ⟨barometric m 1 θ (energy 1 q.1 (q.2 - w)), ?_⟩
  intro t ha
  unfold active at ha
  simp only [shear, sample, ite_eq_left ha, driftGas,
    characteristic_energy q.1 t q.2 w hw]

private theorem drift_local {m θ : ℝ} (hm : 0 < m) (ht : 0 < θ)
    (w : V) (t z : ℝ) :
    localLaw (driftGas m θ w t z) := by
  refine Or.inr ⟨barometric m 1 θ (z - t^2/2), θ, fallingVelocity t w,
    ?_, ht, Eventually.of_forall fun v => ?_⟩
  · unfold barometric
    positivity
  · have he :
        -(‖v - fallingVelocity t w‖^2 / 2 + 1 * (z - t^2/2)) / θ =
          -(z - t^2/2) / θ + -‖v - fallingVelocity t w‖^2 / (2 * θ) := by
      field_simp [ht.ne']
      ring
    simp only [driftGas, barometric, energy, he, Real.exp_add, mul_assoc]

private theorem translate_Ioi (a : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ z in Ioi a, F (z - a)) = ∫⁻ x in Ioi (0 : ℝ), F x := by
  calc
    _ = ∫⁻ z : ℝ, (Ioi (0 : ℝ)).indicator F (z - a) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [Set.indicator, sub_pos]
    _ = ∫⁻ x : ℝ, (Ioi (0 : ℝ)).indicator F x := by
      apply lintegral_sub_right_eq_self
    _ = ∫⁻ x in Ioi (0 : ℝ), F x :=
      lintegral_indicator measurableSet_Ioi F

private theorem drift_mass {m θ : ℝ} (hm : 0 < m) (ht : 0 < θ)
    (w : V) (t : ℝ) :
    massAt (driftGas m θ w) t = ENNReal.ofReal m := by
  calc
    massAt (driftGas m θ w) t =
        ∫⁻ z in Ioi (t^2/2), density (equilibrium m 1 θ) t (z - t^2/2) := by
      unfold massAt inAir domain
      refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
      let k : V → ℝ≥0∞ :=
        fun v => ENNReal.ofReal (equilibrium m 1 θ t (z - t^2/2) v)
      change (∫⁻ v : V, k (v - fallingVelocity t w)) = ∫⁻ v : V, k v
      apply lintegral_sub_right_eq_self
    _ = totalMass (equilibrium m 1 θ) t :=
      translate_Ioi (t^2/2) (density (equilibrium m 1 θ) t)
    _ = ENNReal.ofReal m := equilibrium_mass one_pos ht hm t

private theorem drift_sample_meas (m θ : ℝ) (w : V) :
    Measurable (sample (driftGas m θ w)) := by
  have hc : Continuous
      (fun p : Event => driftGas m θ w p.1 p.2.1 p.2.2) := by
    simp only [driftGas, barometric, energy, velocity_as_sum]
    fun_prop
  have h₁ : MeasurableSet {p : Event | p.1 ∈ Ioo (0 : ℝ) 1} :=
    measurable_fst measurableSet_Ioo
  have h₂ : MeasurableSet {p : Event | p.1^2/2 < p.2.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  unfold sample
  apply Measurable.ite
  · exact h₁.inter h₂
  · exact hc.measurable
  · exact measurable_const

private theorem sample_lintegral (f : Gas) (hf : Measurable (sample f)) :
    (∫⁻ p : Event, ENNReal.ofReal (sample f p)) =
      ∫⁻ t in Ioo (0 : ℝ) 1, massAt f t := by
  have hF : Measurable (fun p : Event => ENNReal.ofReal (sample f p)) :=
    hf.ennreal_ofReal
  change (∫⁻ p : Event, ENNReal.ofReal (sample f p)
    ∂((volume : Measure ℝ).prod (volume : Measure Label))) = _
  rw [lintegral_prod _ hF.aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr_ae (Eventually.of_forall fun t => ?_)
  have hsec : Measurable
      (fun q : Label => ENNReal.ofReal (sample f (t,q))) :=
    hF.comp (show Measurable (fun q : Label => (t,q)) by fun_prop)
  change (∫⁻ q : Label, ENNReal.ofReal (sample f (t,q))
    ∂((volume : Measure ℝ).prod (volume : Measure V))) = _
  rw [lintegral_prod _ hsec.aemeasurable]
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem ht]
    unfold massAt inAir domain
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : t^2/2 < z
    · rw [Set.indicator_of_mem (show z ∈ Ioi (t^2/2) from hz)]
      simp only [sample, ite_eq_left (And.intro ht hz)]
    · rw [Set.indicator_of_notMem (show z ∉ Ioi (t^2/2) from hz)]
      simp [sample, hz]
  · rw [Set.indicator_of_notMem ht]
    simp [sample, ht]

private theorem drift_integrable {m θ : ℝ} (hm : 0 < m) (ht : 0 < θ)
    (w : V) :
    Integrable (sample (driftGas m θ w)) := by
  have hs := drift_sample_meas m θ w
  have hn : ∀ᵐ p : Event, 0 ≤ sample (driftGas m θ w) p := by
    refine Eventually.of_forall fun p => ?_
    unfold sample
    split
    · simp only [driftGas, barometric]
      positivity
    · exact le_rfl
  have hfin :
      (∫⁻ p : Event, ENNReal.ofReal (sample (driftGas m θ w) p)) ≠ ⊤ := by
    rw [sample_lintegral _ hs]
    simp [drift_mass hm ht w, lintegral_const, Real.volume_Ioo]
  exact (lintegral_ofReal_ne_top_iff_integrable hs.aestronglyMeasurable hn).mp hfin

theorem example_frame {m θ : ℝ} (hm : 0 < m) (ht : 0 < θ) (w : V) (hw : w 0 = 0) :
    ∃ f : Gas, Integrable (sample f) ∧
      (∀ q : Label, ∃ C : ℝ, ∀ t : ℝ, active t q → sample f (shear (t,q)) = C) ∧
      (∀ t z : ℝ, localLaw (f t z)) ∧
      (∀ t : ℝ, massAt f t = ENNReal.ofReal m) ∧
      ∀ t x : ℝ, ∀ v : V, f t (x+t^2/2) (fallingVelocity t v) =
        barometric m 1 θ (energy 1 x (v-w)) := by
  refine ⟨driftGas m θ w, drift_integrable hm ht w,
    drift_characteristic m θ w hw, drift_local hm ht w,
    drift_mass hm ht w, ?_⟩
  intro t x v
  simp only [driftGas, velocity_as_sum, add_sub_cancel_right,
    add_sub_add_right_eq_sub]

end
end Column.Falling
