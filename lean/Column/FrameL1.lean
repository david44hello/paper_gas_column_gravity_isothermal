-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Weak

@[expose] public section
namespace Column.Falling
open MeasureTheory Filter Set Real
open scoped ENNReal Topology ContDiff
noncomputable section

private theorem ray_measurable {F : ℝ → ℝ → Cell} (hm : frameMeas F) :
    Measurable (raysValue F) := by
  have h₀ : Continuous (fun v : V => v 0) := by fun_prop
  have hx : Continuous (fun z : ℝ × Label => z.2.1 + z.1 * z.2.2 0) :=
    continuous_snd.fst.add (continuous_fst.mul (h₀.comp continuous_snd.snd))
  have ht : Continuous (fun z : ℝ × Label => z.1^2/2) := by fun_prop
  have hs : MeasurableSet {z : ℝ × Label |
      z.1 ∈ Ioo (0:ℝ) 1 ∧ z.1^2/2 < z.2.1 + z.1 * z.2.2 0} :=
    (measurable_fst measurableSet_Ioo).inter
      (measurableSet_lt ht.measurable hx.measurable)
  have hp : Measurable (fun z : ℝ × Label =>
      (z.1, z.2.1 + z.1 * z.2.2 0, z.2.2)) :=
    measurable_fst.prodMk (hx.measurable.prodMk measurable_snd.snd)
  unfold frameMeas at hm
  unfold raysValue
  exact Measurable.ite hs (hm.comp hp) measurable_const

private theorem ray_nonneg (F : ℝ → ℝ → Cell) (z : ℝ × Label) :
    0 ≤ raysValue F z := by
  unfold raysValue
  split
  · unfold value
    split
    · exact (exp_pos _).le
    · exact le_rfl
  · exact le_rfl

private theorem ray_slice_mass {F : ℝ → ℝ → Cell} (hm : frameMeas F)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫⁻ q : Label, ENNReal.ofReal (raysValue F (t,q))) = frameMass t (F t) := by
  have hi : Measurable (fun q : Label => (t,q)) :=
    measurable_const.prodMk measurable_id
  have hr : Measurable (fun q : Label => ENNReal.ofReal (raysValue F (t,q))) :=
    ((ray_measurable hm).comp hi).ennreal_ofReal
  have hf : Measurable (fun q : Label => ENNReal.ofReal (value (F t q.1) q.2)) := by
    unfold frameMeas at hm
    exact (hm.comp hi).ennreal_ofReal
  calc
    _ = ∫⁻ v : V, ∫⁻ b : ℝ, ENNReal.ofReal (raysValue F (t,b,v)) :=
      lintegral_prod_symm _ hr.aemeasurable
    _ = ∫⁻ v : V, ∫⁻ x, ENNReal.ofReal (value (F t x) v) ∂inAir t := by
      refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
      let k : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (value (F t x) v)
      calc
        _ = ∫⁻ b : ℝ, (domain t).indicator k (b + t * v 0) := by
          refine lintegral_congr_ae (Eventually.of_forall fun b => ?_)
          by_cases hx : t^2/2 < b + t * v 0
          · simp only [raysValue, ht, true_and, Set.indicator, domain,
              mem_Ioi, hx, ite_true, k]
          · simp only [raysValue, ht, true_and, Set.indicator, domain,
              mem_Ioi, hx, ite_false, ENNReal.ofReal_zero]
        _ = ∫⁻ x : ℝ, (domain t).indicator k x := by
          rw [lintegral_add_right_eq_self]
        _ = ∫⁻ x, ENNReal.ofReal (value (F t x) v) ∂inAir t :=
          lintegral_indicator (show MeasurableSet (domain t) from measurableSet_Ioi) k
    _ = ∫⁻ q : Label, ENNReal.ofReal (value (F t q.1) q.2)
          ∂(inAir t).prod volume :=
      (lintegral_prod_symm _ hf.aemeasurable).symm
    _ = frameMass t (F t) :=
      lintegral_prod _ hf.aemeasurable

private theorem ray_total_mass {F : ℝ → ℝ → Cell} {m : ℝ} (hm : frameMeas F)
    (h : ∀ᵐ t ∂clock, frameMass t (F t) = ENNReal.ofReal m) :
    (∫⁻ z : ℝ × Label, ENNReal.ofReal (raysValue F z)) = ENNReal.ofReal m := by
  have hr := ray_measurable hm
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ q : Label, ENNReal.ofReal (raysValue F (t,q)) :=
      lintegral_prod _ hr.ennreal_ofReal.aemeasurable
    _ = ∫⁻ t : ℝ, (Ioo (0:ℝ) 1).indicator (fun s => frameMass s (F s)) t := by
      refine lintegral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioo (0:ℝ) 1
      · rw [Set.indicator_of_mem ht]
        exact ray_slice_mass hm ht
      · simp only [Set.indicator, ht, ite_false, raysValue, false_and,
          ENNReal.ofReal_zero, lintegral_zero]
    _ = ∫⁻ t, frameMass t (F t) ∂clock :=
      lintegral_indicator
        (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo)
        (fun s : ℝ => frameMass s (F s))
    _ = ∫⁻ _t : ℝ, ENNReal.ofReal m ∂clock :=
      lintegral_congr_ae h
    _ = ENNReal.ofReal m := by
      simp [lintegral_const, clock, Real.volume_Ioo]

theorem ray_integrable {F : ℝ → ℝ → Cell} {m : ℝ} (hm : frameMeas F)
    (h : ∀ᵐ t ∂clock, frameMass t (F t) = ENNReal.ofReal m) :
    Integrable (raysValue F) := by
  have hr := ray_measurable hm
  have hn : 0 ≤ᵐ[volume] raysValue F :=
    Eventually.of_forall (ray_nonneg F)
  have hfin : (∫⁻ z : ℝ × Label, ENNReal.ofReal (raysValue F z)) ≠ ⊤ := by
    rw [ray_total_mass hm h]
    exact ENNReal.ofReal_ne_top
  exact (lintegral_ofReal_ne_top_iff_integrable hr.aestronglyMeasurable hn).mp hfin

end
end Column.Falling
