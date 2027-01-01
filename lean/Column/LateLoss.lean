-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Column.MirrorTerms

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Mirror

variable {m M H : ℝ} {f : Gas} {w : V}

theorem production_meas {X Y : History → ℝ}
    (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun z => production (X z) (Y z)) := by
  unfold production
  apply Measurable.ite (measurableSet_eq_fun hx hy) measurable_const
  apply Measurable.ite ((measurableSet_lt measurable_const hx).inter
    (measurableSet_lt measurable_const hy)) _ measurable_const
  exact ENNReal.measurable_ofReal.comp
    ((continuous_abs.measurable.comp (hx.sub hy)).mul
      (continuous_abs.measurable.comp ((Real.measurable_log.comp hx).sub
        (Real.measurable_log.comp hy))))

theorem entropy_time (h : Admissible f full) :
    ∃ F : ℝ → ℝ≥0∞, Measurable F ∧ ∀ I : Set ℝ, entropyLoss I f full = ∫⁻ t in I, F t := by
  let G := fun z => production (intensity f full z) (intensity f full (turn z))
  have hm : Measurable G :=
    production_meas (intensity_meas h) ((intensity_meas h).comp turn_meas)
  have ha := atCell_meas hm
  refine ⟨fun t => ∫⁻ x in Ioi (0:ℝ), atCell G (t,x),ha.lintegral_prod_right',?_⟩
  intro I
  change (∫⁻ z, G z ∂collisions I) = _
  rw [cells _ _ hm, zone,lintegral_prod _ ha.aemeasurable]

theorem loss_zero (h : MirrorBounds f m M H w) :
    Tendsto (fun T : ℝ => entropyLoss (Icc (T-1) T) f full) atTop (𝓝 0) := by
  obtain ⟨F,hm,hF⟩ := entropy_time h.gas
  have hf := h.loss
  rw [hF] at hf
  let D (T : ℝ) := (Icc (T-1) T).indicator F
  have hd : ∀ᶠ T in atTop, Measurable (D T) :=
    Eventually.of_forall (fun _ => hm.indicator measurableSet_Icc)
  have hb : ∀ᶠ T in atTop, ∀ᵐ t ∂(volume.restrict (Ici (0:ℝ))), D T t ≤ F t :=
    Eventually.of_forall (fun _ => Eventually.of_forall fun _ => indicator_le_self' (fun _ _ => zero_le) _)
  have hz : ∀ᵐ t ∂(volume.restrict (Ici (0:ℝ))), Tendsto (fun T => D T t) atTop (𝓝 0) := by
    refine Eventually.of_forall fun t => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (t+1)] with T hT
    exact (indicator_of_notMem (show t ∉ Icc (T-1) T from
      fun h' => by linarith [h'.1]) F).symm
  have ht := tendsto_lintegral_filter_of_dominated_convergence (f := fun _ => 0) F hd hb hf hz
  rw [lintegral_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  unfold D
  rw [hF,lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left (show Icc (T-1) T ⊆ Ici (0:ℝ) from
      fun t ht => show 0 ≤ t by linarith [ht.1])]

theorem variation_zero (h : MirrorBounds f m M H w) {κ : ℝ} (hκ : κ ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun T : ℝ => variation (Icc (T-1) T) f full 1 κ) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := h.count κ hκ
  have htwo := ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hB
  have hl : Tendsto (fun T : ℝ => (2*B)*entropyLoss (Icc (T-1) T) f full) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul (loss_zero h) (Or.inr htwo))
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop (1:ℝ), ENNReal.tendsto_nhds_zero.mp hl _
    (pos_iff_ne_zero.mpr (pow_ne_zero 2 he.ne'))] with T hT hh
  have hn := ne_top_of_le_ne_top hB (hb _ hT)
  have hsq := (variation_enn h.gas hn).trans
    ((mul_le_mul_left (mul_le_mul_right (hb T hT) 2) _).trans hh)
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_natCast] at hsq
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).mp hsq

end
end Column.Isolated
