-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Weak

@[expose] public section
namespace Column.Falling
open MeasureTheory Filter Set Real
open scoped ENNReal Topology ContDiff
noncomputable section

open MeasureTheory.Measure in
theorem ray_average {B : ℝ × Label → ℝ} (hi : Integrable B)
    (h : ∀ᵐ q : Label, ∃ C : ℝ, ∀ᵐ t : ℝ, active t q → B (t,q) = C) :
    ∃ G : Label → ℝ, Measurable G ∧
      ∀ᵐ q : Label, ∀ᵐ t : ℝ, active t q → B (t,q) = G q := by
  let S : Set (ℝ × Label) := {z | active z.1 z.2}
  let T (q : Label) : Set ℝ := {t | active t q}
  have hS : MeasurableSet S := by
    change MeasurableSet ((Prod.fst ⁻¹' Ioo (0 : ℝ) 1) ∩
      {z : ℝ × Label | z.1 ^ 2 / 2 < z.2.1 + z.1 * z.2.2 0})
    refine (measurableSet_Ioo.preimage measurable_fst).inter ?_
    exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have hT : Measurable (fun q : Label => volume (T q)) := by
    change Measurable (fun q : Label =>
      (volume : Measure ℝ) ((fun t : ℝ => (t,q)) ⁻¹' S))
    exact measurable_measure_prodMk_right hS
  let N (q : Label) : ℝ := ∫ t : ℝ, S.indicator B (t,q)
  have hiS : Integrable (S.indicator B)
      ((volume : Measure ℝ).prod (volume : Measure Label)) :=
    hi.indicator hS
  have hiN : Integrable N := hiS.integral_prod_right
  have hmN : AEMeasurable N volume := hiN.aemeasurable
  refine ⟨fun q => hmN.mk N q / (volume (T q)).toReal,
    hmN.measurable_mk.div hT.ennreal_toReal, ?_⟩
  filter_upwards [h, hmN.ae_eq_mk] with q hq he
  obtain ⟨C, hC⟩ := hq
  have hmT : MeasurableSet (T q) :=
    hS.preimage (show Measurable (fun t : ℝ => (t,q)) from
      measurable_id.prodMk measurable_const)
  by_cases hz : volume (T q) = 0
  · have hnot : ∀ᵐ t : ℝ, t ∉ T q := by
      rw [ae_iff]
      simpa using hz
    filter_upwards [hnot] with t ht
    intro ha
    exact (ht ha).elim
  have hfin : volume (T q) ≠ ⊤ := by
    have hsub : T q ⊆ Ioo (0 : ℝ) 1 := fun _ ht => ht.1
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    simp [Real.volume_Ioo]
  have hden : (volume (T q)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hz hfin).ne'
  have hN : N q = (volume (T q)).toReal * C := by
    calc
      N q = ∫ t : ℝ, (T q).indicator (fun _ => C) t := by
        unfold N
        apply integral_congr_ae
        filter_upwards [hC] with t ht
        by_cases ha : active t q
        · simp [S, T, Set.indicator, ha, ht ha]
        · simp [S, T, Set.indicator, ha]
      _ = (volume (T q)).toReal * C := by
        rw [integral_indicator hmT, setIntegral_const]
        simp [Measure.real, smul_eq_mul]
  have havg : hmN.mk N q / (volume (T q)).toReal = C := by
    apply (div_eq_iff hden).2
    exact he.symm.trans (hN.trans (mul_comm _ _))
  filter_upwards [hC] with t ht
  intro ha
  exact (ht ha).trans havg.symm

end
end Column.Falling
