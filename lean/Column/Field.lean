-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Bulk

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def times (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

instance (T : ℝ) : SigmaFinite (times T) := by unfold times; infer_instance

def along (F : Point → ℝ) (q : Ray) (u : ℝ) : ℝ :=
  q.1 * F (point q u)

def sectionMass (F : Point → ℝ) (q : Ray) : ℝ :=
  ∫ u in Ioc 0 (duration q), along F q u

theorem bulk_eq (F : Point → ℝ) (q : Ray) :
    (fun u => bulk F (q,u)) = (Ioc (0:ℝ) (duration q)).indicator (along F q) := by
  funext u
  by_cases h : u ∈ Ioc (0:ℝ) (duration q) <;> simp [h,bulk,Set.indicator,along]

theorem section_eq (F : Point → ℝ) (q : Ray) :
    sectionMass F q = ∫ u : ℝ, bulk F (q,u) := by
  rw [bulk_eq,integral_indicator measurableSet_Ioc]
  rfl

variable {F : Point → ℝ} {R : ℝ → Point → ℝ} {T : ℝ}

theorem section_int (hf : Measurable F) (hi : Integrable F space) :
    Integrable (sectionMass F) rays := by
  have h := (bulk_int hf hi).integral_prod_left
  simpa only [funext (section_eq F)] using h

theorem section_integral (hf : Measurable F) (hi : Integrable F space) :
    (∫ q, sectionMass F q ∂rays) = ∫ z, F z ∂space := by
  simp_rw [section_eq]
  exact (integral_prod _ (bulk_int hf hi)).symm.trans (bulk_integral hf hi)

theorem along_int (hf : Measurable F) (hi : Integrable F space) :
    ∀ᵐ q ∂rays, IntervalIntegrable (along F q) volume 0 (duration q) := by
  filter_upwards [(bulk_int hf hi).prod_right_ae,dur_pos] with q hq hl
  rw [bulk_eq,integrable_indicator_iff measurableSet_Ioc] at hq
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le).mpr hq

theorem time_bulk_meas (hm : Measurable (Function.uncurry R)) :
    Measurable (fun z : ℝ × Ray × ℝ => bulk (R z.1) z.2) := by
  unfold bulk
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_snd.snd).inter
      (measurableSet_le measurable_snd.snd (measurable_const.mul measurable_snd.fst.fst))
  · exact measurable_snd.fst.fst.mul
      (hm.comp (measurable_fst.prodMk (point_meas.comp measurable_snd)))
  · exact measurable_const

theorem section_meas (hm : Measurable F) : Measurable (sectionMass F) := by
  rw [funext (section_eq F)]
  exact (bulk_meas hm).stronglyMeasurable.integral_prod_right'.measurable

theorem time_section_meas (hm : Measurable (Function.uncurry R)) :
    Measurable (fun z : ℝ × Ray => sectionMass (R z.1) z.2) := by
  simp_rw [section_eq]
  have h : Measurable (fun z : (ℝ × Ray) × ℝ => bulk (R z.1.1) (z.1.2,z.2)) :=
    (time_bulk_meas hm).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem time_bulk_int (hm : Measurable (Function.uncurry R))
    (hi : Integrable (Function.uncurry R) ((times T).prod space)) :
    Integrable (fun z : ℝ × Ray × ℝ => bulk (R z.1) z.2)
      ((times T).prod (rays.prod volume)) := by
  refine (integrable_prod_iff (time_bulk_meas hm).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [hi.prod_right_ae] with t ht
    exact bulk_int (F := R t) (hm.comp (measurable_const.prodMk measurable_id)) ht
  · have h := ((integrable_prod_iff hi.1).mp hi).2
    apply h.congr
    filter_upwards [hi.prod_right_ae] with t ht
    have hm' : Measurable (R t) := hm.comp (measurable_const.prodMk measurable_id)
    have hnorm := bulk_integral hm'.norm ht.norm
    refine hnorm.symm.trans ?_
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a_pos] with z hz
    unfold bulk
    split
    · rw [norm_mul,Real.norm_of_nonneg hz.le]
    · simp

theorem time_section_int (hm : Measurable (Function.uncurry R))
    (hi : Integrable (Function.uncurry R) ((times T).prod space)) :
    Integrable (fun z : ℝ × Ray => sectionMass (R z.1) z.2) ((times T).prod rays) := by
  have h := (measurePreserving_prodAssoc (times T) rays volume).integrable_comp_of_integrable
    (time_bulk_int hm hi)
  simp_rw [section_eq]
  exact h.integral_prod_left

theorem source_int (hm : Measurable (Function.uncurry R))
    (hi : Integrable (Function.uncurry R) ((times T).prod space)) :
    ∀ᵐ q ∂rays, Integrable (fun p : ℝ × ℝ => along (R p.1) q p.2)
      ((times T).prod (volume.restrict (Ioc 0 (duration q)))) := by
  have h₁ := (measurePreserving_prodAssoc (times T) rays volume).integrable_comp_of_integrable
    (time_bulk_int hm hi)
  have h₂ := ((Measure.measurePreserving_swap (μ := rays) (ν := times T)).prod
    (MeasurePreserving.id (volume : Measure ℝ))).integrable_comp_of_integrable h₁
  have h₃ := (measurePreserving_prodAssoc rays (times T) volume).symm.integrable_comp_of_integrable h₂
  filter_upwards [h₃.prod_right_ae] with q hq
  rw [show (times T).prod (volume.restrict (Ioc 0 (duration q))) =
    ((times T).prod volume).restrict (univ ×ˢ Ioc (0:ℝ) (duration q)) by
      rw [← Measure.prod_restrict,Measure.restrict_univ]]
  apply (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioc)).mp
  convert hq using 1
  funext z
  change _ = bulk (R z.1) (q,z.2)
  by_cases h : z.2 ∈ Ioc 0 (duration q) <;> simp [Set.indicator,along,bulk,h]

end
end Column.Stability
