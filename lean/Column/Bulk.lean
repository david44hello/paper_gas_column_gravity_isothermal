-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Coordinates
public import Column.Ray

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-! # The volume measure of the column and the measure of rays -/

def bulk (F : Point → ℝ) (z : Ray × ℝ) : ℝ :=
  if z.2 ∈ Ioc 0 (duration z.1) then z.1.1 * F (point z.1 z.2) else 0

instance : SigmaFinite space := by unfold space; infer_instance
instance : SigmaFinite rays := by unfold rays; infer_instance

@[fun_prop] theorem point_meas : Measurable (Function.uncurry point) := by
  apply Measurable.prodMk
  · unfold height
    fun_prop
  · exact velocity_map.measurable.comp
      ((measurable_fst.fst.sub measurable_snd).prodMk measurable_fst.snd)

theorem a_pos : ∀ᵐ q : Ray ∂rays, 0 < q.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

theorem dur_pos : ∀ᵐ q : Ray ∂rays, 0 < duration q := by
  filter_upwards [a_pos] with q hq
  exact mul_pos two_pos hq

theorem ae_ray {P : Ray → Prop}
    (h : ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, P (a,y,z))
    (hm : MeasurableSet {q | P q}) : ∀ᵐ q ∂rays, P q := by
  unfold rays
  refine (Measure.ae_prod_iff_ae_ae hm).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae h] with a ha h'
  exact (Measure.ae_prod_iff_ae_ae
    (p := fun q : ℝ × ℝ => P (a,q)) (hm.preimage
      ((measurable_const (a := a)).prodMk measurable_id))).mpr (h' ha)

@[fun_prop] theorem bulk_meas {F : Point → ℝ} (hf : Measurable F) : Measurable (bulk F) := by
  unfold bulk
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.mul measurable_fst.fst))
  · exact measurable_fst.fst.mul (hf.comp point_meas)
  · exact measurable_const

/-- This change of variables also holds for the two one-sided parts of
a signed function. The endpoints in the flight integral may be included. -/
theorem bulk_lintegral {F : Point → ℝ} (hf : Measurable F) :
    (∫⁻ z, ENNReal.ofReal (bulk F z) ∂rays.prod volume) =
    ∫⁻ z, ENNReal.ofReal (F z) ∂space := by
  have hm : Measurable (fun z => ENNReal.ofReal (bulk F z)) := (bulk_meas hf).ennreal_ofReal
  have hm' : Measurable (fun z => ENNReal.ofReal (F z)) := hf.ennreal_ofReal
  unfold space rays
  rw [lintegral_prod _ hm.aemeasurable,lintegral_prod _ hm'.aemeasurable,
      ← flight_integral zero_lt_one hm',
      lintegral_prod _ (hm.lintegral_prod_right' (ν := (volume : Measure ℝ))).aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro a ha
  have hh : 0 < a := ha
  have hsub := (hm.lintegral_prod_right' (ν := (volume : Measure ℝ))).comp
    ((measurable_const (a := a)).prodMk measurable_id)
  refine (lintegral_prod _ hsub.aemeasurable).trans ?_
  refine lintegral_congr fun y => lintegral_congr fun z => ?_
  dsimp only [Function.comp_apply,id_eq]
  have hI : Ioc (0:ℝ) (2*a) =ᵐ[volume] Ioo 0 (2*a) := Ioo_ae_eq_Ioc.symm
  rw [← Measure.restrict_congr_set hI,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Ioc (0:ℝ) (2*a)
  · simp only [bulk,duration,hu,ite_true,indicator_of_mem hu,lift,point,div_one,
      ENNReal.ofReal_mul hh.le]
  · simp [bulk,duration,hu]

theorem bulk_int {F : Point → ℝ} (hf : Measurable F) (hi : Integrable F space) :
    Integrable (bulk F) (rays.prod volume) := by
  have he : (fun z => |bulk F z|) =ᵐ[rays.prod volume] bulk (fun z => |F z|) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a_pos] with z hz
    unfold bulk
    split
    · exact (abs_mul _ _).trans (by rw [abs_of_pos hz])
    · exact abs_zero
  refine ⟨(bulk_meas hf).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have h := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at h
  simp only [Real.norm_eq_abs] at h ⊢
  exact lt_of_eq_of_lt ((lintegral_congr_ae (he.fun_comp ENNReal.ofReal)).trans
    (bulk_lintegral (F := fun z => |F z|) (by fun_prop))) h

theorem bulk_integral {F : Point → ℝ} (hf : Measurable F) (hi : Integrable F space) :
    (∫ z, bulk F z ∂rays.prod volume) = ∫ z, F z ∂space := by
  have he : (fun z => -bulk F z) = bulk (fun z => -F z) := by
    funext z
    unfold bulk
    split <;> simp
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (bulk_int hf hi),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,bulk_lintegral hf]
  have hh := bulk_lintegral (F := fun z => -F z) hf.neg
  rw [← he] at hh
  rw [hh]

end
end Column.Stability
