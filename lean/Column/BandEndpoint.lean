-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandVolume
public import Column.BandIntegrable
public import Column.HeatEstimate

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {T A H K α p P l m : ℝ} {b : ℝ → ℝ} {f : Gas}

theorem band_initial (hb : ∀ e, 0 < b e)
    (hi : Integrable (bandMark A H) space)
    (hF : Integrable (bandField A H K b f 0) space)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, horizontal H v → energy 1 x v ∈ shellBand A →
      exp K * b (energy 1 x v) ≤ f 0 x v)
    (hm : Measurable (Function.uncurry (bandField A H K b f))) :
    (K-1)*(∫ z, bandMark A H z ∂space) ≤ ∫ z, bandField A H K b f 0 z ∂space := by
  have hslice {G : ℝ → Point → ℝ} (h : Measurable (Function.uncurry G)) :
      Measurable (G 0) := h.comp (measurable_const.prodMk measurable_id)
  rw [← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) hF
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le
    (measurable_const.mul (bandMark_meas A H)) (hslice hm))).mpr
  filter_upwards [ae_restrict_of_ae h₀,ae_restrict_mem measurableSet_Ioi] with x hx hx'
  filter_upwards [hx hx'] with v hv
  rw [Pi.mul_apply]
  by_cases h : (x,v) ∈ strip A H
  · simp only [bandField,bandMark,indicator_of_mem h,one_mul,mul_one]
    have he := band_floor (hb (energy 1 x v)) (hv h.2 h.1)
    exact le_trans (sub_le_sub_left
      (show log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) K) he
  · simp only [bandField,bandMark,indicator_of_notMem h,mul_zero,zero_mul,le_refl]

def bar (m : ℝ) (z : Point) := barometric m 1 1 (energy 1 z.1 z.2)

theorem compare_int (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (hP : 0 ≤ P) (m : ℝ) :
    Integrable (fun z => |val f T z - bar m z|) space ∧
    (∫ z, |val f T z - bar m z| ∂space) = comparison f 1 1 m T := by
  have hi : Integrable (bar m) space := by
    have h := ref_int.const_mul (factor m)
    simpa only [show bar m = fun z => barometric m 1 1 (energy 1 z.1 z.2) from rfl,
      factor,reference,barometric,mul_one,div_one] using h
  have hm : Measurable (bar m) := by unfold bar barometric energy; fun_prop
  have ha : Measurable (fun z => |val f T z - bar m z|) := by
    simp_rw [← Real.norm_eq_abs]
    exact ((hf.at_time T).sub hm).norm
  refine ⟨((first_moment_control hf ⟨hT,le_rfl⟩ hp hP).1.sub hi).abs,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    ha.aestronglyMeasurable,space,lintegral_prod _ ha.ennreal_ofReal.aemeasurable]
  rfl

theorem band_upper {y x d : ℝ} (hy : 0 ≤ y) (hd : 0 < d) (hl : 0 < l)
    (hld : l ≤ d) (hx : x ≤ d) (hk : 0 ≤ K) :
    bandLog d K y ≤ 1 + |y-x|/l := by
  refine (band_values hd hk hy).2.2.1.trans ?_
  calc
    y/d ≤ (d+|y-x|)/d := div_le_div_of_nonneg_right (by linarith [le_abs_self (y-x)]) hd.le
    _ = 1 + |y-x|/d := by rw [add_div,div_self hd.ne']
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hl hld)

def bandError (A H : ℝ) (f : Gas) (m t : ℝ) :=
  (strip A H).indicator (fun z => |val f t z - bar m z|)

def bandNorm (A H : ℝ) (f : Gas) (m t : ℝ) := ∫ z, bandError A H f m t z ∂space

theorem error_int (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (hP : 0 ≤ P) (A H m : ℝ) : Integrable (bandError A H f m T) space :=
  (compare_int hf hT hp hP m).1.indicator (strip_meas A H)

theorem band_norm_le (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (hP : 0 ≤ P) (A H m : ℝ) :
    bandNorm A H f m T ≤ comparison f 1 1 m T := by
  obtain ⟨hi,he⟩ := compare_int hf hT hp hP m
  refine (integral_mono (error_int hf hT hp hP A H m) hi ?_).trans_eq he
  exact indicator_le_self' fun _ _ => abs_nonneg _

theorem norm_congr {F : Gas} (h : val F T =ᵐ[space] val f T) :
    bandNorm A H F m T = bandNorm A H f m T := by
  apply integral_congr_ae
  filter_upwards [h] with z hz
  by_cases he : z ∈ strip A H
  · simp only [bandError,indicator_of_mem he,hz]
  · simp only [bandError,indicator_of_notMem he]

theorem band_final (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (hP : 0 ≤ P) (hb : ∀ e, 0 < b e) (hK : 0 ≤ K) (hl : 0 < l)
    (hi : Integrable (bandMark A H) space)
    (hF : Integrable (bandField A H K b f T) space)
    (hbl : ∀ e ∈ shellBand A, l ≤ b e) (hbar : ∀ e ∈ shellBand A, barometric m 1 1 e ≤ b e) :
    (∫ z, bandField A H K b f T z ∂space) ≤
      (∫ z, bandMark A H z ∂space) + bandNorm A H f m T / l := by
  have hd := error_int hf hT hp hP A H m
  have hd' : Integrable (fun z => bandError A H f m T z / l) space := hd.div_const l
  rw [bandNorm,← integral_div,← integral_add hi hd']
  apply integral_mono hF (hi.add hd')
  intro z
  rw [Pi.add_apply]
  by_cases h : z ∈ strip A H
  · simp only [bandField,bandMark,bandError,indicator_of_mem h,one_mul]
    exact band_upper (hf.nonneg T z.1 z.2) (hb _) hl (hbl _ h.1) (hbar _ h.1) hK
  · simp only [bandField,bandMark,bandError,indicator_of_notMem h,zero_mul,zero_div,zero_add,le_refl]

end
end Column.HTheorem
