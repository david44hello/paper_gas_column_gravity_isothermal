-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandFieldInt

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {T t A H K α p P : ℝ} {b : ℝ → ℝ} {f : Gas}

theorem band_field_int (hf : OnInterval T α p P f) (hb : ∀ e, 0 < b e) (hK : 0 ≤ K)
    (hF : Measurable (Function.uncurry (bandField A H K b f)))
    (hi : Integrable (bandMark A H) space) (t : ℝ) :
    Integrable (bandField A H K b f t) space := by
  have hslice {G : ℝ → Point → ℝ} (h : Measurable (Function.uncurry G)) :
      Measurable (G t) := h.comp (measurable_const.prodMk measurable_id)
  have hm := hslice hF
  refine (hi.mul_const K).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  obtain ⟨hn,hl,-⟩ := band_values (hb (energy 1 z.1 z.2)) hK (hf.nonneg t z.1 z.2)
  exact (Real.norm_of_nonneg (mul_nonneg (bandMark_nonneg A H z) hn)).le.trans
    (mul_le_mul_of_nonneg_left hl (bandMark_nonneg _ _ _))

theorem band_edge_int (hf : OnInterval T α p P f) (hb : ∀ e, 0 < b e) (hK : 0 ≤ K)
    (hF : Measurable (Function.uncurry (bandField A H K b f)))
    (hi : Integrable (gate A H) rays) {r : Ray → ℝ} (hr : Measurable r) :
    Integrable (edge (bandField A H K b f) r) ((times T).prod rays) := by
  have : IsFiniteMeasure (times T) := by unfold times; infer_instance
  have hdom : Integrable (fun z : ℝ × Ray => gate A H z.2 * K) ((times T).prod rays) :=
    (hi.mul_const K).comp_snd (times T)
  refine hdom.mono' (edge_meas hF hr).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae a_pos] with z hz
  let u := point z.2 (r z.2)
  obtain ⟨hn,hl,-⟩ := band_values (hb (energy 1 u.1 u.2)) hK (hf.nonneg z.1 u.1 u.2)
  have hg : 0 ≤ gate A H z.2 := mul_nonneg hz.le (bandMark_nonneg _ _ _)
  rw [edge,along,bandField,bandMark_point,← mul_assoc]
  exact (Real.norm_of_nonneg (mul_nonneg hg hn)).le.trans (mul_le_mul_of_nonneg_left hl hg)

theorem integrate_time {F : ℝ → ℝ} {B : ℝ} (hT : 0 ≤ T)
    (hi : Integrable F (times T)) (h : ∀ᵐ t ∂times T, F t ≤ B) :
    (∫ t, F t ∂times T) ≤ T*B := by
  have hc : Integrable (fun _ => B) (times T) := by unfold times; exact integrable_const _
  refine (integral_mono_ae hi hc h).trans_eq ?_
  simp only [integral_const,times,measureReal_def,Measure.restrict_apply_univ,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hT,smul_eq_mul]

end
end Column.HTheorem
