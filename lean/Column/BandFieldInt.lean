-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

theorem band_meas {T α p P A H K : ℝ} {f : Gas} {b : ℝ → ℝ}
    (hf : OnInterval T α p P f) (hm : Measurable b) :
    Measurable (Function.uncurry (bandField A H K b f)) ∧
    Measurable (Function.uncurry (bandSource A H K b f)) := by
  have hv : Measurable (Function.uncurry (val f)) := hf.meas
  have hn := net_meas hf
  have ha : Measurable (fun q : ℝ × Point => bandMark A H q.2) :=
    (bandMark_meas A H).comp measurable_snd
  have he : Measurable (fun q : ℝ × Point => energy 1 q.2.1 q.2.2) :=
    (E_meas 1).comp measurable_snd
  have hc : Measurable (fun q : ℝ × Point => b (energy 1 q.2.1 q.2.2)) :=
    hm.comp he
  have h1 : Measurable (fun _ : ℝ × Point => (1 : ℝ)) := measurable_const
  have hk : Measurable (fun _ : ℝ × Point => exp (-K)) := measurable_const
  constructor
  · exact ha.mul ((h1.add (hv.div hc)).log.sub
      (h1.add ((hk.mul hv).div hc)).log)
  · exact ha.mul (((h1.div (hc.add hv)).sub
      (hk.div (hc.add (hk.mul hv)))).mul hn)

theorem band_force_int {T α p P A H K l : ℝ} {f : Gas} {b : ℝ → ℝ}
    (hf : OnInterval T α p P f) (hp : 6 < p) (hP : 0 ≤ P)
    (hb : ∀ e, 0 < b e) (hK : 0 ≤ K) (hm : Measurable b)
    (hl : 0 < l) (hbl : ∀ e ∈ shellBand A, l ≤ b e) :
    Integrable (Function.uncurry (bandSource A H K b f)) ((times T).prod space) := by
  refine ((net_int hf hp hP).norm.const_mul (1 / l)).mono'
    (band_meas (H := H) (A := A) (K := K) hf hm).2.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  rintro ⟨t,z⟩
  change ‖bandSource A H K b f t z‖ ≤ 1 / l * ‖net f t z‖
  unfold bandSource bandMark
  by_cases hz : z ∈ strip A H
  · have hy : 0 ≤ val f t z := hf.nonneg t z.1 z.2
    have hle : l ≤ b (energy 1 z.1 z.2) :=
      hbl (energy 1 z.1 z.2) hz.1
    obtain ⟨_, _, _, hs, hu, _⟩ :=
      band_values (hb (energy 1 z.1 z.2)) hK hy
    rw [Set.indicator_of_mem hz, one_mul, norm_mul, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right
      (hu.trans (one_div_le_one_div_of_le hl hle)) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hz, zero_mul, norm_zero]
    exact mul_nonneg (one_div_nonneg.mpr hl.le) (norm_nonneg _)

end
end Column.HTheorem
