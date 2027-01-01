-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatSource

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {T t α p P δ m : ℝ} {f : Gas}

def gauss (β : ℝ) (z : Point) := exp (-β*energy 1 z.1 z.2)

theorem gauss_int {β : ℝ} (hβ : 0 < β) : Integrable (gauss β) space := by
  refine (reference_moment hβ).mono' ?_ ?_
  · exact ((measurable_const.mul (E_meas 1)).exp).aestronglyMeasurable
  · filter_upwards with z
    rw [gauss,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (norm_nonneg _))

theorem ref_int : Integrable (fun z : Point => reference (energy 1 z.1 z.2)) space := by
  have h := gauss_int zero_lt_one
  unfold gauss at h
  simpa only [reference,neg_one_mul] using h

def budget (f : Gas) (m : ℝ) :=
  (entropy f m 0).toReal + (|log (factor m)|+1)*(mass (val f 0)).toReal +
    (∫ z, reference (energy 1 z.1 z.2) ∂space) + 1

theorem mass_start (hf : OnInterval T α p P f) (hT : 0 ≤ T) (hp : 6 < p) (hP : 0 ≤ P) :
    (∫ z, val f 0 z ∂space) = (mass (val f 0)).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => hf.nonneg _ _ _)
    (first_moment_control hf ⟨le_rfl,hT⟩ hp hP).1.aestronglyMeasurable

private theorem real_bound {F : Point → ℝ} {B : ℝ}
    (hn : ∀ z, 0 ≤ F z) (hmeas : Measurable F) (hnn : 0 ≤ B)
    (h : (∫⁻ z, ENNReal.ofReal (F z) ∂space) ≤ ENNReal.ofReal B) :
    Integrable F space ∧ (∫ z, F z ∂space) ≤ B := by
  have hp : 0 ≤ᵐ[space] F := Eventually.of_forall hn
  refine ⟨⟨hmeas.aestronglyMeasurable,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hp]
    exact h.trans_lt ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae hp hmeas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hnn)

theorem budget_nonneg (f : Gas) (m : ℝ) : 0 ≤ budget f m := by
  unfold budget
  have hpos : 0 ≤ ∫ z : Point, reference (energy 1 z.1 z.2) ∂space :=
    integral_nonneg fun _ => (ref_pos _).le
  exact add_nonneg (add_nonneg (add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (add_nonneg (abs_nonneg _) zero_le_one) ENNReal.toReal_nonneg)) hpos) zero_le_one

private theorem heat_step (hf : OnInterval T α p P f) (hT : 0 < T)
    (hp : 6 < p) (hP : 0 ≤ P) (ha : α ∈ Ioc (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hin : Integrable (ent δ f 0) space)
    (hi : Integrable (Function.uncurry (prod δ f)) ((times T).prod space))
    (hle : (∫ z, prod δ f z.1 z.2 ∂(times T).prod space) ≤ 1) :
    (∫⁻ z, ENNReal.ofReal (ent δ f T z) ∂space) ≤
      ENNReal.ofReal ((∫ z, ent δ f 0 z ∂space) + 1) := by
  obtain ⟨he,hh,hw⟩ := heat_edges hf hT hp hP ha hd
  have hc (n : ℕ) : Transport (clippedField n (ent δ f)) (clippedField n (prod δ f)) T :=
    clip_transport (F := ent δ f) (R := prod δ f) hT.le (heat_field_meas hf)
      (heat_net_meas hf) he hh hi (heat_increment hf hd.1)
      (clipped_heat_int hf hp hP hd ref_int ⟨le_rfl,hT.le⟩ n)
      (clipped_heat_int hf hp hP hd ref_int ⟨hT.le,le_rfl⟩ n)
  have hn (z : Point) : 0 ≤ ent δ f T z :=
    heat_pos hd.1 (hf.nonneg T z.1 z.2) (energy 1 z.1 z.2)
  have hl := cut_limit (F := ent δ f) (R := prod δ f) hin hi he hh hc
  have hu := cutoff_bound (T := T) (F := ent δ f) (R := prod δ f) hn hc hl
  exact hu.trans (ENNReal.ofReal_le_ofReal (add_le_add
    (add_le_of_nonpos_right (sub_nonpos.mpr hw)) hle))

private theorem heat_start (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (hP : 0 ≤ P) (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hd : δ ∈ Ioc (0:ℝ) 1) :
    Integrable (ent δ f 0) space ∧ (∫ z, ent δ f 0 z ∂space) + 1 ≤ budget f m := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hval : Measurable (val f 0) := hf.meas.comp (measurable_const.prodMk measurable_id)
  have hpt (y E : ℝ) (hy : 0 ≤ y) := heat_initial (E := E) hd (factor_pos hm) hy
  have hs := init_control (f := f) hm hd (first_moment_control hf h₀ hp hP).1 hval
    (fun z => hf.nonneg 0 z.1 z.2) hH ref_int hpt
  unfold budget
  rw [← mass_start hf hT hp hP]
  exact ⟨hs.1,add_le_add hs.2 le_rfl⟩

private theorem measurable_slice {F : ℝ → Point → ℝ}
    (hm : Measurable (Function.uncurry F)) (t : ℝ) : Measurable (F t) :=
  hm.comp (measurable_const.prodMk measurable_id)

private theorem heat_finish (hf : OnInterval T α p P f)
    (hd : 0 < δ)
    (hu : (∫⁻ z, ENNReal.ofReal (ent δ f T z) ∂space) ≤ ENNReal.ofReal (budget f m)) :
    Integrable (ent δ f T) space ∧ (∫ z, ent δ f T z ∂space) ≤ budget f m := by
  have hn (z : Point) : 0 ≤ ent δ f T z :=
    heat_pos hd (hf.nonneg T z.1 z.2) (energy 1 z.1 z.2)
  have hmeas := measurable_slice (F := ent δ f) (heat_field_meas (δ := δ) hf) T
  exact real_bound (F := ent δ f T) (B := budget f m) hn hmeas (budget_nonneg f m) hu

/-- Choose the regularization separately on this interval. Only the size
of the error, not the regularization parameter, must be uniform. -/
theorem heat_estimate (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (hP : 0 ≤ P) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤) :
    ∃ δ > 0, Integrable (ent δ f T) space ∧
      (∫ z, ent δ f T z ∂space) ≤ budget f m := by
  obtain ⟨δ,hd,hi,hle⟩ := small_production hf hp hP
  obtain ⟨hin,hb⟩ := heat_start hf hT hp hP hm hH hd
  refine ⟨δ,hd.1,?_⟩
  rcases hT.eq_or_lt with h | h
  · rw [← h]
    exact ⟨hin,(le_add_of_nonneg_right (a := (∫ z, ent δ f 0 z ∂space)) (zero_le_one : (0:ℝ) ≤ 1)).trans hb⟩
  have hu := heat_step hf h hp hP ha hd hin hi hle
  exact heat_finish hf hd.1 (hu.trans (ENNReal.ofReal_le_ofReal hb))

end
end Column.HTheorem
