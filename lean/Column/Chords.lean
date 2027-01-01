-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Frame

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def cellMeas (F : ℝ → Cell) : Prop :=
  Measurable (fun q : ℝ × V => value (F q.1) q.2)

variable {t s : ℝ} {F H : ℝ → Cell} {G : ℝ × V → ℝ}

/-- Measure in the vertical velocity can be replaced by measure in the
height at any other time, keeping the horizontal components fixed. -/
theorem line_sections (h : onLines t F G) (s : ℝ) (ht : t ≠ s) :
    ∀ᵐ x ∂inAir t, ∀ᵐ y ∂inAir s, ∀ᵐ w : ℝ × ℝ,
      value (F x) (cart (chord t s x y) w) =
      G (x-t*chord t s x y,cart (chord t s x y) w) := by
  have hne := sub_ne_zero.mpr (Ne.symm ht)
  filter_upwards [h] with x hx
  have hprod : ∀ᵐ q : ℝ × ℝ × ℝ ∂(volume.prod volume),
      value (F x) (cart q.1 q.2) = G (x-t*q.1,cart q.1 q.2) :=
    velocity_map.quasiMeasurePreserving.ae hx
  have hne' : (s-t)⁻¹ ≠ 0 := inv_ne_zero hne
  apply ae_restrict_of_ae
  filter_upwards [ae_affine (Measure.ae_ae_of_ae_prod hprod) hne' (-(s-t)⁻¹*x)] with y hy
  rw [show chord t s x y = (s-t)⁻¹*y + (-(s-t)⁻¹*x) by unfold chord;ring]
  exact hy

theorem chord_symm (t s x y : ℝ) : chord s t y x = chord t s x y := by
  unfold chord
  rw [← neg_sub y x,← neg_sub s t,neg_div_neg_eq]

theorem intercept (ht : t ≠ s) (x y : ℝ) :
    y-s*chord t s x y = x-t*chord t s x y := by
  have h := sub_ne_zero.mpr (Ne.symm ht)
  unfold chord
  field_simp
  ring

theorem swap_line (hs : onLines s H G) (hm : cellMeas H) (hG : Measurable G) (ht : t ≠ s) :
    ∀ᵐ x ∂inAir t, ∀ᵐ y ∂inAir s, ∀ᵐ w : ℝ × ℝ,
      value (H y) (cart (chord s t y x) w) =
      G (y-s*chord s t y x,cart (chord s t y x) w) := by
  let U (p : (ℝ × ℝ) × ℝ × ℝ) := cart (chord s t p.1.1 p.1.2) p.2
  have hu : Measurable U := cart_meas.comp (show Measurable
      (fun p : (ℝ × ℝ) × ℝ × ℝ => (chord s t p.1.1 p.1.2,p.2)) by unfold chord; fun_prop)
  have hb : MeasurableSet {p : (ℝ × ℝ) × ℝ × ℝ |
      ¬ value (H p.1.1) (U p) = G (p.1.1-s*chord s t p.1.1 p.1.2,U p)} :=
    (measurableSet_eq_fun ((show Measurable _ from hm).comp
      (measurable_fst.fst.prodMk hu))
      (hG.comp (show Measurable (fun p : (ℝ × ℝ) × ℝ × ℝ =>
        (p.1.1-s*chord s t p.1.1 p.1.2,U p)) by unfold chord; fun_prop))).compl
  refine (Measure.ae_ae_comm (p := fun y x => ∀ᵐ w : ℝ × ℝ,
    value (H y) (cart (chord s t y x) w) =
      G (y-s*chord s t y x,cart (chord s t y x) w)) ?_).mp
    (line_sections hs t (Ne.symm ht))
  simp only [ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) hb) measurable_const

theorem chords (h : onLines t F G) (hs : onLines s H G) (hm : cellMeas H)
    (hG : Measurable G) (ht : t ≠ s) :
    ∀ᵐ x ∂inAir t, ∀ᵐ y ∂inAir s, compare t s x y (F x) (H y) := by
  filter_upwards [line_sections h s ht,swap_line hs hm hG ht] with x hx hx'
  filter_upwards [hx,hx'] with y hy hy'
  rw [chord_symm,intercept ht] at hy'
  unfold compare
  filter_upwards [hy,hy'] with w hw hw'
  exact hw.trans hw'.symm

theorem live {m : ℝ} (hm : 0 < m) (hf : frameMass t F = ENNReal.ofReal m)
    {P : ℝ → Prop} (h : ∀ᵐ x ∂inAir t, P x) :
    ∃ x : ℝ, 0 < (F x).c ∧ P x := by
  by_contra! hnone
  have h₀ : frameMass t F = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [h] with x hx
    have hdead : ¬ 0 < (F x).c := fun hpos => hnone x hpos hx
    simp [value,hdead]
  exact (ENNReal.ofReal_pos.mpr hm).ne' (hf.symm.trans h₀)

end
end Column.Falling
