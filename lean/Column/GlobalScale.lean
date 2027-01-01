-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PhysicalUnique

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Column.Units Versions Stability
variable {f : Gas} {g b α p : ℝ}

theorem half_line_paths (hg : 0 < g) (hb : 0 < b)
    (hf : Flow f g (b^2) α (Ici 0)) :
    ∀ᵐ q : Launch, pathLaw (convertGas g b f) 1 1 α (Ici 0) q := by
  have hreal := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hb.ne'
  have hmap : QuasiMeasurePreserving (convertLabel b) volume volume :=
    (hreal.prodMap (hreal.prodMap hreal)).prodMap hreal
  have hq : ∀ᵐ q : Launch, pathLaw f g (b^2) α (Ici 0) (convertLabel b q) :=
    hmap.ae hf.paths
  have htime (s : ℝ) (hs : s ∈ Ici (0:ℝ)) : b*s ∈ Ici (0:ℝ) := mul_nonneg hb.le hs
  filter_upwards [hq] with q hh ha
  obtain ⟨hw,hac⟩ := hh (mul_pos hb ha)
  refine ⟨fun hd => wall_scale hb (hw (htime _ hd)),?_⟩
  intro l r hl hlr hr ht hs
  refine segment_scale hg hb q hlr (hac _ _ (mul_nonneg hb.le hl)
    (mul_le_mul_of_nonneg_left hlr hb.le) ?_ ?_ ?_)
  · change b*r ≤ 2*(b*q.1.1)
    nlinarith
  · simpa only [convertLabel,mul_add] using htime _ ht
  · simpa only [convertLabel,mul_add] using htime _ hs

theorem global_scale (hb : 0 < b) (hf : Global f g (b^2) α p) :
    Global (convertGas g b f) 1 1 α p := by
  have hg := hf.gravity
  have hA : 0 < b^5/g := by positivity
  have hx : 0 < b^2/g := by positivity
  refine ⟨⟨?_,?_,half_line_paths hg hb hf.toFlow⟩,one_pos,one_pos,
    hf.accommodation,hf.power,?_⟩
  · exact (aemeasurable_const (b := b^5/g)).mul
      (hf.measurable.comp_quasiMeasurePreserving (units_map hg hb))
  · filter_upwards [(units_map hg hb).ae hf.nonneg] with z hz
    exact mul_nonneg hA.le hz
  obtain ⟨P,hP,hbnd⟩ := hf.uniform
  refine ⟨b^5/g*P,by positivity,fun s hs => ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hx.ne').ae
    (hbnd ((b/g)*s) (by positivity))] with x hxx hpos
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure V) hb.ne').ae
    (hxx (mul_pos hx hpos))] with v hv
  change (1+2*energy g (b^2/g*x) (b • v)/b^2)^(p/2) * |f _ _ _| ≤ P at hv
  rw [mul_div_assoc,energy_scale hg hb] at hv
  unfold convertGas velocity
  rw [abs_mul,abs_of_pos hA,mul_left_comm,div_one]
  exact mul_le_mul_of_nonneg_left hv hA.le

theorem normalizer (hb : 0 < b) :
    (2*π*b^2)^(-(3:ℝ)/2) = (2*π)^(-(3:ℝ)/2) * (b^3)⁻¹ := by
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hb.le,
      show (↑(2:ℕ):ℝ)*(-(3:ℝ)/2) = -(↑(3:ℕ):ℝ) by norm_num,
      Real.rpow_neg hb.le,Real.rpow_natCast]

theorem target_scale (hg : 0 < g) (hb : 0 < b) (m x : ℝ) (v : V) :
    b^5/g * barometric m g (b^2) (energy g (b^2/g*x) (b • v)) =
      barometric m 1 1 (energy 1 x v) := by
  unfold barometric
  rw [normalizer hb,neg_div (b^2),energy_scale hg hb]
  simp only [mul_one,div_one]
  field_simp

theorem weighted_scale (hg : 0 < g) (hb : 0 < b) (f : Gas) (t m q x : ℝ) (v : V) :
    weightedError (convertGas g b f) 1 1 m (g*t/b) q x v =
      b^5/g * weightedError f g (b^2) m t q (b^2/g*x) (b • v) := by
  have hA : 0 < b^5/g := by positivity
  unfold weightedError convertGas velocity
  rw [time_eq hg hb,div_one,mul_div_assoc (2:ℝ) (energy g _ _) _,energy_scale hg hb,← target_scale hg hb,
    ← mul_sub,abs_mul,abs_of_pos hA,mul_left_comm]

end
end Column.WallDecay
