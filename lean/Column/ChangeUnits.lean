-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ScaleFlights

@[expose] public section
namespace Column.Units
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Versions Stability

variable {T g b α p P : ℝ} {f F : Gas}

theorem units_map (hg : 0 < g) (hb : 0 < b) :
    QuasiMeasurePreserving (unitsMap g b) volume volume :=
  ((Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (div_pos hb hg).ne').prodMap
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (div_pos (sq_pos_of_pos hb) hg).ne')).prodMap
        (Measure.quasiMeasurePreserving_smul (volume : Measure V) hb.ne')

theorem space_map {a : ℝ} (ha : 0 < a) (hb : 0 < b) :
    QuasiMeasurePreserving (fun z : Point => (a*z.1,b • z.2)) space space :=
  ((Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne').restrict
    (show MapsTo (fun x : ℝ => a • x) (Ioi 0) (Ioi 0) from
      fun _ hx => mul_pos ha hx)).prodMap
        (Measure.quasiMeasurePreserving_smul (volume : Measure V) hb.ne')

theorem time_eq (hg : 0 < g) (hb : 0 < b) (t : ℝ) : (b/g)*(g*t/b) = t := by
  field_simp

theorem convert_eq (hg : 0 < g) (hb : 0 < b) {s t : ℝ} (he : (b/g)*s = t) :
    val (convertGas g b f) s =ᵐ[space] val (convertGas g b F) s ↔
    val f t =ᵐ[space] val F t := by
  have hx : 0 < b^2/g := by positivity
  have hA : b^5/g ≠ 0 := by positivity
  constructor
  · intro h
    filter_upwards [(space_map (inv_pos.mpr hx) (inv_pos.mpr hb)).ae h] with z hz
    simp only [val,convertGas,velocity,he,mul_inv_cancel_left₀ hx.ne',
      smul_inv_smul₀ hb.ne'] at hz
    exact mul_left_cancel₀ hA hz
  intro h
  filter_upwards [(space_map hx hb).ae h] with z hz
  simp only [val,convertGas,velocity,he]
  exact congrArg (fun x => b^5/g*x) hz

theorem energy_scale (hg : 0 < g) (hb : 0 < b) (x : ℝ) (v : V) :
    energy g (b^2/g*x) (b • v) / b^2 = energy 1 x v := by
  unfold energy
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
  field_simp


theorem convert_local (hg : 0 < g) (hb : 0 < b)
    (hf : PhysicalLocal T g (b^2) α p P f) :
    Local (g*T/b) α p (b^5/g*P) (convertGas g b f) := by
  have hA : 0 < b^5/g := by positivity
  have hx : 0 < b^2/g := by positivity
  refine ⟨⟨?_,?_,paths_scale hg hb hf.toFlow⟩,?_⟩
  · exact (aemeasurable_const (b := b^5/g)).mul
      (hf.measurable.comp_quasiMeasurePreserving (units_map hg hb))
  · filter_upwards [(units_map hg hb).ae hf.nonneg] with z hz
    exact mul_nonneg hA.le hz
  intro s hs
  have ht : (b/g)*s ∈ Icc 0 T :=
    ⟨mul_nonneg (div_pos hb hg).le hs.1,
     (mul_le_mul_of_nonneg_left hs.2 (div_pos hb hg).le).trans_eq (time_eq hg hb _)⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hx.ne').ae
    (hf.bound _ ht)] with x hxx hpos
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure V) hb.ne').ae
    (hxx (mul_pos hx hpos))] with v hv
  change (1+2*energy g (b^2/g*x) (b • v)/b^2)^(p/2) * f _ _ _ ≤ P at hv
  rw [mul_div_assoc,energy_scale hg hb] at hv
  unfold convertGas velocity
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv hA.le

end
end Column.Units
