-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeUnits
public import Column.ShapePoint

@[expose] public section
namespace Column.ReturnUnits
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Column.Units Versions WallDecay Slab
variable {g b α p m q : ℝ} {f : Gas}

theorem expand_mass (hg : 0 < g) (hb : 0 < b) (D : State) :
    mass (expand g b D) = mass D := by
  have ha : 0 < b^2/g := by positivity
  have hA : 0 < b^5/g := by positivity
  let F := fun z => ENNReal.ofReal (D z)
  have he (z : Point) : ENNReal.ofReal (expand g b D z) =
      ENNReal.ofReal (b^5/g) * F (dilation ha hb z) :=
    ENNReal.ofReal_mul hA.le
  simp only [mass,he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_map_equiv F,
    dilation_measure ha hb,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul hA.le,
    show b^5/g * (b^2/g*b^3)⁻¹ = 1 by field_simp,ENNReal.ofReal_one,one_mul]

theorem mass_val {θ t : ℝ} (hf : Global f g θ α p) (ht : 0 ≤ t) :
    mass (val f t) = totalMass f t := by
  obtain ⟨F,hF,h⟩ := hf.borel
  have hh := h t ht
  have he : totalMass f t = totalMass F t := by
    unfold totalMass density
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (pointwise_ae hh)]
      with x hx h₁
    apply lintegral_congr_ae
    filter_upwards [h₁ hx] with v hv
    rw [hv]
  have he' : mass (val f t) = mass (val F t) :=
    lintegral_congr_ae (hh.symm.mono fun _ hv => congrArg ENNReal.ofReal hv)
  have hF' : Measurable (fun z => ENNReal.ofReal (val F t z)) :=
    ENNReal.measurable_ofReal.comp (solution_at hF t)
  rw [he',he,mass,space,lintegral_prod _ hF'.aemeasurable]
  rfl

theorem convert_mass (hb : 0 < b) (hf : Global f g (b^2) α p) (t : ℝ) (ht : 0 ≤ t) :
    totalMass (convertGas g b f) t = totalMass f (b/g*t) := by
  have hg := hf.gravity
  rw [← mass_val (global_scale hb hf) ht,← mass_val hf (show 0 ≤ b/g*t by positivity)]
  exact expand_mass hg hb (val f (b/g*t))

theorem convert_floor (hg : 0 < g) (hb : 0 < b) {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c*(1+2*energy g x v/b^2)^(-p/2) ≤ f 0 x v) :
    ∃ k : ℝ, 0 < k ∧ ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      k*(1+2*energy 1 x v/1)^(-p/2) ≤ convertGas g b f 0 x v := by
  have ha : 0 < b^2/g := by positivity
  have hA : 0 < b^5/g := by positivity
  refine ⟨b^5/g*c,by positivity,?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne').ae h]
    with x hx hx'
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure V) hb.ne').ae
    (hx (mul_pos ha hx'))] with v hv
  change c * (1+2*energy g (b^2/g*x) (b • v)/b^2)^(-p/2) ≤ f 0 _ _ at hv
  rw [mul_div_assoc,energy_scale hg hb] at hv
  rw [convertGas,velocity,mul_zero,div_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left hv hA.le

theorem convert_error (hg : 0 < g) (hb : 0 < b) (f : Gas) (m t : ℝ) :
    errorAt (convertGas g b f) m 1 1 (g*t/b) = expand g b (errorAt f m g (b^2) t) := by
  funext z
  simp only [errorAt,cloud,sub_zero,expand,convertGas,velocity,time_eq hg hb,
    mul_sub,target_scale hg hb]

theorem restore_normed (hg : 0 < g) (hb : 0 < b) (f : Gas) (m t : ℝ) :
    restore g b (normed (errorAt (convertGas g b f) m 1 1 (g*t/b))) =
      normed (errorAt f m g (b^2) t) := by
  rw [convert_error hg hb]
  have he (u : State) : normed (expand g b u) = expand g b (normed u) := by
    funext z
    rw [normed,expand_size hg hb]
    simp only [expand,normed,mul_div_assoc]
  rw [he,restore_expand hg hb]

end
end Column.ReturnUnits
