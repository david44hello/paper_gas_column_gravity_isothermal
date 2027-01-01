-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.GlobalScale
public import Column.ShapePower

@[expose] public section
namespace Column.ReturnUnits
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape

def restore (g b : ℝ) (D : State) : State :=
  fun z => (b^5/g)⁻¹ * D ((b^2/g)⁻¹*z.1,b⁻¹ • z.2)

variable {g b a : ℝ}

def dilation (ha : 0 < a) (hb : 0 < b) : Point ≃ᵐ Point where
  toFun z := (a*z.1,b • z.2)
  invFun z := (a⁻¹*z.1,b⁻¹ • z.2)
  left_inv z := by simp only [inv_mul_cancel_left₀ ha.ne',inv_smul_smul₀ hb.ne']
  right_inv z := by simp only [mul_inv_cancel_left₀ ha.ne',smul_inv_smul₀ hb.ne']
  measurable_toFun := by
    change Measurable (fun z : Point => (a*z.1,b • z.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Point => (a⁻¹*z.1,b⁻¹ • z.2))
    fun_prop

theorem height_measure (ha : 0 < a) :
    Measure.map (fun x : ℝ => a • x) (volume.restrict (Ioi (0:ℝ))) =
      ENNReal.ofReal a⁻¹ • volume.restrict (Ioi (0:ℝ)) := by
  have he : (fun x : ℝ => a • x) ⁻¹' Ioi (0:ℝ) = Ioi (0:ℝ) := by
    ext x
    simp only [mem_preimage,mem_Ioi,smul_eq_mul,mul_pos_iff_of_pos_left ha]
  have hm := Measure.restrict_map (f := fun x : ℝ => a • x) (μ := volume)
    (by fun_prop) (measurableSet_Ioi (a := (0:ℝ)))
  rw [he,Measure.map_addHaar_smul volume ha.ne',Measure.restrict_smul] at hm
  simpa only [Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr ha)] using hm.symm

theorem dilation_measure (ha : 0 < a) (hb : 0 < b) :
    Measure.map (dilation ha hb) space = ENNReal.ofReal (a*b^3)⁻¹ • space := by
  change Measure.map (Prod.map (fun x : ℝ => a • x) (fun v : V => b • v))
    ((volume.restrict (Ioi (0:ℝ))).prod volume) = _
  have hdim : Module.finrank ℝ V = 3 := by simp [V]
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),height_measure ha,
    Measure.map_addHaar_smul volume hb.ne',hdim,abs_of_pos (by positivity),
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul (by positivity),mul_inv]
  rfl

theorem expand_integral (hg : 0 < g) (hb : 0 < b) (D : State) :
    (∫ z, expand g b D z ∂space) = ∫ z, D z ∂space := by
  have ha : 0 < b^2/g := by positivity
  change (∫ z, b^5/g * D (dilation ha hb z) ∂space) = _
  rw [integral_const_mul,← integral_map_equiv (dilation ha hb) D,
    dilation_measure ha hb,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  field_simp

theorem expand_size (hg : 0 < g) (hb : 0 < b) (D : State) :
    size (expand g b D) = size D := by
  have he := expand_integral hg hb (fun z => |D z|)
  unfold size expand
  simp only [abs_mul,abs_of_pos (by positivity : 0 < b^5/g)]
  exact he

theorem expand_restore (hg : 0 < g) (hb : 0 < b) (D : State) :
    expand g b (restore g b D) = D := by
  have ha : 0 < b^2/g := by positivity
  have hc : 0 < b^5/g := by positivity
  funext z
  simp only [expand,restore,inv_mul_cancel_left₀ ha.ne',inv_smul_smul₀ hb.ne',
    mul_inv_cancel_left₀ hc.ne',Prod.mk.eta]

theorem restore_expand (hg : 0 < g) (hb : 0 < b) (D : State) :
    restore g b (expand g b D) = D := by
  have ha : 0 < b^2/g := by positivity
  have hc : 0 < b^5/g := by positivity
  funext z
  simp only [expand,restore,mul_inv_cancel_left₀ ha.ne',smul_inv_smul₀ hb.ne',
    inv_mul_cancel_left₀ hc.ne',Prod.mk.eta]

theorem restore_size (hg : 0 < g) (hb : 0 < b) (D : State) :
    size (restore g b D) = size D := by
  rw [← expand_size hg hb (restore g b D),expand_restore hg hb]

theorem restore_sub (g b : ℝ) (D E : State) :
    restore g b (D-E) = restore g b D - restore g b E := by
  funext z
  simp only [restore,Pi.sub_apply,mul_sub]

end
end Column.ReturnUnits
