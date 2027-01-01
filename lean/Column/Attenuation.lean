-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Traversal
public import Column.Slices

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p S a y z d l r : ℝ}

def SliceOK (f : Gas) (g p S a d : ℝ) : Prop :=
  ∀ᵐ u : ℝ, GoodSlice f g p S ((d+u)/g) (height g a u)

/-- A single constant bounds the loss integral on every subflight of a
regular fast trajectory whose horizontal speed is at most a. -/
theorem integrated_loss (hf : BoundedSolution f g θ α p S) (ha : 1 ≤ a)
    (hh : y^2+z^2 ≤ a^2) (hs : SliceOK f g p S a d)
    (hF : Flight f g a y z d) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 2*a)
    (ht : 0 ≤ d+l) :
    (∫ u in l..r, loss f g a y z d u) ≤ charge p S := by
  have hpos : 0 < a := by linarith
  have hg := hf.gravity
  have hC := lossConstant_nonneg (p := p) hf.size.le
  have hc : Continuous (both p a) := by
    have := prof_cont p
    unfold both
    fun_prop
  let C := lossConstant p S * a
  have hc' : 0 ≤ C := mul_nonneg hC hpos.le
  calc
    _ ≤ ∫ u in l..r, C * both p a u := by
      apply intervalIntegral.integral_mono_ae_restrict hlr (hF l r hl hlr hr ht).1
        ((continuous_const.mul hc).intervalIntegrable _ _)
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [hs, show ∀ᵐ u : ℝ, u ≠ 0 by simp [ae_iff],
        show ∀ᵐ u : ℝ, u ≠ 2*a by simp [ae_iff]] with u hu h₁ h₂ hu'
      have hi : u ∈ Icc 0 (2*a) := ⟨hl.trans hu'.1, hu'.2.trans hr⟩
      have hx : 0 < height g a u := div_pos
        (mul_pos (lt_of_le_of_ne hi.1 (Ne.symm h₁)) (sub_pos.mpr (lt_of_le_of_ne hi.2 h₂)))
        (by positivity)
      have env := hu (div_nonneg (by linarith [hu'.1]) hg.le) hx
      exact (frequency_le hf.power hf.size ha
        (show 1 ≤ 1+2*g*height g a u by nlinarith [mul_pos hg hx])
        (hf.nonneg _ _) env (vel_bound hpos.le hh hi)).trans
        (mul_le_mul_of_nonneg_left (height_bound hg hf.power hi) hc')
    _ ≤ ∫ u in (0:ℝ)..2*a, C * both p a u := by
      apply intervalIntegral.integral_mono_interval hl hlr hr _
        ((continuous_const.mul hc).intervalIntegrable _ _)
      exact Eventually.of_forall fun _ => mul_nonneg hc'
        (add_nonneg (prof_nonneg _ _) (prof_nonneg _ _))
    _ ≤ C * (2 * (a⁻¹ * ∫ s in Ioi (0:ℝ), profile p s)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (both_le hf.power ha) hc'
    _ = _ := by unfold C charge; field_simp

theorem gain_nonneg {k : V → ℝ} (hk : ∀ v, 0 ≤ k v) (v : V) : 0 ≤ gain k v := by
  exact integral_nonneg fun w => integral_nonneg fun _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (hk _)) (hk _)

theorem survive_segment (hf : BoundedSolution f g θ α p S) (ha : 1 ≤ a)
    (hh : y^2+z^2 ≤ a^2) (hs : SliceOK f g p S a d)
    (hF : Flight f g a y z d) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 2*a)
    (ht : 0 ≤ d+l) :
    exp (-charge p S / g) * traceVal f g a y z d l ≤ traceVal f g a y z d r := by
  have hg := hf.gravity
  rw [(hF l r hl hlr hr ht).2]
  apply le_add_of_le_of_nonneg
  · apply mul_le_mul_of_nonneg_right _ (hf.nonneg _ _ _)
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (neg_le_neg (integrated_loss hf ha hh hs hF hl hlr hr ht)) hg.le
  · apply div_nonneg _ hg.le
    exact intervalIntegral.integral_nonneg hlr fun _ _ =>
      mul_nonneg (exp_pos _).le (gain_nonneg (hf.nonneg _ _) _)

theorem survive_wall (hf : BoundedSolution f g θ α p S)
    (hW : Wall f g θ α a y z d) (hd : 0 < d) :
    (1-α) * traceVal f g a y z (d-2*a) (2*a) ≤ traceVal f g a y z d 0 := by
  rw [hW hd]
  apply le_add_of_nonneg_right
  apply mul_nonneg hf.accommodation.1.le
  unfold outgoing
  exact mul_nonneg (by positivity) (integral_nonneg fun w =>
    mul_nonneg (abs_nonneg _) (hf.nonneg _ _ _))

end
end Column
