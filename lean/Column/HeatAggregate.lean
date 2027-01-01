-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatCollision
public import Column.HeatSpeed

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Keep the bound used for integration separate from the much smaller
one-sided bound used in the entropy inequality. -/
theorem aggregate {F : X × Y → ℝ} {M : X → ℝ} {A B : ℝ}
    (hf : Measurable F) (hi : Integrable M μ)
    (h : ∀ᵐ x ∂μ, Integrable (fun y => F (x,y)) ν ∧
        (∫ y, ‖F (x,y)‖ ∂ν) ≤ A*M x ∧ (∫ y, F (x,y) ∂ν) ≤ B*M x) :
    Integrable F (μ.prod ν) ∧
      (∫ z, ‖F z‖ ∂μ.prod ν) ≤ A*(∫ x, M x ∂μ) ∧
      (∫ z, F z ∂μ.prod ν) ≤ B*(∫ x, M x ∂μ) := by
  have hn : Integrable (fun x => ∫ y, ‖F (x,y)‖ ∂ν) μ := by
    refine (hi.const_mul A).mono' hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hx.2.1
  have hF := (integrable_prod_iff hf.aestronglyMeasurable).mpr
    ⟨h.mono (fun _ hx => hx.1),hn⟩
  refine ⟨hF,?_,?_⟩
  · rw [integral_prod _ hF.norm,← integral_const_mul]
    exact integral_mono_ae hn (hi.const_mul _) (h.mono fun _ hx => hx.2.1)
  · rw [integral_prod _ hF,← integral_const_mul]
    exact integral_mono_ae hF.integral_prod_left (hi.const_mul _) (h.mono fun _ hx => hx.2.2)

variable {δ x p P D : ℝ} {k : V → ℝ}

theorem net_log_bound (hk : Fiber k p P x) (hp : 6 < p) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hP : 0 ≤ P) (hx : 0 < x) (hi : Integrable (first k))
    (hw : Integrable (fun v => pointWeight x v * first k v))
    (hb : (∫ v, pointWeight x v * first k v) ≤ uqM p P * 2) :
    Integrable (fun v => testLog δ x k v * Q k v) ∧
    (∫ v, ‖testLog δ x k v * Q k v‖) ≤
      dom P δ * (4*uqM p P) * ∫ v, first k v := by
  obtain ⟨hI,hW⟩ := weighted_net hk hp hx hi hw hb
  have hq : Measurable (Q k) :=
    production_meas (k := fun _ : V => k) (hk.meas.comp measurable_snd) measurable_id
  have hh : ∀ᵐ v : V, ‖testLog δ x k v * Q k v‖ ≤ dom P δ * (pointWeight x v * |Q k v|) := by
    filter_upwards [hk.bound] with v hv
    have hkv : k v ≤ P :=
      (le_mul_of_one_le_left (hk.pos v)
        (Real.one_le_rpow (by linarith [sq_nonneg ‖v‖]) (by linarith))).trans hv
    rw [Real.norm_eq_abs,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (log_weight hd hP hx (hk.pos v) hkv) (abs_nonneg _)
  have hf := (hI.const_mul _).mono' ((testLog_meas δ x hk.meas).mul hq).aestronglyMeasurable hh
  refine ⟨hf,(integral_mono_ae hf.norm (hI.const_mul _) hh).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hW (by unfold dom; positivity)

end
end Column.HTheorem
