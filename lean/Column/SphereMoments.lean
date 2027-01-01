-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.JumpMean
public import Column.ConeSymmetry
public import Column.ConeDisk
public import Column.ConeShape
public import Column.FlightMeas
public import Column.ProjectedPower
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open scoped RealInnerProductSpace

theorem spin_integral (U : V ≃ₗᵢ[ℝ] V) {f : Direction → ℝ} (hf : Integrable f angular) :
    (∫ w, f (spin U w) ∂angular) = ∫ w, f w ∂angular := by
  have hp := spin_preserving U
  have h : AEStronglyMeasurable f (Measure.map (spin U) angular) := by
    rw [hp.map_eq]
    exact hf.aestronglyMeasurable
  rw [← integral_map hp.measurable.aemeasurable h,hp.map_eq]

theorem spin_about (v w : Direction) :
    let U := (ℝ ∙ v.val).reflection
    inner ℝ v.val (spin U w).val = inner ℝ v.val w.val ∧
      (spin U w).val 0 = 2 * inner ℝ v.val w.val * v.val 0 - w.val 0 := by
  intro U
  constructor
  · have h : U v.val = v.val :=
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
    exact (congrArg (fun y => inner ℝ y (U w.val)) h).symm.trans (U.inner_map_map _ _)
  · change (U w.val) 0 = _
    unfold U
    rw [Submodule.reflection_singleton_apply]
    simp [two_smul,two_mul,add_mul]

theorem scattering_raise (q : ℝ) (v w : Direction) :
    scattering q v w * inner ℝ v.val w.val = scattering (q+1) v w := by
  simp only [scattering]
  split
  next h =>
    rw [show q+1-3=q-3+1 by ring, Real.rpow_add h, Real.rpow_one, mul_assoc]
  next => exact zero_mul _

end
end Column.Slab
