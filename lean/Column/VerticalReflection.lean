-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabOperator
public import Column.GrazingFive

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open scoped RealInnerProductSpace

def vertical : V := EuclideanSpace.single (0 : Fin 3) (1:ℝ)

def flipVertical : V ≃ₗᵢ[ℝ] V := (ℝ ∙ vertical)ᗮ.reflection

theorem flip_form (u : V) : flipVertical u = u - (2*u 0) • vertical := by
  unfold flipVertical
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  have he : ‖vertical‖ = 1 := by simp [vertical,EuclideanSpace.single]
  have hi : inner ℝ vertical u = u 0 := by simp [vertical,EuclideanSpace.inner_single_left]
  simp [he,hi,two_smul,two_mul,add_smul]

theorem flip_spin : spin flipVertical = reflected := by
  funext w
  ext i
  change (flipVertical w.val) i = _
  rw [flip_form]
  fin_cases i
  · change w.val 0-2*w.val 0*vertical 0 = -w.val 0
    simp [vertical,EuclideanSpace.single]
    ring
  · change w.val 1-2*w.val 0*vertical 1 = w.val 1
    simp [vertical,EuclideanSpace.single]
  · change w.val 2-2*w.val 0*vertical 2 = w.val 2
    simp [vertical,EuclideanSpace.single]

@[simp] theorem reflected_vertical (w : Direction) :
    (reflected w).val 0 = -w.val 0 := rfl

@[simp] theorem reflected_twice (w : Direction) : reflected (reflected w) = w := by
  ext i
  fin_cases i
  · exact neg_neg _
  · rfl
  · rfl

theorem reflected_mp : MeasurePreserving reflected angular angular :=
  flip_spin ▸ spin_preserving flipVertical

theorem integral_reflected {f : Direction → ℝ} (hf : Integrable f angular) :
    (∫ w, f (reflected w) ∂angular) = ∫ w, f w ∂angular := by
  rw [← flip_spin]
  exact spin_integral flipVertical hf

theorem dot_flip (v w : Direction) :
    inner ℝ v.val (reflected w).val = inner ℝ v.val w.val - 2*v.val 0*w.val 0 := by
  rw [← flip_spin]
  change inner ℝ v.val (flipVertical w.val) = _
  rw [flip_form,inner_sub_right,real_inner_smul_right]
  simp [vertical,EuclideanSpace.inner_single_right]
  ring

theorem scattering_symm (q : ℝ) (v w : Direction) :
    scattering q v w = scattering q w v := by
  simp only [scattering,real_inner_comm w.val v.val]

theorem scattering_flip (q : ℝ) (v w : Direction) :
    scattering q (reflected v) w = scattering q v (reflected w) := by
  rw [scattering_symm]
  have he : inner ℝ w.val (reflected v).val = inner ℝ v.val (reflected w).val := by
    rw [dot_flip,dot_flip,real_inner_comm w.val v.val]
    ring
  simp only [scattering,he]

def oddKernel (q : ℝ) (v w : Direction) :=
  (scattering q v w - scattering q (reflected v) w)/2

theorem odd_symm (q : ℝ) (v w : Direction) :
    oddKernel q v w = oddKernel q w v := by
  rw [oddKernel,oddKernel,scattering_symm q v w,scattering_flip q v w,scattering_symm q v]

theorem odd_sign {q : ℝ} (hq : 5 ≤ q) (v w : Direction) :
    0 ≤ oddKernel q v w * (v.val 0 * w.val 0) := by
  let k := fun t : ℝ => if 0 < t then 8*t^(q-3) else 0
  have hk : Monotone k := by
    intro s t hst
    by_cases hs : 0 < s
    · simp only [k,ite_eq_left hs,ite_eq_left (hs.trans_le hst)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hst (by linarith)) (by norm_num)
    simp only [k,ite_eq_right hs]
    split
    · positivity
    · exact le_rfl
  rw [oddKernel,scattering_flip]
  change 0 ≤ ((k _ - k _)/2)*(v.val 0*w.val 0)
  rw [dot_flip]
  rcases le_total 0 (v.val 0*w.val 0) with h|h
  · exact mul_nonneg (div_nonneg (sub_nonneg.mpr (hk (by linarith))) (by norm_num)) h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hk (by linarith))) (by norm_num)) h

end
end Column.Slab
