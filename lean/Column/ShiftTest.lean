-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabFlight

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def tent (a : ℝ) (x : Site) : ℝ :=
  max 0 (1/2-a-|x.1.val-1/2-a*x.2.val 0|)

theorem tent_cont (a : ℝ) : Continuous (tent a) := by
  unfold tent
  fun_prop

theorem tent_peak {a : ℝ} (_ha : 0 ≤ a) (ha' : a < 1/2) :
    (∀ x, tent a x ≤ 1/2-a) ∧ ∃ x, tent a x = 1/2-a := by
  have hw : 0 ≤ 1/2-a := sub_nonneg.mpr ha'.le
  constructor
  · intro x
    unfold tent
    exact max_le hw (sub_le_self _ (abs_nonneg _))
  · let w : Direction := ⟨!₂[0,1,0], by
      rw [Metric.mem_sphere, dist_zero_right]
      have h := Falling.realV_sq (!₂[0,1,0] : V)
      change ‖(!₂[0,1,0] : V)‖^2 = (0:ℝ)^2+1^2+0^2 at h
      nlinarith [norm_nonneg (!₂[0,1,0] : V)]⟩
    refine ⟨(⟨1/2, by norm_num, by norm_num⟩, w), ?_⟩
    change max 0 (1/2-a-|(1:ℝ)/2-1/2-a*0|) = 1/2-a
    rw [mul_zero, sub_self, sub_zero, abs_zero, sub_zero, max_eq_right hw]

theorem tent_support {A W : ℝ} (hA : 0 ≤ A) (hW : 2*A < W) (y : ℝ) :
    ∃ p : ℝ, ∀ z : ℝ, |z| ≤ A →
      (1-A/(W-A))*max 0 (W-|y|)+p*z ≤ max 0 (W-|y+z|) := by
  have hD : 0 < W-A := by linarith
  have hd : 0 ≤ A/(W-A) := div_nonneg hA hD.le
  rcases le_total W |y| with hout | hin
  · refine ⟨0, ?_⟩
    intro z hz
    rw [max_eq_left (sub_nonpos.mpr hout), mul_zero, zero_mul, add_zero]
    exact le_max_left _ _
  · rw [max_eq_right (sub_nonneg.mpr hin)]
    have hweak : (1-A/(W-A))*(W-|y|) ≤ W-|y| :=
      mul_le_of_le_one_left (sub_nonneg.mpr hin) (sub_le_self _ hd)
    rcases le_total |y| A with hy | hy
    · refine ⟨0, ?_⟩
      intro z hz
      have hcost : A ≤ A/(W-A)*(W-|y|) := by
        calc
          A = A/(W-A)*(W-A) := (div_mul_cancel₀ _ hD.ne').symm
          _ ≤ A/(W-A)*(W-|y|) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_left hy W) hd
      refine le_trans ?_ (le_max_right _ _)
      rw [sub_mul, one_mul, zero_mul, add_zero]
      linarith [abs_add_le y z]
    · rcases le_total 0 y with hpos | hneg
      · rw [abs_of_nonneg hpos] at hy hweak ⊢
        refine ⟨-1, ?_⟩
        intro z hz
        have hyz : 0 ≤ y+z := by
          linarith [(abs_le.mp hz).1]
        rw [abs_of_nonneg hyz]
        refine le_trans ?_ (le_max_right _ _)
        linarith
      · rw [abs_of_nonpos hneg] at hy hweak ⊢
        refine ⟨1, ?_⟩
        intro z hz
        have hyz : y+z ≤ 0 := by
          linarith [(abs_le.mp hz).2]
        rw [abs_of_nonpos hyz]
        refine le_trans ?_ (le_max_right _ _)
        linarith

end
end Column.Slab
