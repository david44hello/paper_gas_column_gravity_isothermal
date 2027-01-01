-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {M F G : V → ℝ} {v : V}

theorem collision_add (hF : FiniteTerms M F v) (hG : FiniteTerms M G v) :
    FiniteTerms M (F + G) v ∧
      collision M (F + G) v = collision M F v + collision M G v := by
  have hl : mixed M (F + G) v = mixed M F v + mixed M G v := by
    funext p
    simp only [mixed, Pi.add_apply]
    ring
  have hr : mixed (F + G) M v = mixed F M v + mixed G M v := by
    funext p
    simp only [mixed, Pi.add_apply]
    ring
  have hrate : (fun w : V => ‖v-w‖ * (F + G) w) =
      (fun w : V => ‖v-w‖ * F w) + (fun w : V => ‖v-w‖ * G w) := by
    funext w
    simp only [Pi.add_apply]
    ring
  constructor
  · constructor
    · rw [hl]
      exact hF.left.add hG.left
    · rw [hr]
      exact hF.right.add hG.right
    · rw [hrate]
      exact hF.rate.add hG.rate
  · have hfreq : frequency (F + G) v = frequency F v + frequency G v := by
      unfold frequency
      rw [hrate]
      exact integral_add' hF.rate hG.rate
    unfold collision
    rw [hl, hr, integral_add' hF.left hG.left,
      integral_add' hF.right hG.right, hfreq, Pi.add_apply]
    ring

theorem collision_scale (hF : FiniteTerms M F v) (k : ℝ) :
    FiniteTerms M (k • F) v ∧
      collision M (k • F) v = k * collision M F v := by
  have hl : mixed M (k • F) v = (fun p => k * mixed M F v p) := by
    funext p
    simp only [mixed, Pi.smul_apply, smul_eq_mul]
    ring
  have hr : mixed (k • F) M v = (fun p => k * mixed F M v p) := by
    funext p
    simp only [mixed, Pi.smul_apply, smul_eq_mul]
    ring
  have hrate : (fun w : V => ‖v-w‖ * (k • F) w) =
      (fun w : V => k * (‖v-w‖ * F w)) := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · constructor
    · rw [hl]
      exact hF.left.const_mul k
    · rw [hr]
      exact hF.right.const_mul k
    · rw [hrate]
      exact hF.rate.const_mul k
  · have hfreq : frequency (k • F) v = k * frequency F v := by
      unfold frequency
      rw [hrate, integral_const_mul]
    unfold collision
    rw [hl, hr, integral_const_mul, integral_const_mul, hfreq,
      Pi.smul_apply, smul_eq_mul]
    ring

end
end Column.Ancient
