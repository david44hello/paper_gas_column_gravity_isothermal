-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Spatial

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem collision_zero {k : V → ℝ} {p P x : ℝ}
    (hk : Fiber k p P x) (hp : 6 < p) (hx : 0 < x) :
    Integrable (Q k) ∧ (∫ v, Q k v) = 0 ∧
      (∫ v, ‖Q k v‖) ≤ 2 * uqM p P * ∫ v, (1+‖v‖)*k v := by
  have hc := (hk.cubic hp hx).1
  have htest : ∀ v : Vec3, |(1 : ℝ)| ≤ 1 * (1 + ‖v‖)^2 := by
    intro v
    rw [abs_one, one_mul]
    exact (uq_one v).trans (uq_A_le v)
  obtain ⟨hi, _, heq⟩ := uq_weak_single (a := fun _ => 1) (B := 1)
    hk.meas hk.pos hc measurable_const zero_le_one htest
  have hQ : Integrable (Q k) := by
    simpa only [one_mul] using hi
  have hpair : uqPair (fun _ => 1) k = fun _ => 0 := by
    funext q
    unfold uqPair
    ring
  have hzero : (∫ v, Q k v) = 0 := by
    rw [hpair, integral_zero] at heq
    simpa only [one_mul] using heq
  have hm : Integrable (fun v : V => (1+‖v‖)*k v) := by
    have hmeas : Measurable (fun v : V => (1+‖v‖)*k v) :=
      (measurable_const.add measurable_id.norm).mul hk.meas
    refine hc.mono' hmeas.aestronglyMeasurable (Eventually.of_forall ?_)
    intro v
    have hv : 0 ≤ (1+‖v‖)*k v :=
      mul_nonneg (by positivity) (hk.pos v)
    rw [Real.norm_eq_abs, abs_of_nonneg hv]
    unfold cube
    apply mul_le_mul_of_nonneg_right _ (hk.pos v)
    calc
      1 + ‖v‖ = 1 * (1 + ‖v‖) := (one_mul _).symm
      _ ≤ (1 + ‖v‖)^2 * (1 + ‖v‖) :=
        mul_le_mul_of_nonneg_right ((uq_one v).trans (uq_A_le v)) (by positivity)
      _ = (1 + ‖v‖)^3 := by ring
  have hbound : ∀ v : V,
      ‖Q k v‖ ≤ Q k v + 2 * uqM p P * ((1+‖v‖)*k v) := by
    intro v
    have hg := gain_nonneg hk.pos v
    have hf : frequency k v ≤ (1+‖v‖)*uqM p P :=
      frequency_control hp hk.meas hk.pos (hk.bracket hp hx) v
    have hl : frequency k v * k v ≤ uqM p P * ((1+‖v‖)*k v) := by
      calc
        frequency k v * k v ≤ ((1+‖v‖)*uqM p P) * k v :=
          mul_le_mul_of_nonneg_right hf (hk.pos v)
        _ = uqM p P * ((1+‖v‖)*k v) := by ring
    have hn : 0 ≤ uqM p P * ((1+‖v‖)*k v) :=
      mul_nonneg (uqM_nonneg p P) (mul_nonneg (by positivity) (hk.pos v))
    rw [Real.norm_eq_abs, Q_eq, mul_assoc 2 (uqM p P)]
    exact abs_le.mpr ⟨by linarith only [hg, hl], by linarith only [hn]⟩
  have hs : Integrable (fun v : V => 2 * uqM p P * ((1+‖v‖)*k v)) :=
    hm.const_mul (2 * uqM p P)
  refine ⟨hQ, hzero, ?_⟩
  calc
    (∫ v, ‖Q k v‖) ≤ ∫ v, Q k v + 2 * uqM p P * ((1+‖v‖)*k v) :=
      integral_mono hQ.norm (hQ.add hs) hbound
    _ = 2 * uqM p P * ∫ v, (1+‖v‖)*k v := by
      rw [integral_add hQ hs, hzero, zero_add, integral_const_mul]

end
end Column.Ancient
