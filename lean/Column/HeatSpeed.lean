-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

theorem heat_frequency_le {k : V → ℝ}
    (hn : ∀ v, 0 ≤ k v) (hi : Integrable (first k)) (v : V) :
    frequency k v ≤ (1+‖v‖) * ∫ w, first k w := by
  unfold frequency
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul (1+‖v‖)) ?_
  · filter_upwards with w
    exact mul_nonneg (norm_nonneg _) (hn w)
  · filter_upwards with w
    change ‖v-w‖ * k w ≤ (1+‖v‖) * ((1+‖w‖) * k w)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hn w)
    linarith [norm_sub_le v w, mul_nonneg (norm_nonneg v) (norm_nonneg w)]

private lemma heat_abs_net_le {k : V → ℝ}
    (hn : ∀ v, 0 ≤ k v) (hi : Integrable (first k)) (v : V) :
    |Q k v| ≤ Q k v + 2 * (∫ w, first k w) * first k v := by
  have hf (w : V) : 0 ≤ first k w := by
    unfold first
    exact mul_nonneg (by positivity) (hn w)
  have hI : 0 ≤ ∫ w, first k w := integral_nonneg hf
  have hl : frequency k v * k v ≤ (∫ w, first k w) * first k v := by
    calc
      frequency k v * k v ≤ ((1+‖v‖) * ∫ w, first k w) * k v :=
        mul_le_mul_of_nonneg_right (heat_frequency_le hn hi v) (hn v)
      _ = (∫ w, first k w) * first k v := by
        unfold first
        ring
  have hq : 0 ≤ Q k v + (∫ w, first k w) * first k v := by
    rw [Q_eq]
    linarith only [gain_nonneg hn v, hl]
  have hpos := mul_nonneg hI (hf v)
  apply abs_le.mpr
  constructor <;> linarith only [hq, hpos]

private lemma heat_weighted_zero {k : V → ℝ} {p P x : ℝ}
    (hk : Fiber k p P x) (hp : 6 < p) (hx : 0 < x) :
    Integrable (fun v => pointWeight x v * Q k v) ∧
      (∫ v, pointWeight x v * Q k v) = 0 := by
  have hc := (hk.cubic hp hx).1
  obtain ⟨hi,he⟩ := energy_weak hk.meas hk.pos hc
  have hm := collision_zero hk hp hx
  have hfun : (fun v => pointWeight x v * Q k v) =
      (fun v => uqA v * Q k v + x * Q k v) := by
    funext v
    unfold pointWeight uqA
    ring
  rw [hfun]
  refine ⟨hi.add (hm.1.const_mul x), ?_⟩
  rw [integral_add hi (hm.1.const_mul x), integral_const_mul x,
    hm.2.1, mul_zero, add_zero]
  exact he

theorem weighted_net {k : V → ℝ} {p P x : ℝ} (hk : Fiber k p P x)
    (hp : 6 < p) (hx : 0 < x) (hi : Integrable (first k))
    (hw : Integrable (fun v => pointWeight x v * first k v))
    (hb : (∫ v, pointWeight x v * first k v) ≤ uqM p P * 2) :
    Integrable (fun v => pointWeight x v * |Q k v|) ∧
      (∫ v, pointWeight x v * |Q k v|) ≤ 4*uqM p P * ∫ v, first k v := by
  have hn := hk.pos
  have hpos (v : V) : 0 ≤ pointWeight x v := by
    unfold pointWeight
    positivity
  have hI : 0 ≤ ∫ v, first k v := by
    apply integral_nonneg
    intro v
    unfold first
    exact mul_nonneg (by positivity) (hn v)
  obtain ⟨hq, hz⟩ := heat_weighted_zero hk hp hx
  have ha : Integrable (fun v => pointWeight x v * |Q k v|) := by
    refine hq.abs.congr ?_
    filter_upwards with v
    change |pointWeight x v * Q k v| = pointWeight x v * |Q k v|
    rw [abs_mul, abs_of_nonneg (hpos v)]
  refine ⟨ha, ?_⟩
  calc
    (∫ v, pointWeight x v * |Q k v|) ≤
        ∫ v, pointWeight x v * Q k v +
          (2 * (∫ w, first k w)) * (pointWeight x v * first k v) := by
      refine integral_mono ha
        (hq.add (hw.const_mul (2 * (∫ w, first k w)))) ?_
      intro v
      change pointWeight x v * |Q k v| ≤
        pointWeight x v * Q k v +
          (2 * (∫ w, first k w)) * (pointWeight x v * first k v)
      calc
        pointWeight x v * |Q k v| ≤
            pointWeight x v * (Q k v + 2 * (∫ w, first k w) * first k v) :=
          mul_le_mul_of_nonneg_left (heat_abs_net_le hn hi v) (hpos v)
        _ = _ := by ring
    _ = (2 * (∫ w, first k w)) * (∫ v, pointWeight x v * first k v) := by
      rw [integral_add hq (hw.const_mul (2 * (∫ w, first k w))),
        hz, zero_add, integral_const_mul]
    _ ≤ (2 * (∫ w, first k w)) * (uqM p P * 2) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) hI)
    _ = 4*uqM p P * ∫ v, first k v := by ring

end
end Column.HTheorem
