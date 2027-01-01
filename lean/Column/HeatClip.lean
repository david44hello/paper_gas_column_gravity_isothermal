-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalData
public import Column.CollisionNull

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

private lemma clip_Q_congr {j k : V → ℝ} (hj : Measurable j) (hk : Measurable k)
    (he : j =ᵐ[volume] k) : Q j =ᵐ[volume] Q k := by
  have hpost := Versions.collision_null (K := {v : V | j v = k v})
    (measurableSet_eq_fun hj hk) he
  filter_upwards [he, hpost] with v hv hvw
  have hf : frequency j v = frequency k v := by
    unfold frequency
    apply integral_congr_ae
    filter_upwards [he] with w hw
    rw [hw]
  have hg : gain j v = gain k v := by
    unfold gain
    apply integral_congr_ae
    filter_upwards [hvw] with w hw
    apply integral_congr_ae
    filter_upwards [hw] with σ hσ
    refine congrArg₂ (fun a b : ℝ => ‖v-w‖ * a * b) ?_ ?_
    · exact hσ.1
    · exact hσ.2
  rw [Q_eq,Q_eq,hg,hf,hv]

theorem clipped_fiber {k : V → ℝ} {p P x : ℝ} (hk : Fiber k p P x) (hp : 6 < p) (hx : 0 < x)
    (hP : 0 ≤ P) :
    ∃ j : V → ℝ, Fiber j p P x ∧ (∀ v, j v ≤ P) ∧ j =ᵐ[volume] k ∧ Q j =ᵐ[volume] Q k := by
  obtain ⟨hm, hn, hb⟩ := hk
  let j : V → ℝ := fun v => min (k v) P
  have hkm : Measurable k := by assumption
  have hjm : Measurable j := hkm.min measurable_const
  have hle : ∀ᵐ v : V, k v ≤ P := by
    filter_upwards [hb] with v hv
    rcases le_total (k v) 0 with hy | hy
    · exact hy.trans hP
    refine le_trans ?_ hv
    exact le_mul_of_one_le_left hy (Real.one_le_rpow (by linarith [sq_nonneg ‖v‖]) (by linarith))
  have he : j =ᵐ[volume] k := by
    filter_upwards [hle] with v hv
    exact min_eq_left hv
  refine ⟨j, ?_, fun v => min_le_right _ _, he, clip_Q_congr hjm hkm he⟩
  refine ⟨hjm,fun v => le_min (hn v) hP,?_⟩
  filter_upwards [he,hb] with v hv hvb
  rwa [hv]

end
end Column.HTheorem
