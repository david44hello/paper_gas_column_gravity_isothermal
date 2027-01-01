-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabFlight

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def spin (U : V ≃ₗᵢ[ℝ] V) (w : Direction) : Direction :=
  ⟨U w.val,by simp⟩

private theorem spin_cone_iff (U : V ≃ₗᵢ[ℝ] V) (s : Set Direction) (x : V) :
    (∃ w ∈ spin U ⁻¹' s, ∃ r ∈ Ioo (0 : ℝ) 1, r • w.val = x) ↔
    (∃ w ∈ s, ∃ r ∈ Ioo (0 : ℝ) 1, r • w.val = U x) := by
  constructor
  · rintro ⟨w, hw, r, hr, rfl⟩
    refine ⟨spin U w, hw, r, hr, ?_⟩
    change r • U w.val = U (r • w.val)
    rw [map_smul]
  · rintro ⟨w, hw, r, hr, he⟩
    refine ⟨spin U.symm w, ?_, r, hr, U.injective ?_⟩
    · change spin U (spin U.symm w) ∈ s
      have hi : spin U (spin U.symm w) = w := by
        apply Subtype.ext
        exact U.apply_symm_apply w.val
      rw [hi]
      exact hw
    · change U (r • U.symm w.val) = U x
      rw [map_smul, U.apply_symm_apply]
      exact he

open scoped Pointwise in
private theorem mem_cone_smul (R : Set ℝ) (s : Set Direction) (x : V) :
    x ∈ R • (Subtype.val '' s : Set V) ↔
    ∃ w ∈ s, ∃ r ∈ R, r • w.val = x := by
  constructor
  · rintro ⟨r, hr, v, ⟨w, hw, rfl⟩, he⟩
    exact ⟨w, hw, r, hr, he⟩
  · rintro ⟨w, hw, r, hr, he⟩
    exact ⟨r, hr, w.val, ⟨w, hw, rfl⟩, he⟩

private theorem volume_eq_of_preimage (U : V ≃ₗᵢ[ℝ] V) {A B : Set V}
    (h : A = U ⁻¹' B) : volume A = volume B := by
  have hp : MeasurePreserving U (volume : Measure V) volume :=
    U.measurePreserving
  have he : MeasurableEmbedding U :=
    U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [h, ← he.map_apply, hp.map_eq]

private theorem spin_toSphere (U : V ≃ₗᵢ[ℝ] V) (hU : Measurable (spin U))
    (s : Set Direction) (hs : MeasurableSet s) :
    (volume : Measure V).toSphere (spin U ⁻¹' s) =
      (volume : Measure V).toSphere s := by
  rw [Measure.toSphere_apply' _ (hU hs), Measure.toSphere_apply' _ hs]
  congr 1
  apply volume_eq_of_preimage U
  ext x
  rw [Set.mem_preimage,mem_cone_smul,mem_cone_smul]
  exact spin_cone_iff U s x

theorem spin_preserving (U : V ≃ₗᵢ[ℝ] V) :
    MeasurePreserving (spin U) angular angular := by
  have hU : Measurable (spin U) := by
    have hc : Continuous (spin U) := by
      unfold spin
      exact (U.continuous.comp continuous_subtypeVal).subtype_mk _
    exact hc.measurable
  refine ⟨hU, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hU hs]
  unfold angular
  rw [smul_apply, smul_apply, spin_toSphere U hU s hs]

end
end Column.Slab
