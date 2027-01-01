-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Exhaustion

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

private lemma clip_energy_meas :
    Measurable (fun p : ℝ × Point => energy 1 p.2.1 p.2.2) := by
  exact (E_meas 1).comp measurable_snd

private lemma clipped_field_meas (b : ℝ) {F : ℝ → Point → ℝ}
    (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (clippedField b F)) := by
  change Measurable (fun p : ℝ × Point =>
    if energy 1 p.2.1 p.2.2 ≤ b then Function.uncurry F p else 0)
  exact Measurable.ite (measurableSet_le clip_energy_meas measurable_const)
    hm measurable_const

private lemma clipped_edge_int {T : ℝ} {F : ℝ → Point → ℝ}
    {u : Ray → ℝ} (b : ℝ)
    (h : Integrable (edge F u) ((times T).prod rays)) :
    Integrable (edge (clippedField b F) u) ((times T).prod rays) := by
  let S : ℝ × Ray → ℝ := fun p => shell p.2.1 p.2.2.1 p.2.2.2
  have hS : Measurable S := by
    unfold S shell
    fun_prop
  have heq : edge (clippedField b F) u = clipReal b S (edge F u) := by
    funext p
    rcases p with ⟨t, q⟩
    by_cases hs : shell q.1 q.2.1 q.2.2 ≤ b <;>
      simp [edge, clipReal, S, along_clip, hs]
  rw [heq]
  exact clip_integrable hS h b

private lemma clipped_source_int {T : ℝ} {R : ℝ → Point → ℝ}
    (b : ℝ) (hi : Integrable (Function.uncurry R) ((times T).prod space)) :
    Integrable (Function.uncurry (clippedField b R)) ((times T).prod space) := by
  exact clip_integrable clip_energy_meas hi b

private lemma clipped_increment {T : ℝ} {F R : ℝ → Point → ℝ} (b : ℝ)
    (hp : ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
      ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → 0 ≤ d+l → d+r ≤ T →
      along (F (d+r)) (a,y,z) r - along (F (d+l)) (a,y,z) l =
        ∫ u in l..r, along (R (d+u)) (a,y,z) u) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
      ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → 0 ≤ d+l → d+r ≤ T →
      along (clippedField b F (d+r)) (a,y,z) r -
        along (clippedField b F (d+l)) (a,y,z) l =
        ∫ u in l..r, along (clippedField b R (d+u)) (a,y,z) u := by
  filter_upwards [hp] with a ha
  intro ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd
  intro l r hl hlr hr hdl hdr
  by_cases hs : shell a y z ≤ b
  · simpa only [along_clip, ite_eq_left hs] using hd l r hl hlr hr hdl hdr
  · simp [along_clip, hs]

theorem clip_transport {T : ℝ} {F R : ℝ → Point → ℝ} (hT : 0 ≤ T)
    (hm : Measurable (Function.uncurry F)) (hr : Measurable (Function.uncurry R))
    (he : Integrable (edge F (fun _ => 0)) ((times T).prod rays))
    (hh : Integrable (edge F duration) ((times T).prod rays))
    (hi : Integrable (Function.uncurry R) ((times T).prod space))
    (hp : ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
      ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → 0 ≤ d+l → d+r ≤ T →
      along (F (d+r)) (a,y,z) r - along (F (d+l)) (a,y,z) l =
        ∫ u in l..r, along (R (d+u)) (a,y,z) u)
    {b : ℝ} (h₀ : Integrable (clippedField b F 0) space)
    (h₁ : Integrable (clippedField b F T) space) :
    Transport (clippedField b F) (clippedField b R) T := by
  have hm' := clipped_field_meas b hm
  have hr' := clipped_field_meas b hr
  have he' := clipped_edge_int b he
  have hh' := clipped_edge_int b hh
  have hi' := clipped_source_int b hi
  have hp' := clipped_increment b hp
  exact ⟨hT,hm',hr',h₀,h₁,he',hh',hi',hp'⟩

end
end Column.HTheorem
