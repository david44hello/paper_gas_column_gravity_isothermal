-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabOperator

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem compact_approximation {A : Action Site} (hc : IsCompactOperator A)
    {r : ℝ} (hr : 0 < r) {f : ℕ → C(Site,ℂ)} (hn : ∀ n, ‖f n‖ = 1)
    (he : Tendsto (fun n => A (f n) - (r:ℂ) • (f n)) atTop (𝓝 0)) :
    ∃ h : C(Site,ℂ), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 h) ∧
      ‖h‖ = 1 ∧ A h = (r:ℂ) • h := by
  have hball : ∃ K : Set C(Site,ℂ), IsCompact K ∧
      A '' Metric.closedBall (0 : C(Site,ℂ)) 1 ⊆ K := by
    apply hc.image_closedBall_subset_compact
  obtain ⟨K, hK, hsub⟩ := hball
  have hmem : ∀ n, A (f n) ∈ K := by
    intro n
    apply hsub
    exact ⟨f n, by simp [Metric.mem_closedBall, hn], rfl⟩
  obtain ⟨g, _, φ, hφ, hg⟩ := hK.tendsto_subseq hmem
  change Tendsto (fun n => A (f (φ n))) atTop (𝓝 g) at hg
  have herr : Tendsto (fun n => A (f (φ n)) - (r:ℂ) • f (φ n))
      atTop (𝓝 0) :=
    he.comp hφ.tendsto_atTop
  have hrg : Tendsto (fun n => (r:ℂ) • f (φ n)) atTop (𝓝 g) := by
    simpa only [sub_sub_cancel, sub_zero] using hg.sub herr
  have hr' : (r:ℂ) ≠ 0 := by
    exact_mod_cast hr.ne'
  let h := (r:ℂ)⁻¹ • g
  have hlim : Tendsto (f ∘ φ) atTop (𝓝 h) := by
    simpa only [Function.comp_def, h, smul_smul, inv_mul_cancel₀ hr', one_smul]
      using hrg.const_smul (r:ℂ)⁻¹
  refine ⟨h, φ, hφ, hlim, ?_, ?_⟩
  · have hone : Tendsto (fun n => ‖(f ∘ φ) n‖) atTop (𝓝 (1:ℝ)) := by
      simp only [Function.comp_apply, hn]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim.norm hone
  · have ha : Tendsto (fun n => A (f (φ n))) atTop (𝓝 (A h)) :=
      (A.continuous.tendsto h).comp hlim
    have hz : A h - (r:ℂ) • h = 0 :=
      tendsto_nhds_unique (ha.sub (hlim.const_smul (r:ℂ))) herr
    exact sub_eq_zero.mp hz

end
end Column.Slab
