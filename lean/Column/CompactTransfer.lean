-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightWeight
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma compact_family {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} (u : ι → C(X,ℂ)) (R : ℝ)
    (hu : ∀ i x, ‖u i x‖ ≤ R)
    (he : ∀ x : X, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x,
      ∀ i, ‖u i z - u i x‖ < ε) :
    ∃ K : Set C(X,ℂ), IsCompact K ∧ ∀ i, u i ∈ K := by
  let D := Metric.closedBall (0 : ℂ) R
  let _ : CompactSpace ↥D :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) R)
  let e : ι → X → D := fun i x =>
    ⟨u i x, by
      apply Metric.mem_closedBall.mpr
      rw [dist_zero_right]
      exact hu i x⟩
  let T := closure (Set.range e)
  have hT : IsClosed T := isClosed_closure
  let _ : CompactSpace ↥T := isCompact_iff_compactSpace.mp hT.isCompact
  have hc (x : X) : Continuous (fun f : X → D => (f x).val) :=
    continuous_subtypeVal.comp (continuous_apply x)
  have hmod (x z : X) (δ : ℝ)
      (hz : ∀ i, ‖u i z - u i x‖ < δ) :
      T ⊆ {f : X → D | dist (f z).val (f x).val ≤ δ} := by
    refine closure_minimal ?_ (isClosed_le ((hc z).dist (hc x)) continuous_const)
    rintro _ ⟨i, rfl⟩
    change dist (u i z) (u i x) ≤ δ
    rw [dist_eq_norm]
    exact (hz i).le
  have hcont : Continuous (fun p : ↥T × X => (p.1.val p.2).val) := by
    rw [continuous_iff_continuousAt]
    intro p
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h₁ : Continuous (fun q : ↥T × X => (q.1.val p.2).val) :=
      (hc p.2).comp (continuous_subtypeVal.comp continuous_fst)
    have h₂ := (continuous_snd.tendsto p).eventually
      (he p.2 (ε / 2) (half_pos hε))
    filter_upwards [h₂, Metric.tendsto_nhds.mp (h₁.tendsto p)
      (ε / 2) (half_pos hε)] with q hq hq'
    have hd : dist (q.1.val q.2).val (q.1.val p.2).val ≤ ε / 2 :=
      hmod p.2 q.2 (ε / 2) hq q.1.property
    exact lt_of_le_of_lt (dist_triangle _ (q.1.val p.2).val _)
      (lt_of_lt_of_eq (add_lt_add_of_le_of_lt hd hq') (add_halves ε))
  let g : C(↥T × X,ℂ) := ⟨_, hcont⟩
  refine ⟨Set.range g.curry, isCompact_range g.curry.continuous, ?_⟩
  intro i
  have hi : e i ∈ T := subset_closure (Set.mem_range_self i)
  refine ⟨⟨e i, hi⟩, ?_⟩
  apply ContinuousMap.ext
  intro x
  rfl

theorem compact_from_modulus (A : Action Site)
    (h : ∀ x : Site, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x,
      ∀ F : C(Site,ℂ), ‖F‖ ≤ 1 → ‖A F z - A F x‖ < ε) : IsCompactOperator A := by
  let B := Metric.closedBall (0 : C(Site,ℂ)) 1
  have hB (F : ↥B) : ‖F.val‖ ≤ 1 := by
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using F.property
  have hb (F : ↥B) (x : Site) : ‖A F.val x‖ ≤ ‖A‖ := by
    exact (ContinuousMap.norm_coe_le_norm (A F.val) x).trans
      ((A.le_opNorm F.val).trans
        (mul_le_of_le_one_right (norm_nonneg A) (hB F)))
  have he : ∀ x : Site, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x,
      ∀ F : ↥B, ‖A F.val z - A F.val x‖ < ε := by
    intro x ε hε
    filter_upwards [h x ε hε] with z hz
    intro F
    exact hz F.val (hB F)
  obtain ⟨K, hK, hmem⟩ :=
    compact_family (fun F : ↥B => A F.val) ‖A‖ hb he
  refine ⟨K, hK, ?_⟩
  have hball : B ∈ 𝓝 (0 : C(Site,ℂ)) :=
    Metric.closedBall_mem_nhds _ zero_lt_one
  refine Filter.mem_of_superset hball ?_
  intro F hF
  exact hmem ⟨F, hF⟩

end
end Column.Slab
