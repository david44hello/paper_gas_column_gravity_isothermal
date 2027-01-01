-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MassDifference
public import Column.ApproxRadius
public import Column.TransportChange

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {a m q : ℝ} {n : ℕ → ℝ} {G : ℕ → C(Site,ℝ)}

theorem lift_difference (F H : C(Site,ℝ)) : ‖liftSource F-liftSource H‖ = ‖F-H‖ := by
  have he : liftSource F-liftSource H = liftSource (F-H) := by
    apply ContinuousMap.ext
    intro y
    change (F y:ℂ)-(H y:ℂ) = ((F y-H y:ℝ):ℂ)
    rw [Complex.ofReal_sub]
  rw [he,lift_norm]

private theorem residual_limit (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q)
    (hn : ∀ i, 0 < n i) (ht : Tendsto n atTop (𝓝 m))
    (hg : ∀ i, mode a (n i) q (slabRadius a (n i) q) (G i)) :
    Tendsto (fun i => transfer a m q (liftSource (G i)) -
      (slabRadius a m q:ℂ) • liftSource (G i)) atTop (𝓝 0) := by
  have hr : Tendsto (fun i => slabRadius a (n i) q) atTop (𝓝 (slabRadius a m q)) :=
    (normalized_realizes.mass_cont ha hq hm).tendsto.comp ht
  have hnorm (i : ℕ) : ‖liftSource (G i)‖ = 1 := (lift_norm _).trans (hg i).1
  apply residual_change (A := transfer a m q) (f := fun i => liftSource (G i)) hr hnorm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h₀ := ((exponential_L1 hm).comp ht).const_mul (4/(q-2))
  rw [mul_zero] at h₀
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) h₀
  rw [← (hg i).2.2,norm_sub_rev]
  exact transfer_change ha hm (hn i) hq _ (hnorm i).le

theorem limit_mode (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q)
    (hn : ∀ i, 0 < n i) (ht : Tendsto n atTop (𝓝 m))
    (hg : ∀ i, mode a (n i) q (slabRadius a (n i) q) (G i)) :
    ∃ F : C(Site,ℝ), mode a m q (slabRadius a m q) F ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (G ∘ φ) atTop (𝓝 F) := by
  let g := fun i => liftSource (G i)
  have hnorm (i : ℕ) : ‖g i‖ = 1 := (lift_norm _).trans (hg i).1
  obtain ⟨f,φ,hφ,hl,hf,he⟩ := compact_approximation (transfer_compact ha hm hq)
    (normalized_realizes.pos ha hm hq) hnorm (residual_limit ha hm hq hn ht hg)
  have hp (i : ℕ) (x : Site) : 0 ≤ (g (φ i) x).re ∧ (g (φ i) x).im = 0 :=
    ⟨(hg _).2.1 _,rfl⟩
  obtain ⟨F,rfl,hF⟩ := real_mode_limit (f := g ∘ φ) hp hl
  refine ⟨F,⟨(lift_norm F).symm.trans hf,hF,he⟩,φ,hφ,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hl ⊢
  simpa only [Function.comp_def,g,lift_difference] using hl

theorem defect_limit (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hn : ∀ i, 0 < n i)
    (ht : Tendsto n atTop (𝓝 m)) {F : C(Site,ℝ)} (hf : mode a m q 1 F)
    (hg : ∀ i, mode a (n i) q (slabRadius a (n i) q) (G i)) (hl : Tendsto G atTop (𝓝 F)) :
    Tendsto (fun i => defect a m (n i) F (G i)) atTop (𝓝 (defect a m m F F)) := by
  let _ := slab_volume_prob
  have hs := (transport_regular ha hm F).flip
  have he (i : ℕ) := hs.mul ((source_regular (G i)).sub (transport_regular ha (hn i) (G i)))
  have ht' := (exponential_L1 hm).comp ht
  have hd := tendsto_iff_norm_sub_tendsto_zero.mp hl
  unfold defect avg
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
    (Eventually.of_forall fun i => (he i).int.aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun i => Eventually.of_forall fun p => ?_
    change ‖transport a m F p.1 (reflected p.2) *
      (sourceAt (G i) p.1 p.2-transport a (n i) (G i) p.1 p.2)‖ ≤ (2:ℝ)
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hf.transport_unit ha hm _ _)).trans ?_
    have h₁ := mode_bound (hg i) p.1 p.2
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h₁.1]
    linarith [h₁.2,(hg i).transport_unit ha (hn i) p.1 p.2]
  · refine Eventually.of_forall fun p => ?_
    have hs' : Tendsto (fun i => sourceAt (G i) p.1 p.2) atTop (𝓝 (sourceAt F p.1 p.2)) :=
      ((continuous_eval_const (clipped p.1,p.2)).tendsto F).comp hl
    have htr : Tendsto (fun i => transport a (n i) (G i) p.1 p.2) atTop (𝓝 (transport a m F p.1 p.2)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim := ht'.add hd
      rw [zero_add] at hlim
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim
      rw [Real.norm_eq_abs]
      exact transport_change ha hm (hn i) _ _ (hg i).1.le _ _
    exact (hs'.sub htr).const_mul (transport a m F p.1 (reflected p.2))

end
end Column.Slab
