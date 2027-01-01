-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ApproximateMode
public import Column.TransportData

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem residual_change {A : Action Site} {r : ℝ} {t : ℕ → ℝ}
    {f : ℕ → C(Site,ℂ)} (ht : Tendsto t atTop (𝓝 r)) (hn : ∀ n, ‖f n‖ = 1)
    (he : Tendsto (fun n => A (f n) - (t n:ℂ) • f n) atTop (𝓝 0)) :
    Tendsto (fun n => A (f n) - (r:ℂ) • f n) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n => ((t n-r:ℝ):ℂ) • f n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_smul,hn,mul_one,Complex.norm_real]
    simpa only [sub_self,norm_zero] using (ht.sub_const r).norm
  have hl := he.add h₀
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards with n
  ext x : 1
  change A (f n) x - (t n:ℂ)*f n x + ((t n-r:ℝ):ℂ)*f n x = A (f n) x - (r:ℂ)*f n x
  rw [Complex.ofReal_sub]
  ring

theorem real_mode_limit {f : ℕ → C(Site,ℂ)} {g : C(Site,ℂ)}
    (hp : ∀ n x, 0 ≤ (f n x).re ∧ (f n x).im = 0)
    (hl : Tendsto f atTop (𝓝 g)) :
    ∃ F : C(Site,ℝ), liftSource F = g ∧ ∀ x, 0 ≤ F x := by
  have hpt (x : Site) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
    ((continuous_eval_const x).tendsto g).comp hl
  refine ⟨⟨fun x => (g x).re, Complex.continuous_re.comp g.continuous⟩,?_,?_⟩
  · apply ContinuousMap.ext
    intro x
    have h₀ : Tendsto (fun n => (f n x).im) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hp n x).2.symm)
    refine Complex.ext ?_ ?_
    · rfl
    exact tendsto_nhds_unique h₀ ((Complex.continuous_im.tendsto _).comp (hpt x))
  · intro x
    exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hpt x))
      (Eventually.of_forall fun n => (hp n x).1)

theorem lift_norm (F : C(Site,ℝ)) : ‖liftSource F‖ = ‖F‖ := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le_of_nonempty _).mpr (liftSource_source F).bound
  · refine (ContinuousMap.norm_le_of_nonempty _).mpr fun x => ?_
    exact (Complex.norm_real (F x)).ge.trans ((liftSource F).norm_coe_le_norm x)

theorem positive_eigenfunction {A : Action Site} {k : Site → Draw → ℝ}
    (h : Represents drawMeasure previous k A) (hc : IsCompactOperator A) (hr : 0 < rad A) :
    ∃ F : C(Site,ℝ), ‖F‖ = 1 ∧ (∀ x, 0 ≤ F x) ∧ A (liftSource F) = (rad A:ℂ) • liftSource F := by
  let t := fun n : ℕ => rad A + 1/((n:ℝ)+1)
  have ht (n : ℕ) : rad A < t n := lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto t atTop (𝓝 (rad A)) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (rad A)
  choose f hn hp he using fun n => approximate_mode h (ht n)
  have hlim : Tendsto (fun n => A (f n) - (t n:ℂ) • f n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) he ?_
    simpa only [sub_self,mul_zero] using (hl.sub_const (rad A)).const_mul 3
  obtain ⟨g,φ,_,hg,hng,heq⟩ := compact_approximation hc hr hn (residual_change hl hn hlim)
  obtain ⟨F,rfl,hF⟩ := real_mode_limit (f := f ∘ φ) (fun n => hp (φ n)) hg
  exact ⟨F,(lift_norm F).symm.trans hng,hF,heq⟩

theorem mode_exists {a m q : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q) :
    ∃ F : C(Site,ℝ), mode a m q (slabRadius a m q) F := by
  obtain ⟨F,hf,hp,he⟩ := positive_eigenfunction (normalized_realizes a ha m hm q hq)
    (normalized_compact ha hm hq) (normalized_realizes.normalized_pos ha hm hq)
  refine ⟨F,hf,hp,?_⟩
  change (m:ℂ) • (slabNormalized a m q (liftSource F)) = _
  rw [he,smul_smul,slabRadius,physicalRadius_eq _ _ _ hm,Complex.ofReal_mul]

end
end Column.Slab
