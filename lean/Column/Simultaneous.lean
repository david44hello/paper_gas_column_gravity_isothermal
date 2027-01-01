-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Weak

@[expose] public section
namespace Column.Falling
open MeasureTheory Filter Set Real
open scoped ENNReal Topology ContDiff
noncomputable section

private theorem test_integral_bound {a b : ℝ} {F g u : ℝ → ℝ}
    (hF : Integrable F) (hg : smoothTest a b g) (hu : smoothTest a b u)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ t ∈ Icc a b, ‖g t - u t‖ ≤ δ)
    (hz : (∫ t : ℝ, u t * F t) = 0) :
    ‖∫ t : ℝ, g t * F t‖ ≤ δ * (∫ t : ℝ, ‖F t‖) := by
  have hgi := test_integrable hF hg.1.continuous hg.compact
  have hui := test_integrable hF hu.1.continuous hu.compact
  calc
    ‖∫ t : ℝ, g t * F t‖ =
        ‖∫ t : ℝ, (g t * F t - u t * F t)‖ := by
      rw [integral_sub hgi hui, hz, sub_zero]
    _ ≤ ∫ t : ℝ, ‖g t * F t - u t * F t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, δ * ‖F t‖ := by
      refine integral_mono (hgi.sub hui).norm (hF.norm.const_mul δ) ?_
      intro t
      change ‖g t * F t - u t * F t‖ ≤ δ * ‖F t‖
      rw [← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases ht : t ∈ Icc a b
      · exact hd t ht
      · have hout : t ∉ Ioo a b := fun h => ht ⟨h.1.le, h.2.le⟩
        have hgt : g t = 0 := by
          by_contra hne
          exact hout (hg.2.1 (show t ∈ Function.support g from hne))
        have hut : u t = 0 := by
          by_contra hne
          exact hout (hu.2.1 (show t ∈ Function.support u from hne))
        rw [hgt, hut, sub_zero, norm_zero]
        exact hδ
    _ = δ * (∫ t : ℝ, ‖F t‖) := by
      rw [integral_const_mul]

theorem simultaneous {B : ℝ × Label → ℝ} (hi : Integrable B)
    {a b : ℝ} {A : Set Label}
    (h : ∀ g : ℝ → ℝ, smoothTest a b g →
      ∀ᵐ q : Label, q ∈ A → (∫ t : ℝ, g t * B (t,q)) = 0) :
    ∀ᵐ q : Label, q ∈ A → ∀ g : ℝ → ℝ, smoothTest a b g →
      (∫ t : ℝ, g t * B (t,q)) = 0 := by
  classical
  let T := {g : ℝ → ℝ // smoothTest a b g}
  let R : T → C(↥(Icc a b), ℝ) :=
    fun g => ⟨fun t => g.val t.val,
      g.property.1.continuous.comp continuous_subtypeVal⟩
  let S := Set.range R
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (↥S)
  let : Countable ↥D := hDc.to_subtype
  have reps (i : D) : ∃ g : T, R g = i.val.val := i.val.property
  let f : D → T := fun i => Classical.choose (reps i)
  have hf (i : D) : R (f i) = i.val.val :=
    Classical.choose_spec (reps i)
  have hall : ∀ᵐ q : Label, ∀ i : D, q ∈ A →
      (∫ t : ℝ, (f i).val t * B (t,q)) = 0 := by
    rw [ae_all_iff]
    intro i
    exact h (f i).val (f i).property
  have hi' : Integrable B
      ((volume : Measure ℝ).prod (volume : Measure Label)) := hi
  have hslices : ∀ᵐ q : Label, Integrable (fun t : ℝ => B (t,q)) :=
    hi'.prod_left_ae
  filter_upwards [hslices, hall] with q hq hallq
  intro hA g hg
  by_contra hne
  let ε := ‖∫ t : ℝ, g t * B (t,q)‖
  have hε : 0 < ε := norm_pos_iff.mpr hne
  let M := ∫ t : ℝ, ‖B (t,q)‖
  have hM : 0 ≤ M :=
    integral_nonneg (fun t : ℝ => norm_nonneg (B (t,q)))
  have hp : 0 < M + 1 := add_pos_of_nonneg_of_pos hM zero_lt_one
  let x : S := ⟨R ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hDd x)
    (ε / (M + 1)) (div_pos hε hp)
  let i : D := ⟨y, hy⟩
  have hdist : ‖R ⟨g, hg⟩ - R (f i)‖ < ε / (M + 1) := by
    rw [hf i, ← dist_eq_norm]
    exact hxy
  have hest : ε ≤ ‖R ⟨g, hg⟩ - R (f i)‖ * M := by
    refine test_integral_bound (F := fun t => B (t,q)) hq hg
      (f i).property (norm_nonneg _) ?_ (hallq i hA)
    intro t ht
    exact ContinuousMap.norm_coe_le_norm
      (R ⟨g, hg⟩ - R (f i)) ⟨t, ht⟩
  apply not_lt_of_ge hest
  calc
    ‖R ⟨g, hg⟩ - R (f i)‖ * M ≤
        ‖R ⟨g, hg⟩ - R (f i)‖ * (M + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _)
    _ < ε := (lt_div_iff₀ hp).mp hdist

end
end Column.Falling
