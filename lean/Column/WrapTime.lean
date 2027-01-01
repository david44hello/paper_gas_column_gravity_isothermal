-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorTrack

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem wrap_meas : Measurable (Function.uncurry wrap) := by
  have hf : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) := by
    apply Monotone.measurable
    intro a b hab
    exact Int.cast_le.mpr (Int.floor_mono hab)
  have hd : Measurable (fun z : ℝ × ℝ => z.2 / z.1) :=
    measurable_snd.div measurable_fst
  change Measurable (fun z : ℝ × ℝ => z.2 - (⌊z.2 / z.1⌋ : ℝ) * z.1)
  exact measurable_snd.sub ((hf.comp hd).mul measurable_fst)

private lemma wrap_of_remainder {p x y : ℝ} (hp : 0 < p) (n : ℤ)
    (hx : x = y + (n : ℝ) * p) (hy : y ∈ Ico 0 p) :
    wrap p x = y := by
  have hf : ⌊x / p⌋ = n := by
    rw [Int.floor_eq_iff]
    constructor
    · apply (le_div_iff₀ hp).mpr
      linarith only [hx, hy.1]
    · apply (div_lt_iff₀ hp).mpr
      linarith only [hx, hy.2]
  rw [wrap, hf]
  linarith only [hx]

private lemma split_Ico_lintegral {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (G : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ico a c, G x) =
      (∫⁻ x in Ico a b, G x) + ∫⁻ x in Ico b c, G x := by
  have hu : Ico a c = Ico a b ∪ Ico b c := by
    ext x
    simp only [mem_union, mem_Ico]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases lt_or_ge x b with hx | hx
      · exact Or.inl ⟨h₁, hx⟩
      · exact Or.inr ⟨hx, h₂⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨h₁, h₂.trans_le hbc⟩
      · exact ⟨hab.trans h₁, h₂⟩
  have hd : Disjoint (Ico a b) (Ico b c) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact (not_lt_of_ge hy.1) hx.2
  rw [hu]
  apply lintegral_union <;> first | exact hd | exact measurableSet_Ico

private lemma translate_Ico_lintegral {a b l r c : ℝ}
    {F G : ℝ → ℝ≥0∞} (hF : Measurable F)
    (ha : a + c = l) (hb : b + c = r)
    (heq : ∀ u ∈ Ico a b, G u = F (u + c)) :
    (∫⁻ u in Ico a b, G u) = ∫⁻ v in Ico l r, F v := by
  have hmp : MeasurePreserving (fun u : ℝ => u + c) volume volume := by
    apply measurePreserving_add_right
  have hI : Measurable ((Ico l r).indicator F) :=
    hF.indicator measurableSet_Ico
  rw [← lintegral_indicator measurableSet_Ico,
    ← lintegral_indicator measurableSet_Ico]
  calc
    _ = ∫⁻ u : ℝ, (Ico l r).indicator F (u + c) := by
      apply lintegral_congr_ae
      filter_upwards with u
      have hm : u + c ∈ Ico l r ↔ u ∈ Ico a b := by
        rw [← ha, ← hb]
        simp only [mem_Ico]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
      by_cases hu : u ∈ Ico a b
      · simp only [Set.indicator, hm, ite_eq_left hu, heq u hu]
      · simp only [Set.indicator, hm, ite_eq_right hu]
    _ = ∫⁻ v, (Ico l r).indicator F v
        ∂Measure.map (fun u : ℝ => u + c) volume :=
      (lintegral_map hI hmp.measurable).symm
    _ = _ := by rw [hmp.map_eq]

theorem wrap_average {p : ℝ} (hp : 0 < p) (t : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u in Ioo (0:ℝ) p, F (wrap p (u+t))) = ∫⁻ u in Ioo (0:ℝ) p, F u := by
  have hμ : (volume : Measure ℝ).restrict (Ioo 0 p) =
      volume.restrict (Ico 0 p) := by
    apply Measure.restrict_congr_set
    have hzero : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hzero] with x hx
    change (0 < x ∧ x < p) ↔ (0 ≤ x ∧ x < p)
    exact ⟨fun h => ⟨h.1.le, h.2⟩,
      fun h => ⟨lt_of_le_of_ne h.1 hx.symm, h.2⟩⟩
  let n : ℤ := ⌊t / p⌋
  let r : ℝ := t - (n : ℝ) * p
  have ht : t = r + (n : ℝ) * p := (sub_add_cancel _ _).symm
  have hr₀ : 0 ≤ r := by
    exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le (t / p)))
  have hrp : r < p := by
    have h : t < ((n : ℝ) + 1) * p :=
      (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t / p))
    dsimp only [r]
    linarith
  rw [hμ, split_Ico_lintegral (sub_nonneg.mpr hrp.le) (sub_le_self p hr₀)
    (fun u => F (wrap p (u+t))), split_Ico_lintegral hr₀ hrp.le F,
    add_comm (∫⁻ u in Ico (0:ℝ) r, F u)]
  refine congrArg₂ (fun x y : ℝ≥0∞ => x + y) ?_ ?_
  · refine translate_Ico_lintegral (c := r) hF (zero_add r)
      (sub_add_cancel p r) ?_
    intro u hu
    refine congrArg F (wrap_of_remainder hp n ?_ ?_)
    · linarith only [ht]
    · exact ⟨add_nonneg hu.1 hr₀, (lt_sub_iff_add_lt).mp hu.2⟩
  · refine translate_Ico_lintegral (c := r - p) hF (by ring) (by ring) ?_
    intro u hu
    refine congrArg F (wrap_of_remainder hp (n + 1) ?_ ?_)
    · rw [Int.cast_add, Int.cast_one]
      linarith only [ht]
    · constructor <;> linarith only [hu.1, hu.2, hrp]

end
end Column.Isolated
