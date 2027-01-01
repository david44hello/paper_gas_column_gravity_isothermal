-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Weak

@[expose] public section
namespace Column.Falling
open MeasureTheory Filter Set Real
open scoped ENNReal Topology ContDiff
noncomputable section

private theorem active_bounds {q : Label} {t : ℝ} (ht : active t q) :
    ∃ a b : ℚ, active a q ∧ active b q ∧ (a : ℝ) < t ∧ t < (b : ℝ) := by
  have hf : Continuous (fun x : ℝ => x^2/2) := by fun_prop
  have hg : Continuous (fun x : ℝ => q.1 + x * q.2 0) := by fun_prop
  have ho : IsOpen {x : ℝ | active x q} := by
    change IsOpen (Ioo (0 : ℝ) 1 ∩ {x : ℝ | x^2/2 < q.1 + x * q.2 0})
    exact isOpen_Ioo.inter (isOpen_lt hf hg)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho t ht
  have hball : ∀ x : ℝ, t - ε < x → x < t + ε → active x q := by
    intro x hx hy
    have hx' : x ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact hsub hx'
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (show t - ε < t by linarith)
  obtain ⟨b, htb, hb⟩ := exists_rat_btwn (show t < t + ε by linarith)
  exact ⟨a, b, hball a ha (by linarith), hball b (by linarith) hb, hat, htb⟩

private theorem common_corridor {q : Label} {t s : ℝ}
    (ht : active t q) (hs : active s q) :
    ∃ a b : ℚ, q ∈ corridor a b ∧
      t ∈ Ioo (a : ℝ) b ∧ s ∈ Ioo (a : ℝ) b := by
  have hends : active (min t s) q ∧ active (max t s) q := by
    rcases le_total t s with hts | hst
    · rw [min_eq_left hts, max_eq_right hts]
      exact ⟨ht, hs⟩
    · rw [min_eq_right hst, max_eq_left hst]
      exact ⟨hs, ht⟩
  obtain ⟨a, _, ha, _, ham, _⟩ := active_bounds hends.1
  obtain ⟨_, b, _, hb, _, hmb⟩ := active_bounds hends.2
  refine ⟨a, b, ⟨ha, hb⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact lt_of_lt_of_le ham (min_le_left t s)
  · exact lt_of_le_of_lt (le_max_left t s) hmb
  · exact lt_of_lt_of_le ham (min_le_right t s)
  · exact lt_of_le_of_lt (le_max_right t s) hmb

theorem glue_sections {B : ℝ × Label → ℝ}
    (h : ∀ a b : ℚ, 0 < (a:ℝ) → (a:ℝ) < b → (b:ℝ) < 1 →
      ∀ᵐ q : Label, q ∈ corridor a b →
        ∃ C : ℝ, ∀ᵐ t : ℝ, t ∈ Ioo (a:ℝ) b → B (t,q)=C) :
    ∀ᵐ q : Label, ∃ C : ℝ, ∀ᵐ t : ℝ, active t q → B (t,q) = C := by
  have hpairs : ∀ᵐ q : Label, ∀ a b : ℚ, ∃ C : ℝ, ∀ᵐ t : ℝ,
      q ∈ corridor a b → t ∈ Ioo (a : ℝ) b → B (t,q) = C := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro b
    by_cases hab : 0 < (a : ℝ) ∧ (a : ℝ) < b ∧ (b : ℝ) < 1
    · filter_upwards [h a b hab.1 hab.2.1 hab.2.2] with q hq
      by_cases hc : q ∈ corridor a b
      · obtain ⟨C, hC⟩ := hq hc
        refine ⟨C, ?_⟩
        filter_upwards [hC] with t ht
        exact fun _ => ht
      · refine ⟨0, Eventually.of_forall ?_⟩
        intro t hcorr _
        exact (hc hcorr).elim
    · refine Eventually.of_forall ?_
      intro q
      refine ⟨0, Eventually.of_forall ?_⟩
      intro t hc ht
      have ha : active a q := hc.1
      have hb : active b q := hc.2
      exact (hab ⟨ha.1.1, lt_trans ht.1 ht.2, hb.1.2⟩).elim
  filter_upwards [hpairs] with q hq
  let C : ℚ → ℚ → ℝ := fun a b => (hq a b).choose
  let Good : ℝ → Prop := fun t => ∀ a b : ℚ,
    q ∈ corridor a b → t ∈ Ioo (a : ℝ) b → B (t,q) = C a b
  have hgood : ∀ᵐ t : ℝ, Good t := by
    unfold Good
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro b
    exact (hq a b).choose_spec
  by_cases hex : ∃ s : ℝ, Good s ∧ active s q
  · obtain ⟨s, hs, hsa⟩ := hex
    refine ⟨B (s,q), ?_⟩
    filter_upwards [hgood] with t ht
    intro hta
    obtain ⟨a, b, hc, hti, hsi⟩ := common_corridor hta hsa
    exact (ht a b hc hti).trans (hs a b hc hsi).symm
  · refine ⟨0, ?_⟩
    filter_upwards [hgood] with t ht
    intro hta
    exact (hex ⟨t, ht, hta⟩).elim

end
end Column.Falling
