-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Crossing
public import Column.Radius
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {R : ℝ → ℝ → ℝ → ℝ} {a b m n q : ℝ}

theorem RadiusLaws.thin (h : RadiusLaws R) (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1) :
    R a (a/8) 5 < 1 := by
  have h₀ := ha.1.ne'
  have h₄ : log (1/(1/4:ℝ)) = 2 * log 2 := by
    rw [show (1/(1/4:ℝ)) = 2^2 by norm_num,Real.log_pow]
    norm_num
  apply lt_of_le_of_lt (h.angular a ha (1/4) (by field_simp; ring))
  rw [h₄]
  exact max_lt (by norm_num) (by linarith [Real.log_two_lt_d9])

theorem Spectrum.after (h : Spectrum R) (ha : a ∈ Ioc (0 : ℝ) 1) (hq : q ∈ Ico (5 : ℝ) 6)
    (hm : 0 < m) (hmn : m < n) (hr : 1 ≤ R a m q) : 1 < R a n q := by
  exact crossing (h.mass_cont a ha q (by linarith [hq.1])) (h.sides a ha q hq) hm hmn hr

theorem RadiusLaws.at_crit (h : RadiusLaws R) (ha : a ∈ Ioc (0 : ℝ) 1) :
    0 < mCrit R a ∧ R a (mCrit R a) 5 = 1 := by
  apply Classical.epsilon_spec (p := fun x => 0 < x ∧ R a x 5 = 1)
  have ha₀ := ha.1
  have hl : 0 < a/8 := by positivity
  obtain ⟨y,hy,hry⟩ := ((eventually_ge_atTop (a/8)).and (h.thick 5 (by norm_num))).exists
  have hu : 1 < R a y 5 :=
    hry.trans_le (h.order y (hl.trans_le hy) 5 (by norm_num) ha (by norm_num) ha.2)
  have hc : ContinuousOn (fun x => R a x 5) (Icc (a/8) y) :=
    fun x hx => (h.mass_cont a ha 5 (by norm_num) x (hl.trans_le hx.1)).continuousWithinAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hy hc
    (show (1:ℝ) ∈ Icc (R a (a/8) 5) (R a y 5) from ⟨(h.thin a ha).le,hu.le⟩)
  exact ⟨x,hl.trans_le hx.1,he⟩

/-- The critical mass is positive. Its strict comparisons and equality with
the mass are characterized by the critical power, so the threshold is unique. -/
theorem threshold (h : Spectrum R) (ha : a ∈ Ioc (0 : ℝ) 1) :
    0 < mCrit R a ∧ ∀ x, 0 < x →
      (mCrit R a < x ↔ 5 < qStar (R a x)) ∧ (x < mCrit R a ↔ qStar (R a x) < 5) ∧
      (x = mCrit R a ↔ qStar (R a x) = 5) := by
  obtain ⟨hc,he⟩ := h.at_crit ha
  refine ⟨hc,fun x hx => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := (h.curve a ha x hx).compare (show (2:ℝ) < 5 by norm_num)
  have hh : mCrit R a < x → 5 < qStar (R a x) :=
    fun ht => h₁.mpr (h.after ha (by norm_num) hc ht he.ge)
  have hl : x < mCrit R a → qStar (R a x) < 5 :=
    fun ht => h₂.mpr (lt_of_not_ge fun hn => (h.after ha (by norm_num) hx ht hn).ne he.symm)
  rcases lt_trichotomy x (mCrit R a) with ht|ht|ht
  · have := hl ht
    grind
  · subst x
    have := h₃.mpr he
    grind
  · have := hh ht
    grind

theorem heavy_increase (h : Spectrum R) (ha : a ∈ Ioc (0 : ℝ) 1) :
    StrictMonoOn (fun x => qStar (R a x)) (Ici (mCrit R a)) := by
  intro x hx y _ hxy
  obtain ⟨hc,H⟩ := threshold h ha
  have hp := hc.trans_le (show mCrit R a ≤ x from hx)
  have hq : 5 ≤ qStar (R a x) := le_of_not_gt fun hn =>
    not_lt.mpr (show mCrit R a ≤ x from hx) ((H x hp).2.1.mpr hn)
  obtain ⟨⟨h₂,h₆⟩,he⟩ := (h.curve a ha x hp).root
  exact ((h.curve a ha y (hp.trans hxy)).compare h₂).1.mpr
    (h.after ha ⟨hq,h₆⟩ hp hxy he.ge)

end
end Column.Slab
