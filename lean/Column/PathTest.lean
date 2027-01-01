-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Transport

@[expose] public section
namespace Column.Falling
open MeasureTheory Filter Set Real
open scoped ENNReal Topology ContDiff
noncomputable section

private lemma path_gap_pos {a b t x u : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (ha : a^2/2 < x + a*u) (hb : b^2/2 < x + b*u) :
    t^2/2 < x + t*u := by
  rcases eq_or_lt_of_le ht.1 with he | hlt
  · subst t
    exact ha
  have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.le)
  have h₂ := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hb)
  have h₃ := mul_nonneg (sub_nonneg.mpr hab.le)
    (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))
  have hpos : 0 < (b-a) * (x + t*u - t^2/2) := by
    calc
      0 < (b-t) * (x + a*u - a^2/2) + (t-a) * (x + b*u - b^2/2) +
          (b-a) * ((t-a) * (b-t)) / 2 :=
        add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h₁ h₂)
          (div_nonneg h₃ (by norm_num))
      _ = (b-a) * (x + t*u - t^2/2) := by ring
  apply lt_of_not_ge
  intro hle
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hab.le) (sub_nonpos.mpr hle))) hpos

theorem path_test {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ Icc a b)
    {ψ : Label → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ corridor a b) :
    ContDiff ℝ ∞ (pathTest φ ψ) ∧ HasCompactSupport (pathTest φ ψ) ∧
    tsupport (pathTest φ ψ) ⊆ region ∧
    ∀ p : Event, along (pathTest φ ψ) (shear p) = deriv φ p.1 * ψ p.2 := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hsmooth : ContDiff ℝ ∞ (pathTest φ ψ) := by
    change ContDiff ℝ ∞
      (fun p : Event => φ p.1 * ψ (p.2.1 - p.1 * L p.2.2, p.2.2))
    fun_prop
  have hshear : Continuous shear := by
    change Continuous
      (fun p : Event => (p.1, p.2.1 + p.1 * L p.2.2, p.2.2))
    fun_prop
  have hK : IsCompact (shear '' (Icc a b ×ˢ tsupport ψ)) := by
    have hψk : IsCompact (tsupport ψ) := hk
    exact (isCompact_Icc.prod hψk).image hshear
  have hsub : tsupport (pathTest φ ψ) ⊆ shear '' (Icc a b ×ˢ tsupport ψ) := by
    change closure (Function.support (pathTest φ ψ)) ⊆ _
    refine closure_minimal ?_ hK.isClosed
    rintro ⟨t, z, v⟩ hp
    change φ t * ψ (z - t * v 0, v) ≠ 0 at hp
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hp
    have htime : t ∈ tsupport φ :=
      subset_closure (show t ∈ Function.support φ from h₁)
    have hlabel : (z - t * v 0, v) ∈ tsupport ψ :=
      subset_closure (show (z - t * v 0, v) ∈ Function.support ψ from h₂)
    refine ⟨(t, z - t * v 0, v), ⟨ht htime, hlabel⟩, ?_⟩
    simp [shear]
  have hclosed : IsClosed (tsupport (pathTest φ ψ)) := isClosed_closure
  have hcompact : HasCompactSupport (pathTest φ ψ) :=
    hK.of_isClosed_subset hclosed hsub
  refine ⟨hsmooth, hcompact, hsub.trans ?_, ?_⟩
  · rintro _ ⟨⟨t, q⟩, hp, rfl⟩
    have ht' : t ∈ Icc a b := hp.1
    have hq : q ∈ corridor a b := hs hp.2
    change t ∈ Ioo (0 : ℝ) 1 ∧ t^2/2 < q.1 + t * q.2 0
    refine ⟨⟨lt_of_lt_of_le ha ht'.1, lt_of_le_of_lt ht'.2 hb⟩, ?_⟩
    exact path_gap_pos hab ht' hq.1.2 hq.2.2
  · rintro ⟨t, z, v⟩
    change deriv (fun s : ℝ =>
      φ s * ψ (z + t * v 0 + (s-t) * v 0 - s * v 0, v)) t =
      deriv φ t * ψ (z, v)
    have hline :
        (fun s : ℝ => φ s * ψ (z + t * v 0 + (s-t) * v 0 - s * v 0, v)) =
        (fun s : ℝ => φ s * ψ (z, v)) := by
      funext s
      rw [show z + t * v 0 + (s-t) * v 0 - s * v 0 = z by ring]
    rw [hline]
    have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
    exact ((hd t).hasDerivAt.mul_const (ψ (z, v))).deriv

end
end Column.Falling
