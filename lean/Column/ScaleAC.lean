-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Units

@[expose] public section
namespace Column.Units
open MeasureTheory Filter Set Real Column.Versions
open scoped ENNReal Topology
noncomputable section

private lemma scaled_le {b x y : ℝ} (hb : 0 < b) :
    b * x ≤ b * y ↔ x ≤ y := by
  constructor
  · intro h
    exact le_of_not_gt fun h' => (mul_lt_mul_of_pos_left h' hb).not_ge h
  · exact fun h => mul_le_mul_of_nonneg_left h hb.le

private lemma scaled_lt {b x y : ℝ} (hb : 0 < b) :
    b * x < b * y ↔ x < y := by
  rw [lt_iff_not_ge, scaled_le hb, not_le]

private lemma scaled_mem_uIcc {b x y t : ℝ} (hb : 0 < b) :
    b * t ∈ uIcc (b * x) (b * y) ↔ t ∈ uIcc x y := by
  simp only [uIcc, mem_Icc, inf_le_iff, le_sup_iff, scaled_le hb]

private lemma scaled_mem_uIoc {b x y t : ℝ} (hb : 0 < b) :
    b * t ∈ uIoc (b * x) (b * y) ↔ t ∈ uIoc x y := by
  simp only [uIoc, mem_Ioc, inf_lt_iff, le_sup_iff, scaled_le hb, scaled_lt hb]

private lemma scaled_disjoint_uIoc {b x y z w : ℝ} (hb : 0 < b) :
    Disjoint (uIoc (b * x) (b * y)) (uIoc (b * z) (b * w)) ↔
      Disjoint (uIoc x y) (uIoc z w) := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h t ht ht'
    exact h ((scaled_mem_uIoc hb).mpr ht) ((scaled_mem_uIoc hb).mpr ht')
  · intro h t
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, t = b * s :=
      ⟨t / b, by rw [mul_comm b, div_mul_cancel₀ _ hb.ne']⟩
    intro ht ht'
    exact h ((scaled_mem_uIoc hb).mp ht) ((scaled_mem_uIoc hb).mp ht')

private lemma scaled_dist {b x y : ℝ} (hb : 0 < b) :
    dist (b * x) (b * y) = b * dist x y := by
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hb]

private lemma scaled_disjWithin {b l r : ℝ} (hb : 0 < b)
    {n : ℕ} {I : ℕ → ℝ × ℝ}
    (hI : (n, I) ∈ AbsolutelyContinuousOnInterval.disjWithin l r) :
    (n, fun i => (b * (I i).1, b * (I i).2)) ∈
      AbsolutelyContinuousOnInterval.disjWithin (b * l) (b * r) := by
  rcases hI with ⟨hin, hdisj⟩
  constructor
  · intro i hi
    exact ⟨(scaled_mem_uIcc hb).mpr (hin i hi).1,
      (scaled_mem_uIcc hb).mpr (hin i hi).2⟩
  · intro i hi j hj hij
    exact (scaled_disjoint_uIoc hb).mpr (hdisj hi hj hij)

private lemma ac_precomp_scale {b l r : ℝ} (hb : 0 < b)
    {H : ℝ → ℝ} (hh : AbsolutelyContinuousOnInterval H (b*l) (b*r)) :
    AbsolutelyContinuousOnInterval (fun u => H (b*u)) l r := by
  rw [absolutelyContinuousOnInterval_iff] at hh ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hh ε hε
  refine ⟨δ / b, div_pos hδ hb, ?_⟩
  have hlt (x : ℝ) : x < δ / b ↔ b * x < δ := by
    rw [lt_div_iff₀ hb, mul_comm x b]
  rintro ⟨n, I⟩
  replace h := @h (n, fun i => (b * (I i).1, b * (I i).2))
  intro hI hlen
  refine h (scaled_disjWithin hb hI) ?_
  simpa only [scaled_dist hb, ← Finset.mul_sum, hlt] using hlen

theorem ac_scale {b l r : ℝ} (hb : 0 < b) {H : ℝ → ℝ}
    (hh : AbsolutelyContinuousOnInterval H (b*l) (b*r)) (A : ℝ) :
    AbsolutelyContinuousOnInterval (fun u => A * H (b*u)) l r := by
  apply AbsolutelyContinuousOnInterval.const_mul
  exact ac_precomp_scale hb hh

end
end Column.Units
