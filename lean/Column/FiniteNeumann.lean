-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabOperator

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def partialSum (A : Action Site) (t : ℝ) (n : ℕ) : C(Site,ℂ) :=
  ∑ i ∈ Finset.range n, (t:ℂ)⁻¹ ^ i • ((A^i) (1 : C(Site,ℂ)))

private lemma partialSum_zero (A : Action Site) (t : ℝ) :
    partialSum A t 0 = 0 := by
  simp [partialSum]

private lemma partialSum_succ (A : Action Site) (t : ℝ) (n : ℕ) :
    partialSum A t (n+1) =
      partialSum A t n + (t:ℂ)⁻¹ ^ n • ((A^n) (1 : C(Site,ℂ))) := by
  unfold partialSum
  rw [Finset.sum_range_succ]

private lemma action_pow_zero_one (A : Action Site) :
    (A^0) (1 : C(Site,ℂ)) = 1 := by
  rw [pow_zero]; rfl

private lemma partialSum_succ_apply (A : Action Site) (t : ℝ) (n : ℕ) (x : Site) :
    partialSum A t (n+1) x =
      partialSum A t n x + ((t⁻¹ ^ n : ℝ) : ℂ) * ((A^n) (1 : C(Site,ℂ)) x) := by
  rw [partialSum_succ, Complex.ofReal_pow, Complex.ofReal_inv]; rfl

theorem partial_shift (A : Action Site) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    A (partialSum A t n) =
      (t:ℂ) • (partialSum A t n - 1 + (t:ℂ)⁻¹ ^ n • ((A^n) (1 : C(Site,ℂ)))) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  induction n with
  | zero =>
      rw [partialSum_zero, map_zero, action_pow_zero_one, pow_zero, one_smul,
        sub_add_cancel]
      apply ContinuousMap.ext
      intro x
      exact (mul_zero (t : ℂ)).symm
  | succ n ih =>
      have hstep :
          (t : ℂ) • ((t : ℂ)⁻¹ ^ (n+1) • ((A^(n+1)) (1 : C(Site,ℂ)))) =
            (t : ℂ)⁻¹ ^ n • A ((A^n) (1 : C(Site,ℂ))) := by
        rw [smul_smul, pow_succ' ((t : ℂ)⁻¹) n, ← mul_assoc,
          mul_inv_cancel₀ ht', one_mul, pow_succ' A n]; rfl
      have hdist (F G : C(Site,ℂ)) :
          (t : ℂ) • F + (t : ℂ) • G = (t : ℂ) • (F + G) := by
        apply ContinuousMap.ext
        intro x
        exact (mul_add (t : ℂ) (F x) (G x)).symm
      rw [partialSum_succ, map_add, map_smul, ih, ← hstep,
        sub_add_eq_add_sub]
      exact hdist _ _

theorem partial_positive {A : Action Site} {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : 0 < n)
    (hp : ∀ i : ℕ, ∀ x, 0 ≤ ((A^i) (1 : C(Site,ℂ)) x).re ∧
      ((A^i) (1 : C(Site,ℂ)) x).im = 0) (x : Site) :
    1 ≤ (partialSum A t n x).re ∧ (partialSum A t n x).im = 0 := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k =>
      clear hn
      induction k with
      | zero =>
          rw [partialSum_succ A t 0, partialSum_zero, action_pow_zero_one,
            pow_zero, one_smul, zero_add]
          exact ⟨le_rfl, rfl⟩
      | succ k ih =>
          obtain ⟨hr, hi⟩ := hp (k+1) x
          have hw : 0 ≤ t⁻¹ ^ (k+1) :=
            pow_nonneg (inv_nonneg.mpr ht.le) _
          rw [partialSum_succ_apply A t (k+1) x]
          constructor
          · rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            exact ih.1.trans (le_add_of_nonneg_right (mul_nonneg hw hr))
          · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im,
              ih.2, hi, mul_zero, zero_mul, add_zero]

end
end Column.Slab
