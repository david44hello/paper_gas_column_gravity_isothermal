-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Boxes

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- A time scale U pays for up to gU+1 contacts. -/
theorem budget {B g : ℝ} (hb : B ∈ Ioc (0:ℝ) 1) (hg : 0 < g) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ U : ℝ, 1 ≤ U →
      exp (-D*U) ≤ B ^ ⌈g*U⌉₊ := by
  have hlog := Real.log_nonpos hb.1.le hb.2
  refine ⟨-((g+1)*log B), neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) hlog), fun U hU => ?_⟩
  have hU' : 0 < U := by linarith
  have hn : (⌈g*U⌉₊:ℝ) ≤ (g+1)*U := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ g*U by positivity)]
  have hx := mul_le_mul_of_nonpos_right hn hlog
  calc
    _ ≤ exp ((⌈g*U⌉₊:ℝ)*log B) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_natCast_mul, Real.exp_log hb.1]

theorem choose_scale {θ β : ℝ} (h : β < 1/θ) (D : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ D+1 ≤ (1/θ-β)*(2*L^2) := by
  have hgap := sub_pos.mpr h
  obtain ⟨L, hL, hL'⟩ := exists_ge_ge (1:ℝ) ((D+1)/(1/θ-β))
  refine ⟨L,hL,?_⟩
  rw [mul_comm, ← div_le_iff₀ hgap]
  exact hL'.trans (by nlinarith)

theorem equilibrium_comparison {A D K θ β W E U : ℝ}
    (hA : 0 < A) (_hK : 0 < K) (hsmall : A * exp (-U) ≤ K/2)
    (hgap : (D+1)*U ≤ (1/θ-β)*E) (hw : W ≤ β*E) :
    A * exp (-E/θ) ≤ K/2 * exp (-D*U-W) := by
  have he : -E/θ ≤ -U+(-D*U-W) := by
    rw [neg_div, div_eq_inv_mul]
    rw [one_div] at hgap
    linarith
  calc
    _ ≤ A * exp (-U+(-D*U-W)) := by gcongr
    _ = A * exp (-U) * exp (-D*U-W) := by rw [exp_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (exp_pos _).le

theorem hot_gap {A D K θ β W E U P J : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hsmall : A * exp (-U) ≤ K/2)
    (hgap : (D+1)*U ≤ (1/θ-β)*E) (hw : W ≤ β*E) (hW : W ≤ J*U)
    (hp : exp (-D*U) ≤ P) :
    K/2 * exp (-(D+J)*U) ≤ K * P * exp (-W) - A * exp (-E/θ) := by
  have hM := equilibrium_comparison hA hK hsmall hgap hw
  have h₁ : K/2 * exp (-(D+J)*U) ≤ K/2 * exp (-D*U-W) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  rw [le_sub_iff_add_le]
  refine (add_le_add h₁ hM).trans ?_
  rw [sub_eq_add_neg, exp_add]
  calc
    _ = K * exp (-D*U) * exp (-W) := by ring
    _ ≤ _ := by gcongr

theorem scales {k : ℝ} (hk : 0 < k) (hk' : k ≤ 2)
    {t : ℝ} (ht : 1 ≤ t) :
    let R := t^(1/(1+k))
    let U := t^(k/(1+k))
    1 ≤ R ∧ 1 ≤ U ∧ U*R = t ∧ U ≤ R^2 ∧ (R^2)^(k/2) = U := by
  have ht' : 0 < t := by linarith
  dsimp only
  have hk₁ : 1 + k ≠ 0 := by positivity
  refine ⟨one_le_rpow ht (by positivity), one_le_rpow ht (by positivity), ?_, ?_, ?_⟩
  · rw [← Real.rpow_add ht', ← add_div, add_comm k 1, div_self hk₁, Real.rpow_one]
  · rw [← Real.rpow_mul_natCast ht'.le]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right hk' (by positivity)
  · rw [← Real.rpow_mul_natCast ht'.le, ← Real.rpow_mul ht'.le]
    congr 1
    push_cast
    ring

end
end Column
