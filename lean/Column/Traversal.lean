-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Loss

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def profile (p s : ℝ) : ℝ := (|s|+1)^(-decay p)
def both (p a u : ℝ) : ℝ := profile p (a*u) + profile p (a*(2*a-u))
def charge (p S : ℝ) : ℝ :=
  2 * lossConstant p S * ∫ s in Ioi (0:ℝ), profile p s

theorem prof_nonneg (p s : ℝ) : 0 ≤ profile p s := by
  unfold profile
  positivity

theorem prof_cont (p : ℝ) : Continuous (profile p) := by
  unfold profile
  exact (continuous_id.abs.add continuous_const).rpow_const (fun s => Or.inl (by change |s| + 1 ≠ 0; positivity))

theorem prof_int {p : ℝ} (hp : 6 < p) :
    IntegrableOn (profile p) (Ioi 0) := by
  have h : -decay p < -1 := by unfold decay; linarith
  apply (integrableOn_add_rpow_Ioi_of_lt h (by norm_num : -(1:ℝ)<0)).congr_fun
    _ measurableSet_Ioi
  intro s hs
  simp [profile, abs_of_pos (show 0 < s from hs)]

theorem charge_nonneg {p S : ℝ} (hS : 0 ≤ S) : 0 ≤ charge p S :=
  mul_nonneg (mul_nonneg (by norm_num) (lossConstant_nonneg hS))
    (integral_nonneg (prof_nonneg p))

theorem both_le {p a : ℝ} (hp : 6 < p) (ha : 1 ≤ a) :
    (∫ u in (0:ℝ)..2*a, both p a u) ≤
      2 * (a⁻¹ * ∫ s in Ioi (0:ℝ), profile p s) := by
  have ha' : 0 < a := by linarith
  have hc := prof_cont p
  have h₁ : Continuous (fun u => profile p (a*u)) := by fun_prop
  have h₂ : Continuous (fun u => profile p (a*(2*a-u))) := by fun_prop
  have hr : (∫ u in (0:ℝ)..2*a, profile p (a*(2*a-u))) =
      ∫ u in (0:ℝ)..2*a, profile p (a*u) := by
    simpa using intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*a)
      (fun u => profile p (a*u)) (2*a)
  unfold both
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    hr, ← two_mul, intervalIntegral.integral_comp_mul_left (profile p) ha'.ne',
    smul_eq_mul, mul_zero, intervalIntegral.integral_of_le (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_set (prof_int hp) (Eventually.of_forall (prof_nonneg p))
  exact Eventually.of_forall fun _ hu => hu.1

theorem height_bound {g p a u : ℝ} (hg : 0 < g) (hp : 6 < p) (hu : u ∈ Icc 0 (2*a)) :
    (1+2*g*height g a u)^(-decay p) ≤ both p a u := by
  have id : 2*g*height g a u = u*(2*a-u) := by unfold height; field_simp
  have hd : -decay p ≤ 0 := by unfold decay; linarith
  have ha : 0 ≤ a := by linarith [hu.1, hu.2]
  rw [id, both]
  by_cases h : u ≤ a
  · apply le_add_of_le_of_nonneg _ (prof_nonneg _ _)
    unfold profile
    rw [abs_of_nonneg (mul_nonneg ha hu.1)]
    exact rpow_le_rpow_of_nonpos (by nlinarith [hu.1])
      (by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr h)]) hd
  · apply le_add_of_nonneg_of_le (prof_nonneg _ _)
    unfold profile
    rw [abs_of_nonneg (mul_nonneg ha (sub_nonneg.mpr hu.2))]
    exact rpow_le_rpow_of_nonpos (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hu.2)])
      (by nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hu.2)]) hd

end
end Column
