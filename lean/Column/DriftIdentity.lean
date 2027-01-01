-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Tactic

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

theorem drift_unique {u w : V} {m M : ℝ} (hm : 0 < m) (hu : u 0 = 0) (hw : w 0 = 0)
    (hs : ∀ a : V, a 0 = 0 → m*(‖u-a‖^2/2) ≤ M + m*(‖w-a‖^2/2)) :
    u = w := by
  by_contra hne
  have hx : 0 < m * ‖u-w‖^2 := mul_pos hm (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  obtain ⟨n,hn⟩ := exists_nat_gt (M/(m*‖u-w‖^2))
  let a := w - (n:ℝ) • (u-w)
  have ha : a 0 = 0 := by
    simp [a,PiLp.sub_apply, PiLp.smul_apply, hu, hw]
  have h1 : w-a = (n:ℝ) • (u-w) := sub_sub_cancel _ _
  have h2 : u-a = (1+(n:ℝ)) • (u-w) := by
    rw [add_smul,one_smul]
    unfold a
    abel
  have h := hs a ha
  rw [h1,h2,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1+n),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ n)] at h
  linarith only [h,(div_lt_iff₀ hx).mp hn,hx]

end
end Column.Isolated
