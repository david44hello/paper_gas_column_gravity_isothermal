-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightWeight

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem survival_scalar {a m d D : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hd : d ∈ Icc (0:ℝ) D) (hD : 2 ≤ D) :
    let S := 1-a*exp (-m*d)/(1-(1-a)*exp (-m*D))
    1-a/(1-exp (-2*m)) ≤ S ∧ S < 1 ∧ S ≤ m*D/a := by
  dsimp only
  have ha0 : 0 < a := ha.1
  have hD0 : 0 < D := by linarith only [hD]
  have h2 : exp (-2*m) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    linarith only [hm]
  have hED : exp (-m*D) ≤ exp (-2*m) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hD hm.le]
  have hEd : exp (-m*d) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) hd.1
  have hcomp : exp (-m*D) ≤ exp (-m*d) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hd.2 (neg_nonpos.mpr hm.le)
  have hden : a ≤ 1-(1-a)*exp (-m*D) := by
    linarith only [mul_le_mul_of_nonneg_left (hED.trans h2.le)
      (sub_nonneg.mpr ha.2)]
  have hpos : 0 < 1-(1-a)*exp (-m*D) := ha0.trans_le hden
  have hden2 : 1-exp (-2*m) ≤ 1-(1-a)*exp (-m*D) := by
    linarith only [hED, mul_pos ha0 (Real.exp_pos (-m*D))]
  refine ⟨?_, ?_, ?_⟩
  · apply sub_le_sub_left
    apply (div_le_div_iff₀ hpos (sub_pos.mpr h2)).mpr
    have hnum : a * exp (-m*d) ≤ a := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hEd ha0.le
    exact mul_le_mul hnum hden2 (sub_pos.mpr h2).le ha0.le
  · exact sub_lt_self _ (div_pos (mul_pos ha0 (Real.exp_pos _)) hpos)
  · calc
      1-a*exp (-m*d)/(1-(1-a)*exp (-m*D))
          ≤ (1-exp (-m*D))/(1-(1-a)*exp (-m*D)) := by
            apply (le_div_iff₀ hpos).mpr
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
            linarith only [mul_le_mul_of_nonneg_left hcomp ha0.le]
      _ ≤ m*D/a := by
            apply (div_le_div_iff₀ hpos ha0).mpr
            have hnum : 1-exp (-m*D) ≤ m*D := by
              linarith only [Real.add_one_le_exp (-m*D)]
            exact mul_le_mul hnum hden ha0.le (mul_pos hm hD0).le

end
end Column.Slab
