-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandData
public import Column.Power

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {m c q A d D : ℝ}

theorem equilibrium_cut (hm : 0 < m) (hd : 0 < d) (q : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ E ∈ shellBand A, barometric m 1 1 E ≤ d*A^(-q) := by
  let u := (1/2:ℝ)
  have hu : 0 < u := by norm_num [u]
  have he := equilibrium_small one_pos one_pos hm q (div_pos hd (Real.rpow_pos_of_pos hu (-q)))
  have ht : Tendsto (fun A : ℝ => u*A) atTop atTop :=
    tendsto_id.const_mul_atTop hu
  filter_upwards [ht.eventually he,eventually_gt_atTop (0:ℝ)] with A hA hpos
  intro E hE
  have hh : 2*(u*A)^2 ≤ E := by unfold u; nlinarith [hE.1,sq_nonneg A]
  refine (hA E hh).trans_eq ?_
  rw [Real.mul_rpow hu.le hpos.le,← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu _).ne']

theorem power_cut (hq : 0 < q) (hc : 0 < c) (hm : 0 < m) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ A : ℝ in atTop, ∀ E ∈ shellBand A,
      barometric m 1 1 E ≤ d*A^(-q) ∧ exp 4*(d*A^(-q)) ≤ c*(1+2*E)^(-q/2) := by
  let d := c*9^(-q/2)/exp 4
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [equilibrium_cut hm hd q,eventually_ge_atTop (1:ℝ)] with A hM hA
  intro E hE
  refine ⟨hM E hE,?_⟩
  have ha : 0 < A := by linarith
  have h1 : 0 < 1+2*E := by nlinarith [hE.1]
  have h2 : 1+2*E ≤ 9*A^2 := by nlinarith [hE.2]
  have he := Real.rpow_le_rpow_of_nonpos h1 h2 (by linarith : -q/2 ≤ 0)
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul ha.le,
    show (↑(2:ℕ) : ℝ)*(-q/2) = -q by push_cast; ring] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hc.le)
  unfold d
  rw [← mul_assoc,mul_div_cancel₀ _ (Real.exp_pos _).ne',mul_assoc]

theorem power_parameters (hq : 0 < q) (hc : 0 < c) (hm : 0 < m) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∃ A l : ℝ,
      t ≤ A ∧ 0 < l ∧ t*D ≤ (4-3)*A ∧ C*t^(5-q) ≤ l*(A^3*A^2) ∧
        ∀ E ∈ shellBand A, barometric m 1 1 E ≤ l ∧
          exp 4*l ≤ c*(1+2*E)^(-q/2) := by
  obtain ⟨d,hd,h⟩ := power_cut hq hc hm
  obtain ⟨R,hf⟩ := eventually_atTop.mp h
  obtain ⟨L,hL,hD,hR⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop D).and (eventually_ge_atTop R))).exists
  have hLp : 0 < L := zero_lt_one.trans_le hL
  refine ⟨d*L^(5-q),by positivity,fun t ht => ?_⟩
  have ht' := zero_lt_one.trans_le ht
  let A := L*t
  have hA : t ≤ A := le_mul_of_one_le_left ht'.le hL
  have hbig : L ≤ A := le_mul_of_one_le_right hLp.le ht
  have hpos : 0 < A := ht'.trans_le hA
  refine ⟨A,d*A^(-q),hA,by positivity,?_,?_,?_⟩
  · calc
      _ ≤ t*L := mul_le_mul_of_nonneg_left hD ht'.le
      _ = _ := by unfold A; ring
  · rw [mul_assoc d,← Real.mul_rpow hLp.le ht'.le,
      sub_eq_add_neg,Real.rpow_add hpos,show A^(5:ℝ) = A^(5:ℕ) by norm_cast]
    exact le_of_eq (by unfold A; ring)
  · exact hf A (hR.trans hbig)

end
end Column.HTheorem
