-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandData
public import Column.HotEstimates

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

private lemma stretched_comparison {k m c B : ℝ} (hk : 0 < k) (hk' : k < 2)
    (hm : 0 < m) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, let U := t^(k/(1+k))
    let A := t^(1/(1+k))
    exp (-U) ≤ c ∧
      ∀ E ∈ shellBand A, barometric m 1 1 E ≤ c*exp (-B*U) := by
  have hF := factor_pos hm
  have hu := tendsto_rpow_atTop (show 0 < k/(1+k) by positivity)
  have he := tendsto_exp_neg_atTop_nhds_zero.comp hu
  have hr := tendsto_rpow_atTop (show 0 < (2-k)/(1+k) by
    exact div_pos (sub_pos.mpr hk') (by positivity))
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (Iic_mem_nhds hc),
    he.eventually (Iic_mem_nhds (div_pos hc hF)),hr.eventually (eventually_ge_atTop (B+1))]
    with t ht hv' hsmall hR
  refine ⟨hv',fun E hE => ?_⟩
  let U := t^(k/(1+k))
  have h₀ : (B+1)*U ≤ E := by
    refine (mul_le_mul_of_nonneg_right hR (Real.rpow_pos_of_pos ht (k/(1+k))).le).trans ?_
    rw [← Real.rpow_add ht]
    refine le_trans ?_ hE.1
    rw [← Real.rpow_mul_natCast ht.le,
      show (2-k)/(1+k) + k/(1+k) = 1/(1+k)*(↑(2:ℕ):ℝ) by push_cast; ring]
  have h₁ : factor m * exp (-U) ≤ c := (le_div_iff₀' hF).mp hsmall
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos (-B*U)).le
  rw [mul_assoc,← Real.exp_add] at h₂
  simp only [barometric,mul_one,div_one]
  exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h₀])) hF.le) h₂

theorem tune_stretched {k d c m D : ℝ} (hk : 0 < k) (hk' : k < 2)
    (hd : 0 < d) (hc : 0 < c) (hm : 0 < m) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∃ A K l : ℝ,
      1 ≤ A ∧ 3 ≤ K ∧ 0 < l ∧ t*D ≤ (K-3)*A ∧
        exp (-C*t^(k/(1+k))) ≤ l*(A^3*(1:ℝ)^2) ∧
        ∀ E ∈ shellBand A, barometric m 1 1 E ≤ l ∧
          exp K*l ≤ c*exp (-d*E^(k/2)) := by
  let B := D+3+d*4^(k/2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),stretched_comparison (B := B) hk hk' hm hc]
    with t ht hs
  let U := t^(k/(1+k))
  let A := t^(1/(1+k))
  obtain ⟨hA,hU,hT,-,hpow⟩ := scales hk hk'.le ht
  have hU' : 1 ≤ U := hU
  have hA' : 1 ≤ A := hA
  have hdU := mul_nonneg hD (zero_le_one.trans hU')
  refine ⟨A,(D+3)*U,c*exp (-B*U),hA,by linarith only [hU',hdU],by positivity,?_,?_,?_⟩
  · calc
      t*D = (D*U)*A := by rw [mul_comm t,mul_assoc D]; exact congrArg (D*·) hT.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hU']) (zero_le_one.trans hA')
  · have hv := mul_le_mul_of_nonneg_left (show exp (-U) ≤ c from hs.1)
      (Real.exp_pos (-B*U)).le
    rw [← exp_add,show -B*U + -U = -(B+1)*U by ring] at hv
    refine hv.trans ?_
    rw [mul_comm _ c,one_pow,mul_one]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA')
  · intro E hE
    refine ⟨hs.2 E hE,?_⟩
    have hE' : 0 ≤ E := (sq_nonneg _).trans hE.1
    have hp := Real.rpow_le_rpow hE' hE.2 (by positivity : 0 ≤ k/2)
    rw [Real.mul_rpow (by norm_num) (by positivity),hpow] at hp
    rw [mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.exp_le_exp.mpr
    change E^(k/2) ≤ 4^(k/2)*U at hp
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hp hd.le]

end
end Column.HTheorem
