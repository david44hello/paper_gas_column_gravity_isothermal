-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.UniformWeight

@[expose] public section
namespace Column.Weights
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {l b c u x y : ℝ}

theorem increment (hu : u < 1) (hy : 0 < y) (hyx : y ≤ x) :
    x^u - y^u ≤ (x-y)*y^(u-1) := by
  have hx := hy.trans_le hyx
  have h := Real.rpow_le_rpow_of_nonpos hy hyx (sub_nonpos.mpr hu.le)
  have hx' : x*x^(u-1) = x^u := by rw [Real.rpow_sub_one hx.ne',mul_div_cancel₀ _ hx.ne']
  have hy' : y*y^(u-1) = y^u := by rw [Real.rpow_sub_one hy.ne',mul_div_cancel₀ _ hy.ne']
  rw [sub_mul,hy']
  gcongr
  exact hx'.symm.le.trans (mul_le_mul_of_nonneg_left h hx.le)

theorem small_increment (hc : 0 < c) (hu : u < 1)
    (T : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ s ∈ Icc (t-T) t, (1+c*t)^u ≤ (1+c*s)^u + 1 := by
  have hlim : Tendsto (fun z : ℝ => c*T*z^(u-1)) atTop (𝓝 0) := by
    rw [show u-1 = -(1-u) by ring]
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hu)).const_mul (c*T)
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (T+B/c)] with t ht ht' s hs
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hsB : B ≤ 1+c*s := by
    have hi : B/c ≤ s := by linarith [hs.1]
    linarith [(div_le_iff₀ hc).mp hi]
  have hi := increment hu (show 0 < 1+c*s by positivity)
    (show 1+c*s ≤ 1+c*t by nlinarith [hs.2])
  have hd : 1+c*t-(1+c*s) ≤ c*T := by nlinarith [hs.1]
  have he := (hi.trans (mul_le_mul_of_nonneg_right hd
    (Real.rpow_nonneg (by positivity) _))).trans (hB _ hsB).le
  linarith

theorem fast_slow (hl : 0 < l) (hb : 0 < b) (hc : 0 < c) :
    slow (fastWeight l b c) 7 := by
  intro R hR
  have hr : 0 < R := by linarith
  let D := max (exp b) (R^(7:ℝ)*exp (b*R^l))
  have hD : 1 ≤ D := (Real.one_le_exp_iff.mpr hb.le).trans (le_max_left _ _)
  have hD' : 0 < D := by linarith
  refine ⟨D,hD,fun T hT => ?_⟩
  let u := l/(1+l)
  have hu : u < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  filter_upwards [small_increment hc hu T,eventually_ge_atTop T] with t ht ht'
  have ht0 : 0 ≤ t := by linarith
  refine ⟨exp (b*(1+c*t)^u),by positivity,?_,?_⟩
  · intro r hr'
    have hr0 : 0 < r := by linarith [hr'.1]
    have hh : max (r^l) ((1+c*t)^u) ≤ R^l+(1+c*t)^u :=
      max_le ((Real.rpow_le_rpow hr0.le hr'.2 hl.le).trans
        (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_left (by positivity))
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hb.le)
    rw [mul_add,exp_add] at he
    refine (mul_le_mul (Real.rpow_le_rpow hr0.le hr'.2 (by norm_num : (0:ℝ) ≤ 7)) he
      (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  intro s hs r hr'
  have hr0 : 0 < r := by linarith
  have hh : (1+c*t)^u ≤ max (r^l) ((1+c*s)^u) + 1 :=
    (ht s hs).trans (add_le_add_left (le_max_right _ _) 1)
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hb.le)
  rw [mul_add,mul_one,exp_add,mul_comm _ (exp b)] at he
  unfold fastWeight
  rw [mul_comm _ (r^(7:ℝ)),mul_left_comm D]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end
end Column.Weights
