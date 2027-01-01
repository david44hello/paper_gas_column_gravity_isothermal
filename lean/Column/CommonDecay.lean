-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TrackDecay

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Versions Rates

private lemma merge_weight_bounds {z : Point} (hz : 0 < z.1)
    {a r d B C : ℝ} (har : a ≤ r) (hd : d ≤ B) (hC : 0 ≤ C) :
    d * weight 1 1 a z + C * weight 1 1 r z ≤ (B+C) * weight 1 1 a z := by
  have he : 0 ≤ energy 1 z.1 z.2 := by
    unfold energy
    positivity
  have hb : 1 ≤ 1 + 2 * energy 1 z.1 z.2 / 1 := by
    linarith
  have hw : 0 ≤ weight 1 1 a z := by
    unfold weight
    exact Real.rpow_nonneg (zero_le_one.trans hb) _
  have hwr : weight 1 1 r z ≤ weight 1 1 a z := by
    unfold weight
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hd hw)
    (mul_le_mul_of_nonneg_left hwr hC)

theorem common_decay {f : Gas} {m α p q : ℝ}
    (hf : Global f 1 1 α p) (hu : Pointwise f 1 1 m p q) :
    ∃ r C : ℝ, 4 < r ∧ 0 < C ∧ ∀ t : ℝ, 4 ≤ t → ∀ s : ℝ,
      -(t/2) ≤ s → s ≤ 0 → ∀ᵐ z ∂space,
        |errorAt f m 1 1 (t+s) z / massScale p q t| ≤ C * weight 1 1 r z := by
  rcases lt_trichotomy q 5 with hq | hq | hq
  · obtain ⟨a, r, B, C, ha, ha', hr, hB, hC, h⟩ := light_envelope hf hq hu
    refine ⟨a, B+C, ha, add_pos hB hC, ?_⟩
    intro t ht s hs _
    have hpow : t ^ (-(5-a)) ≤ 1 := by
      calc
        t ^ (-(5-a)) ≤ t ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 := Real.rpow_zero _
    have hd : B * t ^ (-(5-a)) ≤ B := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hB.le
    filter_upwards [space_pos, h t ht s hs] with z hz he
    exact he.trans (merge_weight_bounds hz (ha'.trans hr).le hd hC.le)
  · subst q
    obtain ⟨r, B, C, hr, hB, hC, h⟩ := critical_envelope hf hu
    have hl : 0 < log 4 := Real.log_pos (by norm_num)
    refine ⟨5, B / log 4 + C, by norm_num, add_pos (div_pos hB hl) hC, ?_⟩
    intro t ht s hs hs'
    have hlt : log 4 ≤ log t := Real.log_le_log (by norm_num) ht
    have hd : B / log t ≤ B / log 4 :=
      div_le_div_of_nonneg_left hB.le hl hlt
    filter_upwards [space_pos, h t ht s hs hs'] with z hz he
    exact he.trans (merge_weight_bounds hz hr.le hd hC.le)
  · obtain ⟨C, hC, h⟩ := heavy_envelope hf hq hu
    refine ⟨q, C, by linarith, hC, ?_⟩
    intro t ht s hs _
    exact h t ht s hs

theorem massScale_zero {p q : ℝ} (hp : 6 < p) (hq : q < p) :
    Tendsto (massScale p q) atTop (𝓝 0) := by
  change Tendsto (fun t : ℝ => massScale p q t) atTop (𝓝 0)
  unfold massScale
  by_cases h : q < 5
  · simp only [ite_eq_left h]
    apply tendsto_rpow_neg_atTop
    linarith
  simp only [ite_eq_right h]
  by_cases he : q = 5
  · simp only [ite_eq_left he]
    have hlog : Tendsto (fun t : ℝ => log t / t ^ (p-5)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (show 0 < p-5 by linarith)).tendsto_div_nhds_zero
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le, div_eq_mul_inv, mul_comm]
  · simp only [ite_eq_right he]
    apply tendsto_rpow_neg_atTop
    exact sub_pos.mpr hq

end
end Column.Ancient
