-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShortCompact

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {g m e₀ T ε : ℝ} {f : Gas}

theorem soft_point {x y K R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 2 ≤ K) (hr : 0 < R) :
    ENNReal.ofReal ((1+x)*min 1 (((1+x)/R)^((3:ℝ)/4))*y) ≤
      ENNReal.ofReal (K*(K/R)^((3:ℝ)/4))*ENNReal.ofReal y +
        2 * (if K ≤ 1+x then ENNReal.ofReal (x*y) else 0) := by
  have hK : 0 < K := by linarith
  split_ifs with h
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ hy
    exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans (by linarith)
  rw [mul_zero,add_zero,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hy
  apply mul_le_mul (le_of_not_ge h) _ (by positivity) hK.le
  exact (min_le_right _ _).trans (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (le_of_not_ge h) hr.le) (by norm_num))

theorem soft_small (h : Data f g m e₀) (hg : 0 < g) (ht : 0 ≤ T)
    (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc (0:ℝ) T, soft g R (val f t) ≤ ENNReal.ofReal ε := by
  obtain ⟨K,hk,htail⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (short_tail h ht (by positivity : 0 < ε/4))).exists
  have hK : 0 < K := by linarith
  have hlim : Tendsto (fun R : ℝ => (K * (K/R)^((3:ℝ)/4))*m) atTop (𝓝 0) := by
    have hv : Tendsto (fun R : ℝ => K/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have he : Continuous (fun u : ℝ => u^((3:ℝ)/4)) := by fun_prop
    simpa [Real.zero_rpow (by norm_num : (3:ℝ)/4 ≠ 0)] using
      ((he.continuousAt.tendsto.comp hv).const_mul K).mul_const m
  filter_upwards [eventually_gt_atTop (0:ℝ),
    hlim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/2))] with R hR hlow t htime
  let A := K * (K/R)^((3:ℝ)/4)
  have ha : 0 < A := by unfold A; positivity
  calc
    soft g R (val f t) ≤ ENNReal.ofReal A * mass (val f t) + 2 * tail g K (val f t) := by
      have hmeas : Measurable (fun z => ENNReal.ofReal A * ENNReal.ofReal (val f t z)) :=
        measurable_const.mul (ENNReal.measurable_ofReal.comp (h.measurable _ htime.1))
      unfold mass tail
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),← lintegral_add_left hmeas]
      apply lintegral_mono_ae
      filter_upwards [positive hg, h.nonneg t htime.1] with z hz hu
      exact soft_point hz hu hk hR
    _ ≤ ENNReal.ofReal (ε/2) + 2 * ENNReal.ofReal (ε/4) := by
      rw [h.mass_eq _ htime.1,← ENNReal.ofReal_mul ha.le]
      exact add_le_add (ENNReal.ofReal_le_ofReal hlow.le) (mul_le_mul_right (htail t htime) 2)
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end
end Column.Isolated
