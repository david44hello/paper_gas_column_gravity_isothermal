-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TransportData
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma exponential_domination {m n s : ℝ} (hm : 0 < m)
    (hn : n ∈ Ioo (m/2) (2*m)) (hs : 0 < s) :
    ‖|n*exp (-n*s) - m*exp (-m*s)|‖ ≤ 4*m*exp (-(m/2)*s) := by
  have hterm (t : ℝ) (ht : m/2 ≤ t) (ht' : t ≤ 2*m) :
      ‖t*exp (-t*s)‖ ≤ 2*m*exp (-(m/2)*s) := by
    have ht0 : 0 ≤ t := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (exp_pos _).le)]
    exact mul_le_mul ht'
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) hs.le))
      (exp_pos _).le (by positivity)
  rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (hterm n hn.1.le hn.2.le)
    (hterm m (by linarith) (by linarith))).trans ?_
  exact le_of_eq (by ring)

theorem exponential_L1 {m : ℝ} (hm : 0 < m) :
    Tendsto (fun n : ℝ => ∫ s in Ioi (0:ℝ), |n*exp (-n*s) - m*exp (-m*s)|) (𝓝 m) (𝓝 0) := by
  have hi : Integrable (fun s : ℝ => exp (-(m/2)*s))
      (volume.restrict (Ioi (0:ℝ))) :=
    flight_int (half_pos hm)
  have h : Tendsto
      (fun n : ℝ => ∫ s in Ioi (0:ℝ), |n*exp (-n*s) - m*exp (-m*s)|)
      (𝓝 m) (𝓝 (∫ _s in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ => 4*m*exp (-(m/2)*s)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      have hc : Continuous (fun s : ℝ => |n*exp (-n*s) - m*exp (-m*s)|) := by
        fun_prop
      exact hc.aestronglyMeasurable
    · have he : ∀ᶠ n in 𝓝 m, n ∈ Ioo (m/2) (2*m) :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [he] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact exponential_domination hm hn hs
    · exact hi.const_mul (4*m)
    · refine Eventually.of_forall fun s => ?_
      have hc : Continuous (fun n : ℝ => |n*exp (-n*s) - m*exp (-m*s)|) := by
        fun_prop
      simpa only [sub_self, abs_zero] using (hc.tendsto m)
  simpa only [integral_zero] using h

end
end Column.Slab
