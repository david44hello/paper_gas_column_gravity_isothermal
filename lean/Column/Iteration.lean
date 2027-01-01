-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.UniformCounts

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {I : Set ℝ} {f : Gas} {b : Factor} {g L C H κ : ℝ}

def portion (C : ℝ) := 1/(4*multiplier C)
def cost (C : ℝ) := 1 / log (1+portion C)
def budget (C : ℝ) := multiplier C * (1 + cost C)

theorem portion_pos (hC : 0 ≤ C) : 0 < portion C :=
  one_div_pos.mpr (mul_pos (by norm_num) (multiplier_pos hC))

theorem cost_pos (hC : 0 ≤ C) : 0 < cost C :=
  one_div_pos.mpr (Real.log_pos (by linarith [portion_pos hC]))

theorem budget_pos (hC : 0 ≤ C) : 0 < budget C :=
  mul_pos (multiplier_pos hC) (add_pos one_pos (cost_pos hC))

theorem length_lower (hL : 1 ≤ L) (hH : 0 ≤ H) (hκ : κ ∈ Ioc (0:ℝ) 1) :
    H ≤ (L+H) / sqrt κ := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hκ.1)).mpr
  exact (mul_le_of_le_one_right hH (Real.sqrt_le_one.mpr hκ.2)).trans (by linarith)

theorem step_quarter (h : Control I f b g L C H) (hg : 0 < g)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hL : 1 ≤ L) (hκ : κ ∈ Ioc (0:ℝ) 1) :
    (number I f b g κ).toReal ≤
      budget C * ((L+H) / sqrt κ) + (1/4) * (number I f b g (κ/4)).toReal := by
  let N := (number I f b g (κ/4)).toReal
  have hv := change_real h.toAdmissible g (κ/4) h.finite h.entropy_finite (portion_pos hC)
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.entropy
  rw [ENNReal.toReal_ofReal hH] at hh
  have hc := mul_le_mul_of_nonneg_left (hh.trans (length_lower hL hH hκ)) (cost_pos hC).le
  have hl : L / sqrt κ ≤ (L+H) / sqrt κ :=
    div_le_div_of_nonneg_right (by linarith) (sqrt_nonneg _)
  refine (one_step h hg hC (by linarith) hκ).trans ?_
  calc
    _ ≤ multiplier C * ((L+H) / sqrt κ + (portion C*N + cost C*((L+H) / sqrt κ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hl (hv.trans
        (add_le_add_right hc _))) (multiplier_pos hC).le
    _ = _ := by
      have ha : multiplier C * portion C = 1/4 := by
        have := multiplier_pos hC
        unfold portion
        field_simp
      unfold budget N
      linear_combination (number I f b g (κ/4)).toReal * ha

theorem controlled (h : Control I f b g L C H) (hg : 0 < g)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hL : 1 ≤ L) (hκ : κ ∈ Ioc (0:ℝ) 1) :
    number I f b g κ ≤ ENNReal.ofReal (2 * budget C * ((L+H) / sqrt κ)) := by
  have hb (r : ℝ) (_ : r ∈ Ioc (0:ℝ) 1) :
      (number I f b g r).toReal ≤ (allRate I f b).toReal :=
    ENNReal.toReal_mono h.finite (total_bound I f b g r)
  have hs := iterate_counts (N := fun r => (number I f b g r).toReal)
    (budget_pos hC).le (show 0 ≤ L+H by linarith) hb
    (fun _ => step_quarter h hg hC hH hL) κ hκ
  have hn := ne_top_of_le_ne_top h.finite (total_bound I f b g κ)
  exact (ENNReal.ofReal_toReal hn).symm.le.trans (ENNReal.ofReal_le_ofReal hs)

end
end Column.Mirror
