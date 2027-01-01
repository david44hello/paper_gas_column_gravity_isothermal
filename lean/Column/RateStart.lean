-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ConeBounds

@[expose] public section
namespace Column.ConeRate
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {p Q D : ℝ} {F : ℝ → ℝ≥0∞}

/-- From the power lower bound valid at all times from one, extend the
stronger late estimate to all times from two. -/
theorem extend_rate (hQ : 5 ≤ Q)
    (hD : 0 < D) (hd : ∀ t : ℝ, 1 ≤ t → ENNReal.ofReal (D*t^(-(p-5))) ≤ F t)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ENNReal.ofReal (C * (if Q = 5 then t^(-(p-Q))*log t else t^(-(p-Q)))) ≤ F t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      ENNReal.ofReal (C * (if Q = 5 then t^(-(p-Q))*log t else t^(-(p-Q)))) ≤ F t := by
  obtain ⟨C,hC,hh⟩ := h
  obtain ⟨T,hTT⟩ := eventually_atTop.1 (hh.and (eventually_ge_atTop 2))
  have htwo := (hTT T le_rfl).2
  have hT := fun t ht' => (hTT t ht').1
  have ht0 : 0 < T := by linarith
  let K := max 1 (log T)
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  let B := min C (D*T^(5-Q)/K)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,fun t ht => ?_⟩
  have h1 : 1 ≤ t := by linarith
  have ht' := zero_lt_one.trans_le h1
  have hl := Real.log_nonneg h1
  rcases le_total T t with hTt|hTt
  · refine le_trans ?_ (hT t hTt)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by split <;> positivity))
  refine le_trans ?_ (hd t h1)
  apply ENNReal.ofReal_le_ofReal
  have hcmp : B*K ≤ D*t^(5-Q) :=
    ((le_div_iff₀ hK).mp (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht' hTt
        (sub_nonpos.mpr hQ)) hD.le)
  have hcase : (if Q = 5 then t^(-(p-Q))*log t else t^(-(p-Q))) ≤ K*t^(-(p-Q)) := by
    split
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((Real.log_le_log ht' hTt).trans
        (le_max_right _ _)) (by positivity)
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left hcase hB.le).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hcmp (by positivity : 0 ≤ t^(-(p-Q)))).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add ht',show 5-Q+ -(p-Q) = -(p-5) by ring]

end
end Column.ConeRate
