-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Exchange

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

theorem iterate_counts {N : ℝ → ℝ} {A L M : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hb : ∀ κ ∈ Ioc (0:ℝ) 1, N κ ≤ M)
    (hs : ∀ κ ∈ Ioc (0:ℝ) 1, N κ ≤ A*(L / sqrt κ) + (1/4)*N (κ/4)) :
    ∀ κ ∈ Ioc (0:ℝ) 1, N κ ≤ 2*A*(L / sqrt κ) := by
  have hiter : ∀ n : ℕ, ∀ κ ∈ Ioc (0:ℝ) 1,
      N κ ≤ 2*A*(L / sqrt κ) + (1/4 : ℝ)^n*M := by
    intro n
    induction n with
    | zero =>
      intro κ hκ
      rw [pow_zero, one_mul]
      exact (hb κ hκ).trans (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      intro κ hκ
      have hκ' : κ/4 ∈ Ioc (0:ℝ) 1 :=
        ⟨div_pos hκ.1 (by norm_num), by linarith [hκ.2]⟩
      have hfour : sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2^2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      have hsqrt : sqrt (κ/4) = sqrt κ / 2 := by
        rw [Real.sqrt_div hκ.1.le, hfour]
      have hscale : L / sqrt (κ/4) = 2 * (L / sqrt κ) := by
        rw [hsqrt]
        have hpos : 0 < sqrt κ := Real.sqrt_pos.2 hκ.1
        field_simp
      calc
        N κ ≤ A*(L / sqrt κ) + (1/4)*N (κ/4) := hs κ hκ
        _ ≤ A*(L / sqrt κ) +
            (1/4)*(2*A*(L / sqrt (κ/4)) + (1/4 : ℝ)^n*M) :=
          add_le_add (le_refl _)
            (mul_le_mul_of_nonneg_left (ih (κ/4) hκ') (by norm_num))
        _ = 2*A*(L / sqrt κ) + (1/4 : ℝ)^(n+1)*M := by
          rw [hscale, pow_succ]
          ring
  intro κ hκ
  have hp : Tendsto (fun n : ℕ => (1/4 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc : Tendsto (fun _ : ℕ => 2*A*(L / sqrt κ)) atTop
      (𝓝 (2*A*(L / sqrt κ))) := tendsto_const_nhds
  have hlim : Tendsto
      (fun n : ℕ => 2*A*(L / sqrt κ) + (1/4 : ℝ)^n*M)
      atTop (𝓝 (2*A*(L / sqrt κ))) := by
    simpa only [zero_mul, add_zero] using hc.add (hp.mul_const M)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall fun n => hiter n κ hκ)

end
end Column.Mirror
