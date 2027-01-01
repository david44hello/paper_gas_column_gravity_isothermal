-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem
public import Column.ShapeRates

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Versions Rates

private lemma critical_log_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ t u : ℝ, 2 ≤ u → u ≤ t →
      0 < correction 5 u ∧ correction 5 u ≤ D * log t := by
  obtain ⟨D, hD, h⟩ :=
    Rates.correction_bound (k := 0) (Q := 5) 5 le_rfl (by norm_num)
  refine ⟨D, hD, ?_⟩
  intro t u hu hut
  refine ⟨(h u hu).1, ?_⟩
  have hc : correction 5 u ≤ D * log u := by
    simpa [Rates.scale] using (h u hu).2
  exact hc.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith) hut) hD.le)

private lemma critical_profile_meas {q x u : ℝ} (hq : 5 ≤ q)
    (hx : 0 < x) (hu : 2 ≤ u) :
    Measurable (Rates.profile 1 q x u) := by
  obtain ⟨A, _, hA⟩ :=
    Rates.profile_integral (g := 1) (θ := 1) (k := 0) (q := q) (r := x)
      (by norm_num) (by norm_num) (by linarith) hx (by linarith)
  exact (hA u hu).meas

private lemma critical_time_bound {t s x : ℝ} (ht : 4 ≤ t)
    (hs : -(t/2) ≤ s) (hx : 0 < x) :
    (t+s)^(-x) ≤ (2:ℝ)^x * t^(-x) := by
  have ht0 : 0 < t := by linarith
  calc
    (t+s)^(-x) ≤ (t/2)^(-x) := by
      apply Real.rpow_le_rpow_of_nonpos <;> linarith
    _ = (2:ℝ)^x * t^(-x) := by
      rw [Real.div_rpow ht0.le (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]

theorem critical_envelope {f : Gas} {m α p : ℝ} (hf : Global f 1 1 α p)
    (hu : Pointwise f 1 1 m p 5) :
    ∃ r B C : ℝ, 5 < r ∧ 0 < B ∧ 0 < C ∧
      ∀ t : ℝ, 4 ≤ t → ∀ s : ℝ, -(t/2) ≤ s → s ≤ 0 →
      ∀ᵐ z ∂space,
        |errorAt f m 1 1 (t+s) z / massScale p 5 t| ≤
          B / log t * weight 1 1 5 z + C * weight 1 1 r z := by
  obtain ⟨r, hr, _, K, hK, hbound⟩ := hu.heavy le_rfl
  obtain ⟨D, hD, hcorr⟩ := critical_log_bound
  have hx : 0 < p-5 := by linarith [hf.power]
  refine ⟨r, K * (2:ℝ)^(p-5), K * (2:ℝ)^(p-5) * D,
    hr, by positivity, by positivity, ?_⟩
  intro t ht s hs hs0
  have ht0 : 0 < t := by linarith
  have hts : 2 ≤ t+s := by linarith
  have hlog : 0 < log t := Real.log_pos (by linarith)
  have hpow := critical_time_bound ht hs hx
  obtain ⟨hcpos, hcle⟩ := hcorr t (t+s) hts (by linarith)
  have hm : Measurable (fun E : ℝ =>
      K * (Rates.profile 1 5 (p-5) (t+s) E +
        correction 5 (t+s) * Rates.profile 1 r (p-5) (t+s) E)) := by
    exact measurable_const.mul
      ((critical_profile_meas (q := 5) le_rfl hx hts).add
        (measurable_const.mul (critical_profile_meas hr.le hx hts)))
  have hb := Shape.product_bound hf (show 0 ≤ t+s by linarith)
    hm (hbound (t+s) hts)
  filter_upwards [Shape.space_pos, hb] with z hz hze
  have hw (q : ℝ) : 0 ≤ weight 1 1 q z := by
    unfold weight energy
    positivity
  have hprof (q : ℝ) :
      Rates.profile 1 q (p-5) (t+s) (energy 1 z.1 z.2) ≤
        weight 1 1 q z * ((2:ℝ)^(p-5) * t^(-(p-5))) := by
    exact (Shape.profile_le (g := 1) (θ := 1) (v := z.2)
      (by norm_num) (by norm_num) hz hts q hx).trans
        (mul_le_mul_of_nonneg_left hpow (hw q))
  have hsecond :
      correction 5 (t+s) * Rates.profile 1 r (p-5) (t+s)
          (energy 1 z.1 z.2) ≤
        (D * log t) * (weight 1 1 r z * ((2:ℝ)^(p-5) * t^(-(p-5)))) := by
    exact (mul_le_mul_of_nonneg_left (hprof r) hcpos.le).trans
      (mul_le_mul_of_nonneg_right hcle (mul_nonneg (hw r) (by positivity)))
  have hmass : massScale p 5 t = t^(-(p-5)) * log t := by
    simp [massScale]
  have hmasspos : 0 < t^(-(p-5)) * log t := by positivity
  rw [hmass, abs_div, abs_of_pos hmasspos, div_le_iff₀ hmasspos]
  calc
    |errorAt f m 1 1 (t+s) z| ≤
        K * (weight 1 1 5 z * ((2:ℝ)^(p-5) * t^(-(p-5))) +
          (D * log t) * (weight 1 1 r z * ((2:ℝ)^(p-5) * t^(-(p-5))))) :=
      hze.2.trans (mul_le_mul_of_nonneg_left
        (add_le_add (hprof 5) hsecond) hK.le)
    _ = _ := by
      field_simp

end
end Column.Ancient
