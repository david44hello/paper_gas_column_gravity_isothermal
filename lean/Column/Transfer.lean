-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Screen

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {κ g : ℝ} {q : Cell} {f : Gas} {b : Factor}
    {fs : ℕ → Gas} {bs : ℕ → Factor}

theorem integrate_limit {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F : α → ℝ≥0∞} {G : ℕ → α → ℝ≥0∞} {C : ℝ≥0∞} (hm : ∀ i, Measurable (G i))
    (hl : ∀ᵐ z ∂μ, F z ≤ liminf (fun i => G i z) atTop)
    (hb : ∀ i, (∫⁻ z, G i z ∂μ) ≤ C) : (∫⁻ z, F z ∂μ) ≤ C := by
  refine (lintegral_mono_ae hl).trans ((lintegral_liminf_le hm).trans ?_)
  exact (liminf_le_liminf (u := fun _ : ℕ => C) (f := atTop) (Eventually.of_forall hb)).trans_eq
    tendsto_const_nhds.liminf_eq

theorem test_meas (hf : Admissible f b) (q : Cell) (g κ : ℝ) (n : ℕ) :
    Measurable (fun u => ENNReal.ofReal (probe q g κ n u * pairMass f q u.1)) := by
  have hm : Measurable (fun u : Shots => pairMass f q u.1) :=
    (mass_meas hf).comp (record_meas.comp (measurable_const.prodMk measurable_id))
  exact ENNReal.measurable_ofReal.comp ((probe_cont q g κ n).measurable.mul hm)

theorem hard_le_tests (hf : Admissible f full) (q : Cell) (g : ℝ) (hκ : 0 < κ)
    {C : ℝ≥0∞} (hc : ∀ n, testPair f q (probe q g κ n) ≤ C) :
    atCell (counted g κ f full) q ≤ C := by
  apply integrate_limit shots (fun n => test_meas hf q g κ n) _ hc
  refine ae_of_all _ fun u => ?_
  simp only [counted,cut]
  split_ifs with hh
  · refine le_liminf_of_le (h := ?_)
    filter_upwards [probe_covers q hκ u hh] with n hn
    simp [hn, intensity, full, record, ENNReal.ofReal_mul (show 0 ≤ speed u.1 from norm_nonneg _)]
  simp

theorem test_point (hf : Admissible f b) (hκ : 0 < κ) (g : ℝ) (n : ℕ)
    (hb : ∀ r ∈ Ioc (0:ℝ) ((n:ℝ)+1), 1/2 ≤ b q r) (u : Shots) :
    ENNReal.ofReal (probe q g κ n u * pairMass f q u.1) ≤
      2 * (ENNReal.ofReal (speed u.1)*counted g (κ/2) f b (record (q,u))) := by
  by_cases hi : κ/2 ≤ highest g (record (q,u))
  · unfold counted cut
    rw [ite_eq_left hi]
    by_cases hu : speed u.1 ≤ (n:ℝ)+1
    · have hr : 0 ≤ speed u.1 := norm_nonneg _
      have hm := nonneg_pair hf q u.1
      have hp := mul_le_mul_of_nonneg_right (probe_le q g κ n u) hm
      rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      refine hp.trans ?_
      rcases hr.eq_or_lt with he|he
      · rw [← he, zero_mul, zero_mul, mul_zero]
      change _ ≤ 2 * (speed u.1 * (b q (speed u.1) * pairMass f q u.1))
      linarith only [mul_le_mul_of_nonneg_right (hb _ ⟨he,hu⟩) (mul_nonneg hr hm)]
    simp [probe_zero q g κ n u (not_le.mp hu).le]
  simp [probe_below q hκ n u (not_le.mp hi)]

theorem test_le (hf : Admissible f b) (hκ : 0 < κ) (g : ℝ) (n : ℕ)
    (hb : ∀ r ∈ Ioc (0:ℝ) ((n:ℝ)+1), 1/2 ≤ b q r) :
    testPair f q (probe q g κ n) ≤ 2 * atCell (counted g (κ/2) f b) q := by
  unfold atCell
  rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  exact lintegral_mono (test_point hf hκ g n hb)

theorem cell_pass (hf : Admissible f full) (hs : ∀ i, Admissible (fs i) (bs i))
    (hn : narrowAt q f fs) (hb : recovers q bs) (g : ℝ) (hκ : 0 < κ) :
    atCell (counted g κ f full) q ≤
      liminf (fun i => 2 * atCell (counted g (κ/2) (fs i) (bs i)) q) atTop := by
  apply hard_le_tests hf q g hκ
  intro n
  rw [← (hn _ (probe_cont q g κ n) (probe_bound q g κ n)).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hb ((n:ℝ)+1) (by positivity)] with i hi
  exact test_le (hs i) hκ g n hi

end
end Column.Mirror
