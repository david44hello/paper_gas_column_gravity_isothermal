-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

theorem delay_decay {J : ℝ → ℝ} (hm : Measurable J) (hp : ∀ s, 0 ≤ J s)
    {t : ℕ → ℝ} (hb : ∀ n : ℕ, (∫⁻ s in Icc (t n - ((n:ℝ)+1)) (t n),
      ENNReal.ofReal (J s)) ≤ ENNReal.ofReal ((1/2:ℝ)^n)) :
    ∀ᵐ s : ℝ, 0 < s → Tendsto (fun n => J (t n - s)) atTop (𝓝 0) := by
  let G (n : ℕ) := (Icc (t n - ((n:ℝ)+1)) (t n)).indicator
    (fun s => ENNReal.ofReal (J s))
  let F (n : ℕ) (s : ℝ) := G n (t n-s)
  have hg (n : ℕ) : Measurable (G n) := hm.ennreal_ofReal.indicator measurableSet_Icc
  have hf (n : ℕ) : Measurable (F n) :=
    (hg n).comp (measurable_const.sub measurable_id)
  have hh (n : ℕ) : (∫⁻ s, F n s) ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
    refine ((Measure.measurePreserving_sub_left volume (t n)).lintegral_comp (hg n)).trans_le ?_
    unfold G
    rw [lintegral_indicator measurableSet_Icc]
    exact hb n
  have hfin : (∫⁻ s, ∑' n, F n s) < ⊤ := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    refine (tsum_le_tsum (f := fun n => ∫⁻ s, F n s)
      (g := fun n => ENNReal.ofReal ((1/2:ℝ)^n)) hh).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hf) hfin.ne] with s hs hs'
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs.ne)
  rw [ENNReal.toReal_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)] with n hn
  have he : t n-s ∈ Icc (t n-((n:ℝ)+1)) (t n) := ⟨by linarith,by linarith⟩
  simp only [Function.comp_apply,F,G,indicator_of_mem he,ENNReal.toReal_ofReal (hp _)]

end
end Column.WallDecay
