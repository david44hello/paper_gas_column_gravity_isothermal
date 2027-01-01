-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeLog
public import Column.ShapeSplit

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

open Rates Versions
variable {g θ a p m Q q r t c : ℝ} {f : Gas}

theorem light_tight (hf : Global f g θ a p) (hm : 0 < m)
    (hi : ∀ᶠ x in atTop, Integrable (errorAt f m g θ x) space)
    (hc : 0 < c) (hl : ∀ x : ℝ, 1 ≤ x → c*x^(-(p-5)) ≤ size (errorAt f m g θ x))
    (hb : logBound (errorAt f m g θ) g θ) :
    localized atTop (fun t => deficit (normed (errorAt f m g θ t))) := by
  obtain ⟨q,s,K,L,hq,hs,hK,hL,hh⟩ := hb
  let D := 4*(p-5)+1
  have hp := hf.power
  have hD : 0 < D := by unfold D; linarith
  have hg := hf.gravity
  have hθ := hf.temp
  have hw := weight_integrable hg hθ (by linarith : 5 < q+2)
  have hv := weight_integrable hg hθ hs
  have hM := hot_integrable hg hθ m
  refine dominated_tail (((hw.const_mul (K*D)).add (hv.const_mul L)).add
    (hM.const_mul c⁻¹)) ?_ ?_
  · filter_upwards [hi] with t ht
    exact deficit_integrable (ht.div_const _)
  obtain ⟨F,hF,he⟩ := hf.borel
  filter_upwards [hh,eventually_ge_atTop (exp 1)] with t hb' ht
  have ht₀ := (exp_pos 1).trans_le ht
  have h₁ := (one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1)).trans ht
  have hlog : 1 ≤ log t := by simpa using log_le_log (exp_pos 1) ht
  filter_upwards [hb',space_pos,he t ht₀.le] with z hz hpos hz'
  have hn : 0 ≤ f t z.1 z.2 := (hF.nonneg t z.1 z.2).trans_eq hz'
  have hE : 0 < energy g z.1 z.2 := by unfold energy; positivity
  have hplus : 0 ≤ K*D*weight g θ (q+2) z + L*weight g θ s z := by
    unfold weight
    positivity
  have hhot : 0 ≤ c⁻¹ * hotWall m g θ z := by unfold hotWall; positivity
  rcases le_total (1+2*energy g z.1 z.2/θ) (D*log t) with hx|hx
  · apply le_add_of_le_of_nonneg _ hhot
    have hw' := extra_power hg hθ hpos (zero_lt_one.trans_le hlog) q hx
    have hdef : |deficit (normed (errorAt f m g θ t)) z| ≤ |normed (errorAt f m g θ t) z| := by
      rw [deficit,abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    refine hdef.trans (hz.trans (add_le_add_left ?_ _))
    calc
      _ = K*(weight g θ q z / log t) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hw' hK.le).trans_eq (by ring)
  exact le_add_of_nonneg_of_le hplus (deficit_hot hg hθ hm ht₀ hlog hc hn (hl t h₁) hx)

end
end Column.Shape
