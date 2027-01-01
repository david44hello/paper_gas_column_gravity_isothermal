-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapePoint
public import Column.ShapeSize
public import Column.ConeMass

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

open Rates Versions
variable {g θ a p m Q q r t c : ℝ} {f : Gas}

theorem raw_lower (hf : Global f g θ a p) (hm : 0 < m)
    (hc : 0 < c) (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy g x v/θ)^(-p/2) ≤ f 0 x v)
    (hs : 5 ≤ Q → ConeRate.incoming_cone f g θ m p Q)
    (hu : Pointwise f g θ m p Q) (hQ : Q < 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      C * massScale p Q t ≤ size (errorAt f m g θ t) := by
  obtain ⟨C,hC,hl⟩ := ConeRate.from_floor hf.gravity hf.temp
    (Versions.light_lower hf hm hc h₀) hs
  obtain ⟨A,_,ha⟩ := mass_upper hf.gravity hf.temp hf.power hQ hu
  refine ⟨C,hC,fun t ht => ?_⟩
  have hfin := (ha t ht).trans_lt ENNReal.ofReal_lt_top
  rw [size_distance hf (by linarith : 0 ≤ t) m]
  have hL : ENNReal.ofReal (C * massScale p Q t) ≤ physicalDistance f g θ m t := hl _ ht
  have ht₀ : 0 < t := by linarith
  have hh : 0 < log t := Real.log_pos (by linarith)
  have hpos : 0 ≤ C * massScale p Q t := by unfold massScale; split_ifs <;> positivity
  have he := ENNReal.toReal_mono hfin.ne hL
  rwa [ENNReal.toReal_ofReal hpos] at he

theorem profile_le {x : ℝ} {v : V} (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (ht : 2 ≤ t) (q : ℝ) (hr : 0 < r) :
    Rates.profile θ q r t (energy g x v) ≤ weight g θ q (x,v) * t^(-r) := by
  have he : 0 < energy g x v := by unfold energy; positivity
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < t)
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (neg_nonpos.mpr hr.le))
    (Real.rpow_nonneg (by positivity) _)

theorem heavy_tight (hf : Global f g θ a p) (hQ : 5 < Q) (hu : Pointwise f g θ m p Q)
    (hi : ∀ᶠ x in atTop, Integrable (errorAt f m g θ x) space)
    (hc : 0 < c) (hl : ∀ x : ℝ, 2 ≤ x → c*massScale p Q x ≤ size (errorAt f m g θ x)) :
    localized atTop (fun x => normed (errorAt f m g θ x)) := by
  obtain ⟨s,hQs,hsp,A,hA,hd⟩ := hu.heavy hQ.le
  have hg := hf.gravity
  have hθ := hf.temp
  have hp := sub_pos.mpr (hQs.trans hsp)
  have hw := weight_integrable hg hθ hQ
  have hs := weight_integrable hg hθ (hQ.trans hQs)
  refine dominated_tail ((hw.add hs).const_mul (A/c)) ?_ ?_
  · filter_upwards [hi] with x hx
    exact hx.div_const _
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hx' : 0 < x := by linarith
  have hb := product_bound hf hx'.le (by unfold Rates.profile Rates.kernel; fun_prop) (hd x hx)
  filter_upwards [hb,space_pos] with z hz hpos
  have h₁ := profile_le (v := z.2) hg hθ hpos hx Q hp
  have h₂ := profile_le (v := z.2) hg hθ hpos hx s hp
  have h₃ := hz.2
  rw [correction,ite_eq_right hQ.ne',one_mul] at h₃
  have h₄ := hl x hx
  rw [massScale,ite_eq_right hQ.not_gt,ite_eq_right hQ.ne'] at h₄
  have h₅ := lt_of_lt_of_le (by positivity : 0 < c*x^(-(p-Q))) h₄
  have hE : 0 < energy g z.1 z.2 := by unfold energy; positivity
  have hnon : 0 ≤ A/c*(weight g θ Q + weight g θ s) z := by
    rw [Pi.add_apply]
    unfold weight
    positivity
  rw [normed,abs_div,abs_of_pos h₅,div_le_iff₀ h₅]
  refine le_trans (h₃.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA.le)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ hnon)
  rw [Pi.add_apply]
  change A * (weight g θ Q z * _ + weight g θ s z * _) ≤ _
  field_simp
  exact le_of_eq (by ring)

end
end Column.Shape
