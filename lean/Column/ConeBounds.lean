-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ConeWindow

@[expose] public section
namespace Column.ConeRate
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Rates
variable {f : Gas} {g θ m p Q k : ℝ}

theorem borderline (hg : 0 < g) (hθ : 0 < θ) (hk : 0 ≤ k) (hQ : Q = 5+k)
    (h : incoming_cone f g θ m p Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ENNReal.ofReal (C*(t^(-(p-Q))*log t)) ≤ moment f g θ m t (momentWeight k) := by
  obtain ⟨c,A,ε,σ,hc,hA,hε,hσ,hh⟩ := h
  have hd : 0 < innerScale g θ := by unfold innerScale; positivity
  have hC := constant_pos hg hθ hc Q k
  refine ⟨constant g θ Q k c / 2,by positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop 1,lower_cut hA hσ hd Q,
    upper_cut (outerScale g θ) hε,
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (θ/g))] with t ht ht1 hl hu hx
  have ht0 : 0 < t := by linarith
  have hL : 0 < sqrt t := sqrt_pos.mpr ht0
  have hU : sqrt t ≤ t := by nlinarith [Real.sq_sqrt ht0.le]
  have he : θ ≤ g*sqrt t := by linarith [(div_le_iff₀ hg).mp hx]
  have hpow : ∀ x ∈ Ioc (sqrt t) t, 1 ≤ x^((5+k-Q)/2) := by
    intro x _
    rw [hQ,sub_self,zero_div,Real.rpow_zero]
  refine le_trans ?_ (across hg hθ ht0 (by linarith : 0 < Q) hk hc one_pos
    hL hU he hl hu hpow ht)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.log_sqrt ht0.le]
  exact le_of_eq (by ring)

theorem strict (hg : 0 < g) (hθ : 0 < θ) (hk : 0 ≤ k) (hQ : 5+k < Q)
    (h : incoming_cone f g θ m p Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ENNReal.ofReal (C*t^(-(p-Q))) ≤ moment f g θ m t (momentWeight k) := by
  obtain ⟨c,A,ε,σ,hc,hA,hε,hσ,hh⟩ := h
  have hd : 0 < innerScale g θ := by unfold innerScale; positivity
  obtain ⟨L,hL,hLg,hLa⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (θ/g)).and
    (Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (A/innerScale g θ))))).exists
  have hL2 : L < 2*L := by linarith
  have hlog := sub_pos.mpr (Real.log_lt_log hL hL2)
  let B := (2*L)^((5+k-Q)/2)
  have hB : 0 < B := by unfold B; positivity
  have hC := constant_pos hg hθ hc Q k
  refine ⟨constant g θ Q k c * B * (log (2*L)-log L),by positivity,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0,
    eventually_ge_atTop (outerScale g θ*sqrt (2*L)/ε)] with t ht ht0 hh'
  have h1 : θ ≤ g*L := by linarith [(div_le_iff₀ hg).mp hLg]
  have h2 : A*(correction Q t)^σ ≤ innerScale g θ*sqrt L := by
    rw [correction,ite_eq_right (by linarith : Q ≠ 5),Real.one_rpow,mul_one,mul_comm]
    exact (div_le_iff₀ hd).mp hLa
  have h3 : outerScale g θ*sqrt (2*L) ≤ ε*t := by
    linarith [(div_le_iff₀ hε).mp hh']
  have h4 : ∀ x ∈ Ioc L (2*L), B ≤ x^((5+k-Q)/2) := fun x hx =>
    Real.rpow_le_rpow_of_nonpos (hL.trans hx.1) hx.2 (by linarith)
  refine le_trans ?_ (across hg hθ ht0 (by linarith : 0 < Q) hk hc hB hL hL2.le h1 h2 h3 h4 ht)
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end
end Column.ConeRate
