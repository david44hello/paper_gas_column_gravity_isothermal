-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Finite
public import Column.Power
public import Column.Hot

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p S m : ℝ}


theorem comparison_ge (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    {t : ℝ} (ht : 0 ≤ t) {b : ℝ} (h : ENNReal.ofReal b ≤ distance f g θ m t) :
    b ≤ comparison f g θ m t := by
  rw [distance_eq hf] at h
  refine le_trans ?_
    (ENNReal.toReal_mono (distance_finite hf hm ht).ne h)
  by_cases hb : 0 ≤ b
  · exact (ENNReal.toReal_ofReal hb).symm.le
  · exact le_trans (le_of_not_ge hb) ENNReal.toReal_nonneg

/-- Hotter-than-wall initial data. The mass parameter can be any positive
number, so in particular it may be the mass of the initial density. -/
theorem hot_physical (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    (ha : α < 1) {c θ₀ : ℝ} (hc : 0 < c) (hhot : θ < θ₀)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * exp (-energy g x v / θ₀) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C * t ^ ((2:ℝ)/3)) ≤ comparison f g θ m t := by
  have ht := hf.temp
  have ht₀ := ht.trans hhot
  have hi : InitialFloor f g (fun E => c*exp (-(1/θ₀)*E)) := by
    apply physical_floor hf (by fun_prop)
    filter_upwards [h₀] with x hx hxp
    filter_upwards [hx hxp] with v hv
    simpa only [neg_mul, div_mul_eq_mul_div, one_mul, neg_div] using hv
  obtain ⟨C,hC,h⟩ := hot_lower hf hm ha hc (one_div_pos.mpr ht₀)
    (one_div_lt_one_div_of_lt ht hhot) hi
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht' he
  exact comparison_ge hf hm ht' he

theorem algebraic_physical (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    {q c : ℝ} (hq : 7 < q) (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy g x v)^(-q/2) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      C*t^(5-q) ≤ comparison f g θ m t := by
  have hi : InitialFloor f g (fun E => c*(1+2*E)^(-q/2)) :=
    physical_floor hf (by fun_prop) h₀
  obtain ⟨C,hC,h⟩ := power_lower hf hm hc hq hi
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht' he
  exact comparison_ge hf hm ht' he

theorem change_weight (hf : BoundedSolution f g θ α p S)
    {q c : ℝ} (hq : 7 < q) (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+‖v‖^2+x)^(-q/2) ≤ f 0 x v) :
    ∃ d : ℝ, 0 < d ∧ ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      d * (1+2*energy g x v)^(-q/2) ≤ f 0 x v := by
  have hg := hf.gravity
  let K := max 1 (1/(2*g))
  have hK : 1 ≤ K := le_max_left _ _
  have hpos : 0 < K := by linarith
  have hk : 1 ≤ K*(2*g) := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  refine ⟨c*K^(-q/2), by positivity, ?_⟩
  filter_upwards [h₀] with x hx hxp
  filter_upwards [hx hxp] with v hv
  have hE : 0 ≤ energy g x v := by unfold energy; positivity
  have hcomp : 1+‖v‖^2+x ≤ K*(1+2*energy g x v) := by
    unfold energy
    nlinarith [mul_le_mul_of_nonneg_right hK (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_right hk hxp.le]
  rw [mul_assoc, ← Real.mul_rpow hpos.le (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hcomp (by linarith : -q/2 ≤ 0)) hc.le) hv

/-- The power bound with the weight on the initial density from Theorem 1.2(ii). -/
theorem power_physical (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    {q c : ℝ} (hq : 7 < q) (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+‖v‖^2+x)^(-q/2) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      C*t^(5-q) ≤ comparison f g θ m t := by
  obtain ⟨d,hd,hi⟩ := change_weight hf hq hc h₀
  exact algebraic_physical hf hm hq hd hi

/-- Theorem 6.2(ii). Only the initial density in the horizontal unit cylinder
enters the lower bound. -/
theorem cylinder_lower (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    (ha : α < 1) {c b k : ℝ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hk' : k < 2)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1 ^ 2 + v 2 ^ 2 ≤ 1 →
      c * exp (-(b*(1+2*energy g x v)^(k/2))) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C * t^(k/(1+k))) ≤ comparison f g θ m t := by
  have hm' : MeasurableSet {q : ℝ × V | q.2 1 ^ 2 + q.2 2 ^ 2 ≤ 1 →
      c * exp (-(b*(1+2*energy g q.1 q.2)^(k/2))) ≤ f 0 q.1 q.2} := by
    apply MeasurableSet.imp
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact measurableSet_le (by unfold energy; fun_prop) (slice_meas hf 0)
  have hi : BandFloor f g (1/2) (fun E => c*exp (-(b*(1+2*E)^(k/2)))) := by
    filter_upwards [ae_physical hf.gravity hm' h₀] with a ha' hpa
    filter_upwards [ha' hpa] with y hy
    filter_upwards [hy] with z hz h₁ h₂
    unfold FloorAt
    filter_upwards [hz] with u hu hu'
    have hv : (vel a y z u) 1 ^ 2 + (vel a y z u) 2 ^ 2 ≤ 1 := by
      change y^2+z^2 ≤ 1
      nlinarith [h₁.1,h₁.2,h₂.1,h₂.2]
    simpa only [onShell,energy_flight hf.gravity] using hu hu' hv
  obtain ⟨C,hC,h⟩ := stretched_lower hf hm ha (by norm_num : (0:ℝ)<1/2) hc hb hk hk' hi
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht' he
  exact comparison_ge hf hm ht' he

end
end Column
