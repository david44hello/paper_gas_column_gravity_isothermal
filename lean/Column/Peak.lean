-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandPower

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p S m H : ℝ}

theorem sup_scale (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (hH : 0 < H)
    (hi : BandFloor f g H (fun E => c*(1+2*E)^(-p/2))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, 0 ≤ t → g*t ≤ R →
      ENNReal.ofReal (D*R^(q-p)) ≤ supError f g θ m t q := by
  obtain ⟨D,hD,h⟩ := power_band hf hm hc (show 0 < p by linarith [hf.power])
  have hθ := hf.temp
  refine ⟨(1/θ)^(q/2)*D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop H,h] with R hR hHR hband
  intro t ht hgt
  have hR' : 0 < R := by linarith
  refine le_trans ?_ (sup_on_band hf hR hH hHR (by positivity : 0 ≤ D*R^(-p)) hq
    (hband t ht hgt H hHR hi))
  apply ENNReal.ofReal_le_ofReal
  rw [sub_eq_add_neg, Real.rpow_add hR']
  exact le_of_eq (by ring)

theorem sup_rate (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (hH : 0 < H)
    (hi : BandFloor f g H (fun E => c*(1+2*E)^(-p/2))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ in atTop,
      ENNReal.ofReal (D*t^(-(p-q))) ≤ supError f g θ m t q := by
  obtain ⟨D,hD,h⟩ := sup_scale hf hm hq hc hH hi
  have hg := hf.gravity
  have hlim := tendsto_id.const_mul_atTop (by positivity : 0 < g)
  refine ⟨D*g^(q-p), by positivity, ?_⟩
  filter_upwards [hlim.eventually h,eventually_ge_atTop (0:ℝ)] with t h₁ ht
  rw [neg_sub, mul_assoc, ← Real.mul_rpow hg.le ht]
  exact h₁ t ht le_rfl

/-- At the full weight these tails never lose their weighted size. -/
theorem full_weight (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hi : BandFloor f g H (fun E => c*(1+2*E)^(-p/2))) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal D ≤ supError f g θ m t p := by
  obtain ⟨D,hD,h⟩ := sup_scale hf hm (show 0 ≤ p by linarith [hf.power]) hc hH hi
  refine ⟨D,hD,fun t ht => ?_⟩
  obtain ⟨R,hR,hR'⟩ := (h.and (eventually_ge_atTop (g*t))).exists
  simpa only [sub_self,Real.rpow_zero,mul_one] using hR t ht hR'

theorem band_of_cylinder (hf : BoundedSolution f g θ α p S)
    {c : ℝ}
    (hi : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1^2 + v 2^2 ≤ θ →
      c * (1+2*energy g x v)^(-p/2) ≤ f 0 x v) :
    ∃ H : ℝ, 0 < H ∧ BandFloor f g H (fun E => c*(1+2*E)^(-p/2)) := by
  have hθ := hf.temp
  have hm' : MeasurableSet {q : ℝ × V | q.2 1 ^ 2 + q.2 2 ^ 2 ≤ θ →
      c*(1+2*energy g q.1 q.2)^(-p/2) ≤ f 0 q.1 q.2} := by
    apply MeasurableSet.imp
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact measurableSet_le (by unfold energy; fun_prop) (slice_meas hf 0)
  let H := √(θ/2)
  have hH : 0 < H := by unfold H; positivity
  have hH' : H^2 = θ/2 := Real.sq_sqrt (by positivity)
  refine ⟨H,hH,?_⟩
  filter_upwards [ae_physical hf.gravity hm' hi] with a ha hpa
  filter_upwards [ha hpa] with y hy
  filter_upwards [hy] with z hz h₁ h₂
  unfold FloorAt
  filter_upwards [hz] with u hu hu'
  have hv : (vel a y z u) 1 ^ 2 + (vel a y z u) 2 ^ 2 ≤ θ := by
    change y^2+z^2 ≤ θ
    have h₃ : y^2 ≤ H^2 := by gcongr; exact h₁.1.le; exact h₁.2.le
    have h₄ : z^2 ≤ H^2 := by gcongr; exact h₂.1.le; exact h₂.2.le
    linarith
  simpa only [onShell,energy_flight hf.gravity] using hu hu' hv

/-- The weighted supremum lower bound in Theorem 6.1(ii), extended to
every nonnegative weight, and the failure at the full weight. -/
theorem peak (hf : Solution f g θ α p) (hm : 0 < m)
    {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c)
    (hi : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1^2 + v 2^2 ≤ θ →
      c * (1+2*energy g x v)^(-p/2) ≤ f 0 x v) :
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ in atTop,
      ENNReal.ofReal (D*t^(-(p-q))) ≤ supError f g θ m t q) ∧
    (∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal D ≤ supError f g θ m t p) := by
  obtain ⟨S,hS⟩ := hf.bounded
  obtain ⟨H,hH,hb⟩ := band_of_cylinder hS hi
  exact ⟨sup_rate hS hm hq hc hH hb, full_weight hS hm hc hH hb⟩

end
end Column
