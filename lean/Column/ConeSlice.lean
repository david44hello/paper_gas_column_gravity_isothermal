-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ConeGeometry

@[expose] public section
namespace Column.ConeRate
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Rates
variable {f : Gas} {g θ m p Q k c t A ε σ x : ℝ}

def constant (g θ Q k c : ℝ) := g^(k/2) * c * (outerScale g θ)^(-Q) * g^((3:ℝ)/2)

theorem volume_factor (hg : 0 < g) (hθ : 0 < θ) (hx : 0 < x)
    (k p Q c t : ℝ) :
    (g*x)^(k/2) * (c*(outerScale g θ*sqrt x)^(-Q)*t^(-(p-Q))) * sqrt (g*x)^3 =
      constant g θ Q k c * t^(-(p-Q)) * x^((5+k-Q)/2) * x⁻¹ := by
  have hD : 0 < outerScale g θ := by unfold outerScale; positivity
  have h3 : sqrt (g*x)^3 = (g*x)^((3:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have he : x^(k/2)*x^(1/2*(-Q))*x^((3:ℝ)/2) = x^((5+k-Q)/2)*x⁻¹ := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
    congr 1
    ring
  rw [h3, Real.mul_rpow hg.le hx.le,Real.mul_rpow hD.le (sqrt_nonneg x),
    Real.sqrt_eq_rpow,← Real.rpow_mul hx.le,Real.mul_rpow hg.le hx.le]
  unfold constant
  linear_combination g^(k/2) * c * (outerScale g θ)^(-Q) * t^(-(p-Q)) * g^((3:ℝ)/2) * he

def lowerAt (f : Gas) (g θ m p Q c A ε σ t x : ℝ) :=
  ∀ᵐ v : V, v 0 < 0 → θ + 2*energy g x v ≤ 4*((v 0)^2+2*g*x) →
    A * (correction Q t)^σ ≤ speed g θ x v → speed g θ x v ≤ ε*t →
    c*(speed g θ x v)^(-Q)*t^(-(p-Q)) ≤ f t x v - barometric m g θ (energy g x v)

theorem slice_lower (hg : 0 < g) (hθ : 0 < θ) (hx : 0 < x) (ht : 0 < t)
    (hQ : 0 < Q) (hk : 0 ≤ k) (hc : 0 < c)
    (h1 : θ ≤ g*x) (h2 : A*(correction Q t)^σ ≤ innerScale g θ*sqrt x)
    (h3 : outerScale g θ*sqrt x ≤ ε*t) (h : lowerAt f g θ m p Q c A ε σ t x) :
    ENNReal.ofReal (constant g θ Q k c * t^(-(p-Q)) * x^((5+k-Q)/2) * x⁻¹) ≤
      ∫⁻ v : V, ENNReal.ofReal (momentWeight k (energy g x v) *
        |f t x v-barometric m g θ (energy g x v)|) := by
  have hD : 0 < outerScale g θ := by unfold outerScale; positivity
  rw [← volume_factor hg hθ hx]
  refine cube_any (by positivity) (by positivity) ?_
  filter_upwards [h] with v hv hv1 hn
  rw [Real.sq_sqrt (by positivity)] at hn
  obtain ⟨h4,h5,h6,h7⟩ := geometry hg hθ h1 hn
  have hpos : 0 < speed g θ x v := lt_of_lt_of_le (by unfold innerScale; positivity) h6
  have hd := hv hv1 h4 (h2.trans h6) (h7.trans h3)
  have hlo := Real.rpow_le_rpow_of_nonpos hpos h7 (neg_nonpos.mpr hQ.le)
  have hweight := Real.rpow_le_rpow (by positivity) h5 (show 0 ≤ k/2 by positivity)
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul hweight ?_ (by positivity) (Real.rpow_nonneg (by linarith) _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hc.le)
    (by positivity)).trans (hd.trans (le_abs_self _))

end
end Column.ConeRate
