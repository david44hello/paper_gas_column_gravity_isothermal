-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeGas
public import Column.ShapePower

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

open Rates Versions
variable {g θ a p m Q q r t c : ℝ} {f : Gas}

/-- Divide the normalized pointwise estimate at energy comparable
with log t. At high energy nonnegativity gives the hotter Gaussian. -/
def hotWall (m g θ : ℝ) (z : Point) :=
  m*g/θ*(2*π*θ)^(-(3:ℝ)/2) * exp (-energy g z.1 z.2 / (2*θ))

theorem hot_integrable (hg : 0 < g) (hθ : 0 < θ) (m : ℝ) :
    Integrable (hotWall m g θ) space := by
  let A := (1:ℝ)*g/(2*θ)*(2*π*(2*θ))^(-(3:ℝ)/2)
  let B := m*g/θ*(2*π*θ)^(-(3:ℝ)/2)
  have ha : 0 < A := by unfold A; positivity
  have hv := (equilibrium_size hg (by positivity : 0 < 2*θ) (by norm_num : (0:ℝ) < 1)).1
  refine (hv.const_mul (B/A)).congr (Eventually.of_forall fun z => ?_)
  simp only [cloud,sub_zero,barometric,hotWall]
  change B/A*(A*_) = B*_
  rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']

theorem extra_power {z : Point} {D : ℝ} (hg : 0 < g) (hθ : 0 < θ)
    (hz : 0 < z.1) (ht : 0 < log t) (q : ℝ)
    (hle : 1+2*energy g z.1 z.2/θ ≤ D*log t) :
    weight g θ q z / log t ≤ D * weight g θ (q+2) z := by
  let s := 1+2*energy g z.1 z.2/θ
  have hE : 0 < energy g z.1 z.2 := by unfold energy; positivity
  have hs : 0 < s := by unfold s; positivity
  change s^(-q/2) / log t ≤ D * s^(-(q+2)/2)
  rw [show -(q+2)/2 = -q/2 - 1 by ring,Real.rpow_sub hs,Real.rpow_one,div_le_iff₀ ht]
  calc
    _ = s^(-q/2)/s * s := (div_mul_cancel₀ _ hs.ne').symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ s^(-q/2)/s)).trans_eq
      (by ring)

theorem deficit_hot {z : Point} (hg : 0 < g) (hθ : 0 < θ) (hm : 0 < m)
    (ht : 0 < t) (ht' : 1 ≤ log t) (hc : 0 < c)
    (hx : 0 ≤ f t z.1 z.2) (hl : c*t^(-(p-5)) ≤ size (errorAt f m g θ t))
    (hhi : (4*(p-5)+1)*log t ≤ 1+2*energy g z.1 z.2/θ) :
    |deficit (normed (errorAt f m g θ t)) z| ≤ c⁻¹ * hotWall m g θ z := by
  have hpos := lt_of_lt_of_le (by positivity : 0 < c*t^(-(p-5))) hl
  have hw : 0 ≤ c⁻¹ * hotWall m g θ z := by unfold hotWall; positivity
  rw [deficit,abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ hw
  rw [normed,← neg_div,div_le_iff₀ hpos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hw)
  have he : -(energy g z.1 z.2)/θ ≤
      -energy g z.1 z.2/(2*θ) + log t * (-(p-5)) := by
    rw [show -energy g z.1 z.2/(2*θ) = -(energy g z.1 z.2/θ)/2 by ring, neg_div]
    rw [mul_div_assoc] at hhi
    nlinarith
  have hb : 0 ≤ m*g/θ*(2*π*θ)^(-(3:ℝ)/2) := by positivity
  simp only [errorAt,cloud,sub_zero,barometric,hotWall]
  rw [neg_sub]
  refine le_trans (sub_le_self _ hx) ?_
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hb).trans_eq ?_
  rw [Real.exp_add,Real.rpow_def_of_pos ht]
  field_simp

end
end Column.Shape
