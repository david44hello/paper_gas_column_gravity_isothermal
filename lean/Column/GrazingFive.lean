-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.EvenMoment
public import Column.UniformEven
public import Column.AxialMoment
public import Column.GrazingIntegral
public import Column.GrazingLimit

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem product_bound {s z b : ℝ} (hs : 0 ≤ s) (hb : b ∈ Icc (0:ℝ) 1) :
    |b*grazingBound s z| ≤ 1 := by
  obtain ⟨hl,hu⟩ := grazing_bounds hs z
  rw [abs_of_nonneg (mul_nonneg hb.1 hl)]
  exact (mul_le_of_le_one_right hb.1 hu).trans hb.2

private theorem sq_one {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : z^2 ≤ 1 := by
  have hh := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1)
  linarith

theorem grazing_five {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (v : Direction) :
    (∫ w, scattering 5 v w * grazingBound s (w.val 0) ∂angular) =
      (v.val 0)^2 * (2*s - 2/3*s^3) + (1-(v.val 0)^2)*(s + 2*s*log (1/s) + 1/3*s^3) := by
  have hf := grazing_meas s
  have hb (z : ℝ) : |grazingBound s z| ≤ 1 := by
    rw [abs_of_nonneg (grazing_bounds hs.1.le z).1]
    exact (grazing_bounds hs.1.le z).2
  have h₁ := vertical_even (f := fun z => z^2*grazingBound s z)
    ((show Measurable (fun z : ℝ => z^2) by fun_prop).mul hf)
    (fun z hz => product_bound hs.1.le ⟨sq_nonneg _,sq_one hz⟩)
    (fun z => by rw [neg_sq,grazing_even])
  have h₂ := vertical_even (f := fun z => (1-z^2)*grazingBound s z)
    ((show Measurable (fun z : ℝ => 1-z^2) by fun_prop).mul hf)
    (fun z hz => product_bound hs.1.le ⟨sub_nonneg.mpr (sq_one hz),sub_le_self _ (sq_nonneg _)⟩)
    (fun z => by rw [neg_sq,grazing_even])
  obtain ⟨ha,hc⟩ := grazing_integral hs
  rw [even_moment v hf hb (grazing_even s),axial_moment v hf hb,h₁,h₂,← ha,← hc]
  ring

theorem realizes.five_bound {B : Operators} (h : realizes B)
    {a m s : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hs : s = 2*m/a) (hs' : s ≤ 1) :
    physicalRadius B a m 5 ≤ max (2*s - 2/3*s^3) (s + 2*s*log (1/s) + 1/3*s^3) := by
  have ha' := ha.1
  subst s
  apply h.grazing_le ha hm (by norm_num)
  intro v
  rw [grazing_five ⟨by positivity,hs'⟩]
  have hv : 0 ≤ 1-(v.val 0)^2 := sub_nonneg.mpr (sq_one (abs_le.mp (vertical_le v)))
  have hb (u v' : ℝ) : (v.val 0)^2*u+(1-(v.val 0)^2)*v' ≤ max u v' := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (le_max_left u v') (sq_nonneg (v.val 0)))
      (mul_le_mul_of_nonneg_left (le_max_right u v') hv)).trans_eq ?_
    ring
  exact hb _ _

theorem realizes.angular_bound {B : Operators} (h : realizes B) {a s : ℝ}
    (ha : a ∈ Ioc (0:ℝ) 1) (hs : s = 2*(a/8)/a) :
    physicalRadius B a (a/8) 5 ≤ max (2*s - 2/3*s^3) (s + 2*s*log (1/s) + 1/3*s^3) := by
  have ha' := ha.1
  exact h.five_bound ha (by positivity) hs (by rw [hs,div_le_iff₀ ha']; linarith)

end
end Column.Slab
