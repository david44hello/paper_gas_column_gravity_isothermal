-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MassThreshold

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {R : ℝ → ℝ → ℝ → ℝ} {a b m n q : ℝ}

theorem order_exponent (h : RadiusLaws R) (hm : 0 < m) :
    AntitoneOn (fun x => qStar (R x m)) (Ioc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨⟨hl,_⟩,he⟩ := (h.curve x hx m hm).root
  exact le_of_not_gt fun hn => ((h.curve y hy m hm).compare hl).1.mp hn |>.not_ge
    ((h.order m hm _ hl hx hy hxy).trans he.le)

theorem order_mass (h : Spectrum R) : MonotoneOn (mCrit R) (Ioc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hc,H⟩ := threshold h hy
  have he := (H _ hc).2.2.mp rfl
  have ho := order_exponent h.toRadiusLaws hc hx hy hxy
  exact le_of_not_gt fun hn => (((threshold h hx).2 _ hc).2.1.mp hn).not_ge
    (he.ge.trans ho)

theorem lower_exponent (h : RadiusLaws R) (ha : a ∈ Ioc (0 : ℝ) 1) (hm : 0 < m) :
    6 - 4*a/(1-exp (-2*m)) ≤ qStar (R a m) := by
  obtain ⟨⟨hl,_⟩,he⟩ := (h.curve a ha m hm).root
  have hv := (h.lower a ha m hm _ hl).trans he.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hl),mul_sub,mul_div_assoc'] at hv
  linarith

theorem mass_bounds (h : Spectrum R) (ha : a ∈ Ioc (0 : ℝ) 1) :
    a/8 < mCrit R a ∧ (a < 1/4 → mCrit R a ≤ log (1/(1-4*a))/2) := by
  have ha₀ := ha.1
  obtain ⟨hc,H⟩ := threshold h ha
  have hl : 0 < a/8 := by positivity
  refine ⟨((H _ hl).2.1).mpr
    (((h.curve a ha _ hl).compare (by norm_num : (2:ℝ) < 5)).2.1.mpr (h.thin a ha)),?_⟩
  intro ha₁
  have hq := (H _ hc).2.2.mp rfl
  have hh := lower_exponent h.toRadiusLaws ha hc
  have hp : 0 < 1-exp (-2*mCrit R a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hu := (le_div_iff₀ hp).mp
    (show 1 ≤ 4*a/(1-exp (-2*mCrit R a)) by linarith)
  have hn : 0 < 1-4*a := by linarith
  have hv := Real.log_le_log hn (show 1-4*a ≤ exp (-2*mCrit R a) by linarith)
  rw [Real.log_exp] at hv
  rw [one_div,Real.log_inv]
  linarith

end
end Column.Slab
