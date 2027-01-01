-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TentStep
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {q b m d a : ℝ} {v : Direction}

theorem scattering_vel_int (hi : Integrable (scattering q v) angular) :
    Integrable (fun w => scattering q v w * w.val 0) angular := by
  refine hi.mono' (hi.aestronglyMeasurable.mul (by fun_prop)) ?_
  filter_upwards with w
  rw [norm_mul,Real.norm_of_nonneg (scattering_nonneg _ _ _),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (scattering_nonneg _ _ _) (vertical_le w)

def shortDraw (b : ℝ) : Measure Draw := angular.prod (volume.restrict (Ioc 0 b))

theorem shortDraw_le (b : ℝ) : shortDraw b ≤ drawMeasure := by
  unfold shortDraw drawMeasure
  apply Measure.prod_mono le_rfl
  exact Measure.restrict_mono Ioc_subset_Ioi_self le_rfl

theorem shortDraw_length (b : ℝ) : ∀ᵐ y ∂shortDraw b, y.2 ∈ Ioc (0:ℝ) b :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)

theorem jump_mean (hm : 0 < m) (hq : 2 < q) (hi : Integrable (scattering q v) angular)
    (hz : (∫ w, scattering q v w ∂angular) = 4/(q-2))
    (hv : (∫ w, scattering q v w * w.val 0 ∂angular) = 4/(q-1)*v.val 0)
    (ht : (∫ s in Ioc 0 b, exp (-m*s)) = (1-exp (-m*b))/m)
    (hd : (∫ s in Ioc 0 b, exp (-m*s)*s) = (1-exp (-m*b))/m*d)
    (ha : a = (q-2)*d) (c p : ℝ) :
    let F := fun y : Draw => scattering q v y.1 * exp (-m*y.2) * (c+p*jump a v y)
    Integrable F (shortDraw b) ∧ (∫ y, F y ∂shortDraw b) = 4/(q-2)*((1-exp (-m*b))/m)*c := by
  let _ := Column.angular_prob
  intro F
  let f := scattering q v
  let g := fun w : Direction => f w * w.val 0
  let e := fun s : ℝ => exp (-m*s)
  let l := fun s : ℝ => e s * s
  let P := fun y : Draw => f y.1 * e y.2
  let Q := fun y : Draw => g y.1 * l y.2
  let R := fun y : Draw => g y.1 * e y.2
  have he : Integrable e (volume.restrict (Ioc 0 b)) :=
    (flight_int hm).mono_set (fun _ h => h.1)
  have hl : Integrable l (volume.restrict (Ioc 0 b)) := by
    have hc : Continuous l := by unfold l e; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hg := scattering_vel_int hi
  have hP : Integrable P (shortDraw b) := hi.mul_prod he
  have hQ : Integrable Q (shortDraw b) := hg.mul_prod hl
  have hR : Integrable R (shortDraw b) := hg.mul_prod he
  have hF : F = fun y => P y * (c+p*a*v.val 0) - (Q y + R y * a) * p := by
    funext y
    dsimp only [F,P,Q,R,f,g,l,e,jump]
    ring
  rw [hF]
  refine ⟨(hP.mul_const _).sub ((hQ.add (hR.mul_const _)).mul_const _),?_⟩
  have hS : Integrable (fun y => Q y + R y * a) (shortDraw b) := hQ.add (hR.mul_const _)
  dsimp only
  rw [integral_sub (hP.mul_const _) (hS.mul_const _),
    integral_mul_const,integral_mul_const,integral_add hQ (hR.mul_const _),integral_mul_const]
  unfold P Q R shortDraw
  rw [integral_prod_mul f e,integral_prod_mul g l,integral_prod_mul g e]
  unfold g f l e
  rw [hz,hv,ht,hd,ha]
  have h₂ : 0 < q-2 := by linarith
  have h₁ : 0 < q-1 := by linarith
  field_simp
  ring

end
end Column.Slab
