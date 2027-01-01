-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Integral of a source over an individual flight, at the times when the
particle belongs both to the flight and to the observation interval. -/
def swept (T L : ℝ) (R : ℝ → ℝ → ℝ) (d : ℝ) :=
  ∫ u in Ioc (max 0 (-d)) (min L (T-d)), R (d+u) u

variable {T L : ℝ} {R : ℝ → ℝ → ℝ}

theorem sweep_eq (h : Integrable (Function.uncurry R)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 L)))) :
    Integrable (swept T L R) ∧
    (∫ d in Ioc (-L) T, swept T L R d) =
      ∫ t in Ioc (0:ℝ) T, ∫ u in Ioc (0:ℝ) L, R t u := by
  let J := Ioc (0:ℝ) T ×ˢ Ioc (0:ℝ) L
  let G := J.indicator (Function.uncurry R)
  have hJ : MeasurableSet J := measurableSet_Ioc.prod measurableSet_Ioc
  have hG : Integrable G ((volume : Measure ℝ).prod volume) := by
    rw [Measure.prod_restrict] at h
    exact (integrable_indicator_iff hJ).mpr h
  let H (p : ℝ × ℝ) := G (p.1+p.2,p.2)
  have hH : Integrable H ((volume : Measure ℝ).prod volume) := by
    have h₁ := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).comp
      (measurePreserving_prod_add_swap volume volume)
    have h₂ := h₁.integrable_comp_of_integrable hG
    convert h₂ using 1
    funext p
    simp only [H,Function.comp_apply,Prod.swap_prod_mk,add_comm]
  have hrow (d : ℝ) : (∫ u : ℝ, H (d,u)) = swept T L R d := by
    unfold swept
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    have hi : (d+u,u) ∈ J ↔ u ∈ Ioc (max 0 (-d)) (min L (T-d)) := by
      simp only [J,mem_prod,mem_Ioc,max_lt_iff,le_min_iff]
      constructor
      · rintro ⟨⟨a,b⟩,c,e⟩
        exact ⟨⟨c,by linarith⟩,e,by linarith⟩
      · rintro ⟨⟨a,b⟩,c,e⟩
        exact ⟨⟨by linarith,by linarith⟩,a,c⟩
    simp only [H,G,Set.indicator,hi,Function.uncurry]
  have hcol (u : ℝ) : (∫ d : ℝ, H (d,u)) = ∫ t : ℝ, G (t,u) :=
    integral_add_right_eq_self (fun t => G (t,u)) u
  have hzero : (Ioc (-L) T).indicator (swept T L R) = swept T L R := by
    funext d
    by_cases hd : d ∈ Ioc (-L) T
    · exact indicator_of_mem hd _
    rw [indicator_of_notMem hd]
    have hw : min L (T-d) ≤ max 0 (-d) := by
      by_cases hl : -L < d
      · exact (min_le_right _ _).trans ((sub_nonpos.mpr
          (le_of_not_ge fun e => hd ⟨hl,e⟩)).trans (le_max_left _ _))
      · exact (min_le_left _ _).trans (le_trans (by linarith) (le_max_right _ _))
    simp [swept,Ioc_eq_empty_of_le hw]
  constructor
  · simpa only [hrow] using hH.integral_prod_left
  rw [← integral_indicator measurableSet_Ioc,hzero]
  calc
    _ = ∫ d : ℝ, ∫ u : ℝ, H (d,u) := by simp_rw [hrow]
    _ = ∫ u : ℝ, ∫ d : ℝ, H (d,u) := integral_integral_swap
      (f := fun d u => H (d,u)) hH
    _ = ∫ u : ℝ, ∫ t : ℝ, G (t,u) := by simp_rw [hcol]
    _ = ∫ p, G p ∂(volume.prod volume) := (integral_prod_symm G hG).symm
    _ = _ := by
      unfold G
      rw [integral_indicator hJ]
      have hh := integral_prod (Function.uncurry R) h
      rw [Measure.prod_restrict] at hh
      exact hh

end
end Column.Stability
