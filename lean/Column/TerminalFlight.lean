-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.StationaryTrace
public import Column.LiftBack
public import Column.Traces

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Versions

/-- A continuous representative on each closed segment at almost
every departure, including the limit from the past at time zero. -/
def regularFlights (w : History) (T : ℝ) :=
  ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → -T ≤ d+l → d+r ≤ 0 →
      ContinuousOn (ray w a y z d) (Icc l r)

/-- Essential bound in an open spacetime strip. -/
def openBound (w : History) (T K ε : ℝ) :=
  ∀ᵐ p : Versions.Phase, p.1.1 ∈ Ioo (-T) 0 → 0 < p.1.2 →
    energy 1 p.1.2 p.2 ≤ K → |w p.1.1 (p.1.2,p.2)| ≤ ε

variable {w : History} {T K ε s : ℝ}

theorem sweep (hm : Measurable (Function.uncurry w)) (h : openBound w T K ε) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ, ∀ᵐ u : ℝ,
      u ∈ Ioo 0 (2*a) → d+u ∈ Ioo (-T) 0 → shell a y z ≤ K →
      |ray w a y z d u| ≤ ε := by
  let S := {p : Versions.Phase | p.1.1 ∈ Ioo (-T) 0 → 0 < p.1.2 →
    energy 1 p.1.2 p.2 ≤ K → |w p.1.1 (p.1.2,p.2)| ≤ ε}
  have hS : MeasurableSet S := by
    apply MeasurableSet.imp (measurable_fst.fst measurableSet_Ioo)
    apply MeasurableSet.imp (measurableSet_lt measurable_const measurable_fst.snd)
    apply MeasurableSet.imp (measurableSet_le (by unfold energy; fun_prop) measurable_const)
    apply measurableSet_le _ measurable_const
    exact (continuous_abs.measurable.comp hm).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hg := split_launch (pull_null zero_lt_one hS h)
  filter_upwards [hg] with a ha ha'
  filter_upwards [ha] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd
  filter_upwards [hd ha'] with u hu hu' ht hE
  have hp : 0 < height 1 a u := by
    have h₁ := hu'.1
    have h₂ := sub_pos.mpr hu'.2
    unfold height
    positivity
  have hh := hu hu'
  simp only [S,mem_ofPred_eq,forward,div_one,energy_flight zero_lt_one] at hh
  exact hh ht hp hE

/-- Along the flight that passes a spatial point at s the departure
time is s-u. Reflection of the parameter preserves null sets. -/
theorem closed_slice (hm : Measurable (Function.uncurry w)) (hc : regularFlights w T)
    (h : openBound w T K ε) (hs : -T < s) (hs' : s ≤ 0) :
    ∀ᵐ z ∂space, energy 1 z.1 z.2 ≤ K → |w s z| ≤ ε := by
  apply WallDecay.lift_back
  · apply MeasurableSet.imp (measurableSet_le (by unfold energy; fun_prop) measurable_const)
    apply measurableSet_le _ measurable_const
    exact (continuous_abs.measurable.comp hm).comp
      ((measurable_const (a := s)).prodMk measurable_id)
  filter_upwards [sweep hm h,hc] with a ha ha' ha₀
  filter_upwards [ha ha₀,ha' ha₀] with y hy hy'
  filter_upwards [hy,hy'] with z hz hz'
  filter_upwards [ae_reflect hz s,ae_reflect hz' s] with u hu hu' hi hE
  let l := max 0 (-T-(s-u))
  have hl : 0 ≤ l := le_max_left _ _
  have hlt : l < u := max_lt hi.1 (by linarith)
  have hleft : -T ≤ s-u+l := by linarith [show -T-(s-u) ≤ l from le_max_right _ _]
  have he : shell a y z ≤ K := by simpa only [energy_flight zero_lt_one] using hE
  have hcont := hu' l u hl hlt.le hi.2.le hleft (by linarith)
  have hb : ∀ᵐ r : ℝ, r ∈ Ioo l u → |ray w a y z (s-u) r| ≤ ε := by
    filter_upwards [hu] with r hr hr'
    exact hr ⟨hl.trans_lt hr'.1,hr'.2.trans hi.2⟩
      ⟨by linarith [hr'.1],by linarith [hr'.2]⟩ he
  have hu₀ := closed_bound hlt hcont.abs hb u ⟨hlt.le,le_rfl⟩
  simpa only [ray,value,sub_add_cancel] using hu₀

end
end Column.Ancient
