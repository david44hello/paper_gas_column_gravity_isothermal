-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MassCrossing

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {a m q : ℝ}

theorem positive_mode (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q) :
    ∃ F : C(Site,ℂ), ‖F‖ = 1 ∧ (∀ x, 0 ≤ (F x).re ∧ (F x).im = 0) ∧
      transfer a m q F = (slabRadius a m q:ℂ) • F := by
  obtain ⟨F,hF,hp,he⟩ := mode_exists ha hm hq
  exact ⟨liftSource F,(lift_norm F).trans hF,fun x => ⟨hp _,rfl⟩,he⟩

theorem slab_spectrum : Spectrum slabRadius := by
  exact ⟨radius_laws,fun _ ha _ hq _ hm he => actual_sides ha hm hq he⟩

theorem critical_mass (ha : a ∈ Ioc (0:ℝ) 1) :
    0 < mCrit slabRadius a ∧ ∀ x, 0 < x →
      (mCrit slabRadius a < x ↔ 5 < qStar (slabRadius a x)) ∧
      (x < mCrit slabRadius a ↔ qStar (slabRadius a x) < 5) ∧
      (x = mCrit slabRadius a ↔ qStar (slabRadius a x) = 5) := by
  exact threshold slab_spectrum ha

theorem critical_increase (ha : a ∈ Ioc (0:ℝ) 1) :
    StrictMonoOn (fun x => qStar (slabRadius a x)) (Ici (mCrit slabRadius a)) := by
  exact heavy_increase slab_spectrum ha

theorem critical_mass_order : MonotoneOn (mCrit slabRadius) (Ioc 0 1) := by
  exact order_mass slab_spectrum

theorem critical_mass_bounds (ha : a ∈ Ioc (0:ℝ) 1) :
    a/8 < mCrit slabRadius a ∧
    (a < 1/4 → mCrit slabRadius a ≤ log (1/(1-4*a))/2) := by
  exact mass_bounds slab_spectrum ha

end
end Column.Slab
