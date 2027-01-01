-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Tactic

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {g m e₀ R : ℝ} {f : Gas} {u : State}

theorem positive (hg : 0 < g) : ∀ᵐ z ∂space, 0 ≤ E g z := by
  have hq : ∀ᵐ z ∂space, 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hq] with z hz
  exact add_nonneg (by positivity : (0:ℝ) ≤ ‖z.2‖^2/2) (mul_pos hg hz).le

theorem E_meas (g : ℝ) : Measurable (E g) := by
  unfold E energy
  fun_prop

theorem tail_meas (g R : ℝ) (hu : Measurable u) :
    Measurable (fun z => if R ≤ 1 + E g z then ENNReal.ofReal (E g z * u z) else 0) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_const.add (E_meas g)))
    (ENNReal.measurable_ofReal.comp ((E_meas g).mul hu)) measurable_const

theorem tail_smaller {r : ℝ} (hr : r ≤ R) (g : ℝ) (u : State) :
    tail g R u ≤ tail g r u := by
  apply lintegral_mono
  intro z
  dsimp only
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (hr.trans h)).elim
  all_goals exact zero_le


end
end Column.Isolated
