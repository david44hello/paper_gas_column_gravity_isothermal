-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {u v : History} {α a y z d : ℝ}

theorem reflection_add (hu : reflection α u a y z d) (hv : reflection α v a y z d) :
    reflection α (u+v) a y z d := by
  intro hd
  obtain ⟨hfu, hwu⟩ := hu hd
  obtain ⟨hfv, hwv⟩ := hv hd
  unfold fluxFinite IntegrableOn at hfu hfv
  have hsum : (fun w : V => |w 0| * (u d (0,w) + v d (0,w))) =
      (fun w : V => |w 0| * u d (0,w) + |w 0| * v d (0,w)) := by
    funext w
    exact mul_add _ _ _
  constructor
  · unfold fluxFinite IntegrableOn
    simp only [Pi.add_apply]
    rw [hsum]
    exact hfu.add hfv
  · simp only [Pi.add_apply]
    rw [hwu, hwv]
    unfold outgoing
    rw [hsum, integral_add hfu hfv]
    ring

theorem reflection_scale (hu : reflection α u a y z d) (k : ℝ) :
    reflection α (k • u) a y z d := by
  intro hd
  obtain ⟨hfu, hwu⟩ := hu hd
  unfold fluxFinite IntegrableOn at hfu
  have hscale : (fun w : V => |w 0| * (k * u d (0,w))) =
      (fun w : V => k * (|w 0| * u d (0,w))) := by
    funext w
    exact mul_left_comm _ _ _
  constructor
  · unfold fluxFinite IntegrableOn
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hscale]
    exact hfu.const_mul k
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [hwu]
    unfold outgoing
    rw [hscale, integral_const_mul]
    ring

end
end Column.Ancient
