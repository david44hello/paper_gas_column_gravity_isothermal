-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandFunction
public import Column.HeatSpeed

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

def shellBand (A : ℝ) := Icc (A^2) (4*A^2)
def horizontal (H : ℝ) (v : V) :=
  v 1 ∈ Ioc (-H/2) (H/2) ∧ v 2 ∈ Ioc (-H/2) (H/2)

def strip (A H : ℝ) :=
  {z : Point | energy 1 z.1 z.2 ∈ shellBand A ∧ horizontal H z.2}

def bandMark (A H : ℝ) := (strip A H).indicator (fun _ : Point => (1:ℝ))
def gate (A H : ℝ) (q : Ray) := q.1 * bandMark A H (point q 0)

theorem strip_meas (A H : ℝ) : MeasurableSet (strip A H) := by
  have h₁ : Measurable (fun z : Point => z.2 1) := by fun_prop
  have h₂ : Measurable (fun z : Point => z.2 2) := by fun_prop
  exact ((E_meas 1) measurableSet_Icc).inter
    ((h₁ measurableSet_Ioc).inter (h₂ measurableSet_Ioc))

def firstGas (f : Gas) (t : ℝ) (z : Point) := (1+‖z.2‖)*val f t z
def bandField (A H K : ℝ) (b : ℝ → ℝ) (f : Gas) (t : ℝ) (z : Point) :=
  bandMark A H z * bandLog (b (energy 1 z.1 z.2)) K (val f t z)
def bandSource (A H K : ℝ) (b : ℝ → ℝ) (f : Gas) (t : ℝ) (z : Point) :=
  bandMark A H z * (bandSlope (b (energy 1 z.1 z.2)) K (val f t z) * net f t z)

theorem shell_point (q : Ray) (u : ℝ) :
    energy 1 (point q u).1 (point q u).2 = shell q.1 q.2.1 q.2.2 := by
  apply energy_flight
  norm_num

theorem bandMark_meas (A H : ℝ) : Measurable (bandMark A H) :=
  measurable_const.indicator (strip_meas A H)

theorem bandMark_point (A H : ℝ) (q : Ray) (u : ℝ) :
    bandMark A H (point q u) = bandMark A H (point q 0) := by
  have hmem : point q u ∈ strip A H ↔ point q 0 ∈ strip A H := by
    simp only [strip,mem_ofPred_eq]
    rw [shell_point,shell_point]
    simp [horizontal,point,vel]
  by_cases h : point q u ∈ strip A H
  · rw [bandMark,indicator_of_mem h,indicator_of_mem (hmem.mp h)]
  · rw [bandMark,indicator_of_notMem h,indicator_of_notMem (mt hmem.mpr h)]

theorem bandMark_nonneg (A H : ℝ) (z : Point) : 0 ≤ bandMark A H z :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem bandMark_le (A H : ℝ) (z : Point) : bandMark A H z ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le_one) _

theorem horizontal_bound {H : ℝ} {v : V} (hv : horizontal H v) :
    v 1 ^ 2 + v 2 ^ 2 ≤ H^2/2 := by
  have hs (x : ℝ) (hx : x ∈ Ioc (-H/2) (H/2)) : x^2 ≤ H^2/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2)]
  linarith [hs _ hv.1,hs _ hv.2]

end
end Column.HTheorem
