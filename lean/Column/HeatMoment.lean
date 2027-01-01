-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatEstimate

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {T α p P m : ℝ} {f F : Gas}

def momentBudget (f : Gas) (m : ℝ) :=
  2*(mass (val f 0)).toReal + 4*(budget f m + ∫ z, gauss (1/2) z ∂space)

theorem entropy_congr {t : ℝ} (he : val F t =ᵐ[space] val f t) :
    entropy F m t = entropy f m t := by
  apply lintegral_congr_ae
  filter_upwards [he] with z hz
  rw [hz]

theorem budget_congr (he : val F 0 =ᵐ[space] val f 0) :
    momentBudget F m = momentBudget f m := by
  have hu : mass (val F 0) = mass (val f 0) :=
    lintegral_congr_ae (he.mono fun _ h => congrArg ENNReal.ofReal h)
  rw [momentBudget,momentBudget,budget,budget,hu,entropy_congr he]

theorem thermal_bound (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (hP : 0 ≤ P) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤) :
    Integrable (fun z : Point => (2+2*energy 1 z.1 z.2)*val f T z) space ∧
    (∫ z : Point, (2+2*energy 1 z.1 z.2)*val f T z ∂space) ≤ momentBudget f m := by
  obtain ⟨δ,hd,hi,hb⟩ := heat_estimate hf hT hp hP ha hm hH
  have hgauss : Integrable (gauss (1/2)) space := gauss_int (by norm_num)
  have hv := (first_moment_control hf ⟨hT,le_rfl⟩ hp hP).1
  have hm' : (∫ z, val f T z ∂space) = (mass (val f 0)).toReal := by
    refine Eq.trans ?_ (mass_start hf hT hp hP)
    rcases hT.eq_or_lt with h | h
    · rw [←h]
    exact interval_conservation hf h hp hP
  have hs : Integrable (fun z => ent δ f T z + gauss (1/2) z) space := hi.add hgauss
  let B := fun z => 2*val f T z + 4*(ent δ f T z + gauss (1/2) z)
  have hB : Integrable B space := (hv.const_mul 2).add (hs.const_mul 4)
  have hle : ∀ᵐ z ∂space, ‖(2+2*energy 1 z.1 z.2)*val f T z‖ ≤ B z := by
    filter_upwards [Isolated.positive (g := 1) one_pos] with z he
    change 0 ≤ energy 1 z.1 z.2 at he
    have hn : 0 ≤ val f T z := hf.nonneg _ _ _
    rw [Real.norm_of_nonneg (by positivity)]
    have hl := heat_moment hd hn he
    unfold B ent gauss
    rw [show -(1/2:ℝ)*energy 1 z.1 z.2 = -energy 1 z.1 z.2/2 by ring]
    linarith only [hl]
  have hmeas : Measurable (val f T) := hf.at_time T
  have hfin := hB.mono' (((measurable_const.add (measurable_const.mul (E_meas 1))).mul
    hmeas).aestronglyMeasurable) hle
  refine ⟨hfin,(integral_mono_ae hfin hB
    (hle.mono fun z hz => (le_trans (le_abs_self _) hz))).trans ?_⟩
  unfold B momentBudget
  rw [integral_add (hv.const_mul 2) (hs.const_mul 4),
    integral_const_mul,integral_const_mul,integral_add hi hgauss,hm']
  linarith only [hb]

end
end Column.HTheorem
