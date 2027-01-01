-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Column.Equilibrium
public import Column.Surface

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {m p α a y z d : ℝ}

def deviation (f : Gas) (m a y z d u : ℝ) :=
  |traceVal f 1 a y z d u - barometric m 1 1 (shell a y z)|

theorem outgoing_diff (k l : Gas) (d : ℝ) (v : V) :
    |outgoing 1 (k (d/1) 0) v - outgoing 1 (l (d/1) 0) v| ≤
      |incoming k d - incoming l d| := by
  unfold outgoing incoming
  rw [div_one, ← mul_sub, abs_mul, abs_of_pos (by positivity :
    0 < exp (-‖v‖^2/(2*1))/(2*π*1^2))]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [div_le_one (by positivity)]
  refine le_trans (exp_le_one_iff.mpr ?_) (by linarith [Real.two_le_pi])
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

theorem wall_error (hα : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hd : 0 < d) (h : Wall f 1 1 α a y z d) :
    deviation f m a y z d 0 ≤
      (1-α)*deviation f m a y z (d-2*a) (2*a) + fluxError f m d := by
  let M := equilibrium m 1 1
  have he := equilibrium_wall one_pos one_pos hm α a y z d hd
  rw [equilibrium_trace one_pos,equilibrium_trace one_pos] at he
  let J := fun k : Gas => outgoing 1 (k (d/1) 0) (vel a y z 0)
  have hh : traceVal f 1 a y z d 0 - barometric m 1 1 (shell a y z) =
      (1-α)*(traceVal f 1 a y z (d-2*a) (2*a)-barometric m 1 1 (shell a y z)) +
      α*(J f - J M) := by
    dsimp only [J,M]
    linarith only [h hd,he]
  unfold deviation
  rw [hh]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hα.2),abs_of_pos hα.1]
  exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) hα.2).trans
    (outgoing_diff f M d _))

theorem all_intervals (hf : Solution f 1 1 α p) :
    ∃ P : ℝ, 0 < P ∧ ∀ T : ℝ, OnInterval T α p P f := by
  obtain ⟨M,hM,hb⟩ := hf.uniform
  refine ⟨M,hM,fun T => ⟨hf.measurable,hf.nonneg,?_,?_⟩⟩
  · intro t ht
    filter_upwards [hb t ht.1] with x hx hx'
    filter_upwards [hx hx'] with v hv
    simpa only [div_one,abs_of_nonneg (hf.nonneg _ _ _)] using hv
  filter_upwards [hf.equation] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd
  refine ⟨fun _ => hd.2,?_⟩
  intro l r hl hlr hr ht _
  simpa only [div_one] using hd.1 l r hl hlr hr ht

def onTrace (f : Gas) (p P a y z d : ℝ) :=
  0 ≤ d → ∀ u ∈ Icc (0:ℝ) (2*a),
    (1+2*shell a y z)^(p/2) * traceVal f 1 a y z d u ≤ P

theorem all_traces {P : ℝ} (hf : ∀ T : ℝ, OnInterval T α p P f) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ, onTrace f p P a y z d := by
  have h := fun n : ℕ => (hf (n+1)).contact_bound (by positivity)
  filter_upwards [ae_all_iff.mpr h] with a ha ha'
  filter_upwards [ae_all_iff.mpr fun n => ha n ha'] with y hy
  filter_upwards [ae_all_iff.mpr hy] with z hz
  filter_upwards [ae_all_iff.mpr hz] with d hd hd' u hu
  obtain ⟨n,hn⟩ := exists_nat_gt (d+u)
  exact hd n (by linarith) (by linarith [hu.1]) u hu ⟨by linarith [hu.1],by linarith⟩

end
end Column.WallDecay
