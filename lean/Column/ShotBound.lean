-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorTrack

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Mirror

private lemma abs_integral_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (F : α → ℝ) :
    ENNReal.ofReal |∫ a, F a ∂μ| ≤ ∫⁻ a, ENNReal.ofReal |F a| ∂μ := by
  simpa only [Real.eNorm_eq_ofReal_abs] using eNorm_integral_le_lintegral_eNorm (μ := μ) F

private lemma shotChange_eq (f : Gas) (κ t x : ℝ) (v w : V) (σ : Direction)
    (h : κ ≤ verticalEnergy (x,v)) :
    shotChange f κ (t,x) ((v,w),σ) =
      ENNReal.ofReal |speed (v,w) *
        (pairMass f (t,x) (after (v,w) σ) - pairMass f (t,x) (v,w))| := by
  have hv : κ ≤ vertical 1 (t,x) (v,w) := by
    apply h.trans
    simpa only [verticalEnergy, one_mul] using le_vertical 1 (t,x) (v,w)
  have hh : κ ≤ highest 1 (record ((t,x),((v,w),σ))) := by
    unfold highest record
    exact hv.trans (le_max_left _ _)
  have hs : 0 ≤ speed (v,w) := norm_nonneg _
  rw [shotChange, changes, cut, ite_eq_left hh]
  simp only [intensity, full, turn, record, one_mul]
  rw [abs_mul, abs_of_nonneg hs, ENNReal.ofReal_mul hs, abs_sub_comm]

theorem shot_bound (f : Gas) (κ t x : ℝ) (v : V) :
    highChange f κ t (x,v) ≤
      ∫⁻ w : V, ∫⁻ σ : Direction, shotChange f κ (t,x) ((v,w),σ) ∂angular := by
  by_cases h : κ ≤ verticalEnergy (x,v)
  · rw [highChange, cut, ite_eq_left h, netChange]
    refine le_trans (abs_integral_bound _) ?_
    apply lintegral_mono
    intro w
    refine le_trans (abs_integral_bound _) ?_
    apply lintegral_mono
    intro σ
    exact (shotChange_eq f κ t x v w σ h).symm.le
  · rw [highChange, cut, ite_eq_right h]
    exact bot_le

end
end Column.Isolated
