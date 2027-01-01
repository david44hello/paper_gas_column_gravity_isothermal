-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorTrack
public import Column.CellMass

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Falling Mirror

theorem orbit_vertical (j : MirrorLabel) (t : ℝ) :
    verticalEnergy (orbit t j) = j.1.1^2 / 2 := by
  simp only [verticalEnergy,orbit,point,vel,height]
  change (j.1.1 - wrap (duration j.1) (j.2+t))^2 / 2 + _ = _
  ring

theorem orbit_energy {w : V} (hw : w 0 = 0) (j : MirrorLabel) (t : ℝ) :
    energy 1 (orbit t j).1 ((orbit t j).2 - w) =
      shell j.1.1 (j.1.2.1 - w 1) (j.1.2.2 - w 2) := by
  let s := wrap (duration j.1) (j.2+t)
  simp only [orbit,point,energy,realV_sq,PiLp.sub_apply,hw]
  change ((j.1.1-s-0)^2 + (j.1.2.1-w 1)^2 + (j.1.2.2-w 2)^2)/2 +
    1 * height 1 j.1.1 s = _
  unfold height shell
  ring

theorem cloud_orbit {w : V} (hw : w 0 = 0) (m θ l r : ℝ) (j : MirrorLabel) :
    cloud m 1 θ w (orbit r j) = cloud m 1 θ w (orbit l j) := by
  simp only [cloud,orbit_energy hw]

instance labels_sfinite : SFinite labels := by
  unfold labels
  infer_instance

theorem path_change {f : Gas} {κ m θ : ℝ} {w : V} (hw : w 0 = 0)
    {l r : ℝ} (j : MirrorLabel)
    (hi : val f r (orbit r j) - val f l (orbit l j) =
      ∫ t in Icc l r, netChange f t (orbit t j)) :
    cut κ (verticalEnergy (orbit r j))
        (ENNReal.ofReal |val f r (orbit r j) - cloud m 1 θ w (orbit r j)|) ≤
      ENNReal.ofReal |val f l (orbit l j) - cloud m 1 θ w (orbit l j)| +
        ∫⁻ t in Icc l r, highChange f κ t (orbit t j) := by
  rw [orbit_vertical,cloud_orbit hw m θ l r]
  by_cases hk : κ ≤ j.1.1^2/2
  · simp only [cut,hk,ite_true,highChange,orbit_vertical]
    refine (ENNReal.ofReal_le_ofReal (abs_sub_le _ (val f l (orbit l j)) _)).trans ?_
    rw [hi,ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),add_comm]
    apply add_le_add le_rfl
    simpa only [Real.eNorm_eq_ofReal_abs] using
      (eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Icc l r))
        (fun t => netChange f t (orbit t j)))
  simp only [cut,ite_eq_right hk,zero_le]

end
end Column.Isolated
