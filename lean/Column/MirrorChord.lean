-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FreeArc
public import Column.DriftMeasure
public import Column.MirrorPath

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Mirror
variable {l b T m M H κ : ℝ} {u v : State} {f : Gas} {w : V}

def chordCost (κ δ : ℝ) (u v : State) (z : Point) :=
  if 0 < (drift δ z).1 then cut κ (verticalEnergy z) (ENNReal.ofReal |u z-v (drift δ z)|)
  else 0

theorem vertical_meas : Measurable verticalEnergy := by
  unfold verticalEnergy
  fun_prop

theorem chordCost_meas (hu : Measurable u) (hv : Measurable v) (κ δ : ℝ) :
    Measurable (chordCost κ δ u v) := by
  have hd : Measurable (drift δ) := (drift_preserving δ).measurable
  exact Measurable.ite (measurableSet_lt measurable_const hd.fst)
    (cut_meas _ vertical_meas
      (continuous_abs.measurable.comp (hu.sub (hv.comp hd))).ennreal_ofReal) measurable_const

private theorem gap_three (x y a b : ℝ) :
    ENNReal.ofReal |a-b| ≤ ENNReal.ofReal |x-a| +
      (ENNReal.ofReal |y-b| + ENNReal.ofReal |y-x|) := by
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm x a,abs_sub_comm y x,add_comm |y-b|]
  exact (abs_sub_le a x b).trans (add_le_add le_rfl (abs_sub_le x y b))

theorem chord_point {j : MirrorLabel} (hj : 0 < j.1.1) (l b κ : ℝ)
    (u v F G : State) :
    chordCost κ (b-l) u v (orbit l j) ≤
      ENNReal.ofReal |F (orbit l j)-u (orbit l j)| +
      (ENNReal.ofReal |G (orbit b j)-v (orbit b j)| +
       cut κ (verticalEnergy (orbit l j)) (ENNReal.ofReal |G (orbit b j)-F (orbit l j)|)) := by
  unfold chordCost
  split_ifs with h
  · rw [← orbit_drift hj l b h]
    unfold cut
    split
    · exact gap_three _ _ _ _
    exact zero_le
  exact zero_le

theorem chord_bound (h : MirrorBounds f m M H w) (hi : increments f)
    (hl : 0 ≤ l) (hlb : l ≤ b) (hsub : Icc l b ⊆ Icc (T-1) T)
    (hu : Measurable u) (hv : Measurable v) (κ : ℝ) :
    (∫⁻ z, chordCost κ (b-l) u v z ∂space) ≤
      discrepancy (val f l) u + (discrepancy (val f b) v + variation (Icc (T-1) T) f full 1 κ) := by
  have hm {t : ℝ} {D : State} (hd : Measurable D) :
      Measurable (fun z => ENNReal.ofReal |val f t z-D z|) :=
    (continuous_abs.measurable.comp ((gas_slice h t).sub hd)).ennreal_ofReal
  unfold discrepancy
  rw [← orbit_integral l (chordCost_meas hu hv _ _),← orbit_integral l (hm (t := l) hu),
    ← orbit_integral b (hm (t := b) hv)]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl
    (mirror_change h.gas hi hl hlb hsub κ)))
  have hm' (t : ℝ) {D : State} (hd : Measurable D) :
      Measurable (fun j => ENNReal.ofReal |val f t (orbit t j)-D (orbit t j)|) :=
    (hm (t := t) hd).comp (orbit_at t)
  rw [← lintegral_add_left (hm' b hv),← lintegral_add_left (hm' l hu)]
  exact lintegral_mono_ae (label_pos.mono fun _ hj => chord_point hj _ _ _ _ _ _ _)

end
end Column.Isolated
