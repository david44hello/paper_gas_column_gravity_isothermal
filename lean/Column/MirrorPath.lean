-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorSource
public import Column.MirrorPush
public import Column.LastTime

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Mirror
variable {f : Gas} {m M H T : ℝ} {w : V}

theorem path_total (h : Admissible f full) (κ : ℝ) {l b : ℝ}
    (hsub : Icc l b ⊆ Icc (T-1) T) :
    (∫⁻ j, (∫⁻ t in Icc l b, highChange f κ t (orbit t j)) ∂labels) ≤
      variation (Icc (T-1) T) f full 1 κ := by
  refine le_trans ?_ (change_on_path h κ (Icc (T-1) T) orbit_meas orbit_measure)
  exact lintegral_mono fun _ => lintegral_mono_set hsub

/-- Comparison with a drifting equilibrium on every unit interval.
The estimate uses no bound on the total number of collisions. -/
theorem mirror_path (h : Admissible f full) (hi : increments f) (m : ℝ) (_hm : 0 < m) :
    pathEstimate f m := by
  intro T hT κ _ θ _ u hu s hs
  let l := T-1+s
  have hl : 0 ≤ l := by unfold l; linarith [hs.1]
  have hlt : l ≤ T := by unfold l; linarith [hs.2]
  have hsub : Icc l T ⊆ Icc (T-1) T :=
    Icc_subset_Icc (by unfold l; linarith [hs.1]) le_rfl
  let M := cloud m 1 θ u
  let A (t : ℝ) (z : Point) := ENNReal.ofReal |val f t z-M z|
  have ha (t : ℝ) : Measurable (A t) := by
    have hv : Measurable (val f t) :=
      h.gas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact (continuous_abs.measurable.comp (hv.sub (cloud_meas m 1 θ u))).ennreal_ofReal
  let B : Point → ℝ≥0∞ := fun z => cut κ (verticalEnergy z) (A T z)
  have hb : Measurable B := cut_meas κ (by unfold verticalEnergy; fun_prop) (ha T)
  change (∫⁻ z, B z ∂space) ≤ (∫⁻ z, A l z ∂space) + _
  rw [← orbit_integral T hb,← orbit_integral l (ha l)]
  refine le_trans ?_ (add_le_add le_rfl (path_total h κ hsub))
  rw [← lintegral_add_left (show Measurable (fun j => A l (orbit l j)) from (ha l).comp (orbit_at l))]
  apply lintegral_mono_ae
  filter_upwards [hi] with j hj
  exact path_change hu j (hj l T hl hlt).2.2

/-- On each path the cutoff is conserved by the free reflected motion. -/
theorem mirror_change (h : Admissible f full) (hi : increments f)
    {l b : ℝ} (hl : 0 ≤ l) (hlb : l ≤ b)
    (hsub : Icc l b ⊆ Icc (T-1) T) (κ : ℝ) :
    (∫⁻ j, cut κ (verticalEnergy (orbit l j))
      (ENNReal.ofReal |val f b (orbit b j)-val f l (orbit l j)|) ∂labels) ≤
    variation (Icc (T-1) T) f full 1 κ := by
  refine le_trans ?_ (path_total h κ hsub)
  apply lintegral_mono_ae
  filter_upwards [hi] with j hj
  rw [(hj l b hl hlb).2.2]
  by_cases hk : κ ≤ j.1.1^2/2
  · simp only [orbit_vertical,cut,hk,ite_true,highChange]
    simpa only [Real.eNorm_eq_ofReal_abs] using
      (eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Icc l b))
        (fun t => netChange f t (orbit t j)))
  simp only [orbit_vertical,cut,ite_eq_right hk,zero_le]

end
end Column.Isolated
