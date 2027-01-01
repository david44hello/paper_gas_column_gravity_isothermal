-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Version

@[expose] public section
namespace Column.Versions
open MeasureTheory Filter Set Real Column.Stability
open scoped ENNReal Topology
noncomputable section

private lemma shrink_mem_Icc {l r u : ℝ} (hlr : l < r) (hu : u ∈ Icc l r)
    (n : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    shrink l r u n s ∈ Icc l r := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hd : 0 < (n : ℝ) + 1 := by positivity
  have hlow : l - u ≤ ((l + (r - l) * s) - u) / ((n : ℝ) + 1) := by
    apply (le_div_iff₀ hd).2
    linarith only [mul_nonneg (sub_nonneg.mpr hu.1) hn,
      mul_nonneg (sub_nonneg.mpr hlr.le) hs.1.le]
  have hhigh : ((l + (r - l) * s) - u) / ((n : ℝ) + 1) ≤ r - u := by
    apply (div_le_iff₀ hd).2
    linarith only [mul_nonneg (sub_nonneg.mpr hu.2) hn,
      mul_nonneg (sub_nonneg.mpr hlr.le) (sub_nonneg.mpr hs.2.le)]
  unfold shrink
  constructor
  · linarith only [hlow]
  · linarith only [hhigh]

private lemma shrink_tendsto {l r u : ℝ} (hlr : l < r) (hu : u ∈ Icc l r)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => shrink l r u n s) atTop (𝓝[Icc l r] u) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hN, hcast]
  have hzero : Tendsto
      (fun n : ℕ => ((l + (r - l) * s) - u) / ((n : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hconst : Tendsto (fun _ : ℕ => u) atTop (𝓝 u) :=
    tendsto_const_nhds
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [shrink, add_zero] using hconst.add hzero
  · exact Eventually.of_forall fun n => shrink_mem_Icc hlr hu n hs

theorem shrink_limit {l r u : ℝ} (hlr : l < r) (hu : u ∈ Icc l r)
    {F : ℝ → ℝ} (hc : ContinuousOn F (Icc l r)) :
    Tendsto (fun n : ℕ => ∫ s in Ioo (0:ℝ) 1, F (shrink l r u n s))
      atTop (𝓝 (F u)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hAE : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
      s ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have hconst : (∫ _s in Ioo (0 : ℝ) 1, F u) = F u := by
    rw [setIntegral_const]
    simp [Measure.real, Real.volume_Ioo]
  rw [← hconst]
  refine tendsto_integral_of_dominated_convergence
    (F := fun n s => F (shrink l r u n s))
    (f := fun _ => F u) (fun _ => C) ?_ ?_ ?_ ?_
  · intro n
    have hsh : Continuous (shrink l r u n) := by
      unfold shrink
      fun_prop
    have hcomp : ContinuousOn (fun s => F (shrink l r u n s))
        (Ioo (0 : ℝ) 1) :=
      hc.comp hsh.continuousOn (fun _ hs => shrink_mem_Icc hlr hu n hs)
    exact hcomp.aestronglyMeasurable measurableSet_Ioo
  · have hfin : volume (Ioo (0 : ℝ) 1) ≠ ∞ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    exact integrableOn_const hfin
  · intro n
    filter_upwards [hAE] with s hs
    exact hC _ (shrink_mem_Icc hlr hu n hs)
  · filter_upwards [hAE] with s hs
    exact (hc u hu).tendsto.comp (shrink_tendsto hlr hu hs)

end
end Column.Versions
