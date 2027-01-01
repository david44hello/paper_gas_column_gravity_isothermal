-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LastTime
public import Column.Classification
public import Column.IsolatedLimit

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Falling
variable {θ m H M : ℝ} {u w : V} {f G : Gas} {T : ℕ → ℝ}

theorem frame_m (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2)) :
    Measurable (sample G) := by
  unfold sample
  refine Measurable.ite ?_ (hG.comp (show Measurable
    (fun p : Falling.Event => ((p.1,p.2.1),p.2.2)) by fun_prop)) measurable_const
  exact (measurableSet_Ioo.preimage measurable_fst).inter
    (measurableSet_lt (show Measurable (fun p : Falling.Event => p.1^2/2) by fun_prop)
      measurable_snd.fst)

theorem original_m (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2))
    (s : ℝ) : Measurable (original G s) := by
  have hV : Measurable (fallingVelocity s) := by
    have he : fallingVelocity s = (fun v : V => v + !₂[s,0,0]) := by
      funext v
      ext i
      fin_cases i
      · rfl
      · exact (add_zero (v 1)).symm
      · exact (add_zero (v 2)).symm
    rw [he]
    fun_prop
  exact hG.comp ((measurable_const.prodMk (measurable_fst.add measurable_const)).prodMk
    (hV.comp measurable_snd))

theorem window_profile (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2))
    (he : ∀ᵐ s ∂clock, ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      G s (x+s^2/2) (fallingVelocity s v) = barometric m 1 θ (energy 1 x (v-u))) (t : ℝ) :
    (∫⁻ s, discrepancy (val f (t-1+s)) (original G s) ∂clock) =
      ∫⁻ s, discrepancy (val f (t-1+s)) (cloud m 1 θ u) ∂clock := by
  apply lintegral_congr_ae
  filter_upwards [he] with s hs
  have hm := measurableSet_eq_fun (original_m hG s) (cloud_meas m 1 θ u)
  have heq : original G s =ᵐ[space] cloud m 1 θ u := by
    refine (Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Ioi (0:ℝ))) (ν := volume)
      (p := fun z : Point => original G s z = cloud m 1 θ u z) hm).mpr ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact hs
  apply lintegral_congr_ae
  filter_upwards [heq] with z hz
  rw [hz]


end
end Column.Isolated
