-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MassSplit
public import Column.LowLimit
public import Column.LateLoss
public import Column.Inherit

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Falling Mirror
variable {θ m H M : ℝ} {u w : V} {f : Gas} {T : ℕ → ℝ}

theorem one_clock : clock univ = 1 := by
  simp [clock,Real.volume_Ioo]

theorem average_bound (hp : pathEstimate f m) {t : ℝ} (ht : 1 ≤ t)
    {κ : ℝ} (hκ : κ ∈ Ioc (0:ℝ) 1) (hθ : 0 < θ) (hu : u 0 = 0) :
    above κ (val f t) (cloud m 1 θ u) ≤
      (∫⁻ s, discrepancy (val f (t-1+s)) (cloud m 1 θ u) ∂clock) +
      variation (Icc (t-1) t) f full 1 κ := by
  let K := variation (Icc (t-1) t) f full 1 κ
  calc
    _ = ∫⁻ _ : ℝ, above κ (val f t) (cloud m 1 θ u) ∂clock := by
      rw [lintegral_const,one_clock,mul_one]
    _ ≤ ∫⁻ s, discrepancy (val f (t-1+s)) (cloud m 1 θ u) + K ∂clock := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem measurableSet_Ioo).mono (fun s hs => hp t ht κ hκ θ hθ u hu s hs)
    _ = _ := by rw [lintegral_add_right _ measurable_const,lintegral_const,one_clock,mul_one]

theorem at_endpoint (h : MirrorBounds f m M H w) (hm : 0 < m)
    (hp : pathEstimate f m) (hθ : 0 < θ) (hu : u 0 = 0)
    (hc : mass (cloud m 1 θ u) = ENNReal.ofReal m)
    (ht : Tendsto T atTop atTop)
    (hd : Tendsto (fun n => ∫⁻ s, discrepancy (val f (T n-1+s)) (cloud m 1 θ u) ∂clock)
      atTop (𝓝 0)) :
    Tendsto (fun n => discrepancy (val f (T n)) (cloud m 1 θ u)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  have hq := low_limit (cloud_meas m 1 θ u) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc.le)
  have hδ : 0 < ε/4 := ENNReal.div_pos he.ne' (by norm_num)
  have hne : ∀ᶠ κ in 𝓝[>] (0:ℝ), κ ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨κ,hκ,hsmall⟩ := (hne.and
    (ENNReal.tendsto_nhds_zero.mp hq _ hδ)).exists
  have hlose := (variation_zero h hκ).comp ht
  have hboth := hd.add hlose
  rw [zero_add] at hboth
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ENNReal.tendsto_nhds_zero.mp hboth _ hδ] with i hi hi'
  have ht' : 0 ≤ T i := by linarith
  have hstart := distance_bound (gas_slice h (T i)) (cloud_meas m 1 θ u)
    (fun z => h.gas.nonneg _ _ _)
    (fun z => by unfold cloud barometric; positivity)
    ((h.mass_eq _ ht').trans hc.symm) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc.le) κ
  refine hstart.trans ((mul_le_mul_right (add_le_add
    ((average_bound hp hi hκ hθ hu).trans hi') hsmall) _).trans ?_)
  rw [← two_mul, ← mul_assoc, show (2:ℝ≥0∞)*2 = 4 by norm_num, ENNReal.mul_div_cancel
    (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num)]

end
end Column.Isolated
