-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LimitAE
public import Column.RelativeEnergy
public import Column.TemperatureBounds

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {m M H θ : ℝ} {u w : V} {T : ℕ → ℝ}

theorem inherit_integral {F : ℕ → Point → ℝ≥0∞} {G : Point → ℝ≥0∞} {a : ℝ≥0∞}
    (hm : ∀ i, Measurable (F i))
    (hl : ∀ᵐ z ∂space, Tendsto (fun i => F i z) atTop (𝓝 (G z)))
    (hb : ∀ᶠ i in atTop, (∫⁻ z, F i z ∂space) ≤ a) :
    (∫⁻ z, G z ∂space) ≤ a := by
  have he : G =ᵐ[space] fun z => liminf (fun i => F i z) atTop :=
    hl.mono fun z hz => hz.liminf_eq.symm
  rw [lintegral_congr_ae he]
  exact (lintegral_liminf_le hm).trans
    ((liminf_le_liminf (u := fun _ : ℕ => a) hb).trans_eq tendsto_const_nhds.liminf_eq)

theorem inherited (h : MirrorBounds f m M H w) (hm : 0 < m) (hM : 0 ≤ M) (ht : 0 < θ)
    (hT : Tendsto T atTop atTop)
    (hd : Tendsto (fun n => discrepancy (val f (T n)) (cloud m 1 θ u)) atTop (𝓝 0)) :
    entropySize (cloud m 1 θ u) ≤ ENNReal.ofReal H ∧
    ∀ a : V, a 0 = 0 → relative (cloud m 1 θ u) a ≤
      ENNReal.ofReal (M+m*(‖w-a‖^2/2)) := by
  obtain ⟨j,hj,hlim⟩ := ae_subseq (fun n => gas_slice h (T n)) (cloud_meas _ _ _ _) hd
  have htime : ∀ᶠ n in atTop, 0 ≤ T (j n) :=
    (hT.comp hj.tendsto_atTop).eventually (eventually_ge_atTop _)
  let U (n : ℕ) := val f (T (j n))
  have hm' (n : ℕ) : Measurable (U n) := gas_slice h _
  constructor
  · apply inherit_integral (F := fun n z => ENNReal.ofReal (U n z * |log (U n z)|))
    · intro n
      exact ENNReal.measurable_ofReal.comp ((hm' n).mul
        (continuous_abs.measurable.comp (Real.measurable_log.comp (hm' n))))
    · filter_upwards [hlim] with z hz
      have hp : 0 < cloud m 1 θ u z := by
        rw [cloud_form]
        exact mul_pos (peak_pos hm ht) (exp_pos _)
      exact ENNReal.tendsto_ofReal (hz.mul (hz.log hp.ne').abs)
    exact htime.mono (fun _ hi => h.entropy _ hi)
  intro a ha
  apply inherit_integral (F := fun n z => ENNReal.ofReal (energy 1 z.1 (z.2-a) * U n z))
  · intro n
    exact ENNReal.measurable_ofReal.comp
      ((show Measurable (fun z : Point => energy 1 z.1 (z.2-a)) by unfold energy; fun_prop).mul
        (hm' n))
  · filter_upwards [hlim] with z hz
    exact ENNReal.tendsto_ofReal (hz.const_mul _)
  exact htime.mono (fun _ hi => h.relative_le hm hM _ hi a ha)

end
end Column.Isolated
