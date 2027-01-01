-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.GlobalScale
public import Column.WallLimit

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Column.Units Versions Stability
variable {f : Gas} {m g θ b α p q : ℝ}

theorem transfer_sup (hg : 0 < g) (hb : 0 < b)
    (h : Tendsto (fun s => supError (convertGas g b f) 1 1 m s q) atTop (𝓝 0)) :
    Tendsto (fun t => supError f g (b^2) m t q) atTop (𝓝 0) := by
  have hx : 0 < b^2/g := by positivity
  have hA : 0 < b^5/g := by positivity
  have hs : Tendsto (fun t => g*t/b) atTop atTop :=
    (tendsto_id.const_mul_atTop hg).atTop_div_const hb
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases he : ε = ⊤
  · exact Eventually.of_forall fun _ => he.symm ▸ le_top
  have hc := mul_pos hA (ENNReal.toReal_pos hε.ne' he)
  filter_upwards [hs.eventually (ENNReal.tendsto_nhds_zero.mp h _ (ENNReal.ofReal_pos.mpr hc))]
    with t ht
  have hsup : ∀ᵐ z ∂space, ENNReal.ofReal
      (weightedError (convertGas g b f) 1 1 m (g*t/b) q z.1 z.2) ≤
        supError (convertGas g b f) 1 1 m (g*t/b) q := ae_le_essSup (by isBoundedDefault)
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [(space_map (inv_pos.mpr hx) (inv_pos.mpr hb)).ae hsup] with z hz
  have hle := (ENNReal.ofReal_le_ofReal_iff hc.le).mp (hz.trans ht)
  rw [weighted_scale hg hb,mul_inv_cancel_left₀ hx.ne',smul_inv_smul₀ hb.ne'] at hle
  exact (ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left hle hA)).trans_eq
    (ENNReal.ofReal_toReal he)

/-- The convergence assertion of Theorem 1.1 in physical units, given the
global estimate and the two late-time estimates on the normalized gas. -/
theorem physical_limit (hf : Global f g θ α p) (hm : 0 < m)
    (h : ∀ F : Gas, Solution F 1 1 α p →
      (∀ t : ℝ, 0 ≤ t → val F t =ᵐ[space] val (convertGas g (sqrt θ) f) t) →
      flightGrowth F m ∧ meanFlux F m) :
    ∀ q : ℝ, q < p → Tendsto (fun t => supError f g θ m t q) atTop (𝓝 0) := by
  let b := sqrt θ
  have hb : 0 < b := Real.sqrt_pos.mpr hf.temp
  have he : b^2 = θ := Real.sq_sqrt hf.temp.le
  obtain ⟨F,hF,hv⟩ := (global_scale hb (show Global f g (b^2) α p by rwa [he])).borel
  obtain ⟨hg,hj⟩ := h F hF hv
  intro q hq
  rw [← he]
  apply transfer_sup hf.gravity hb
  refine ((wall_limit hF hm hg hj).1 q hq).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  apply essSup_congr_ae
  filter_upwards [hv t ht] with z hz
  unfold val at hz
  unfold weightedError
  rw [hz]

end
end Column.WallDecay
