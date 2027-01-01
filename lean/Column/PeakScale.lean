-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CylinderPeak
public import Column.BandInitial
public import Column.BandScale

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Column.Units Versions
variable {f : Gas} {g b θ α p m q c t : ℝ}

theorem scale_peak (hg : 0 < g) (hb : 0 < b)
    (hfin : supError (convertGas g b f) 1 1 m (g*t/b) q < ⊤) :
    supError f g (b^2) m t q < ⊤ ∧
    (supError (convertGas g b f) 1 1 m (g*t/b) q).toReal ≤
      b^5/g * (supError f g (b^2) m t q).toReal := by
  have ha : 0 < b^2/g := by positivity
  have hA : 0 < b^5/g := by positivity
  let U := supError (convertGas g b f) 1 1 m (g*t/b) q
  let V₀ := supError f g (b^2) m t q
  have hU : ∀ᵐ z ∂space, ENNReal.ofReal
      (weightedError (convertGas g b f) 1 1 m (g*t/b) q z.1 z.2) ≤ U :=
    ae_le_essSup (by isBoundedDefault)
  have hV : ∀ᵐ z ∂space, ENNReal.ofReal
      (weightedError f g (b^2) m t q z.1 z.2) ≤ V₀ :=
    ae_le_essSup (by isBoundedDefault)
  have hv : V₀ < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := U.toReal/(b^5/g)))
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [(space_map (inv_pos.mpr ha) (inv_pos.mpr hb)).ae hU] with z hz
    have hle := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (hz.trans_eq (ENNReal.ofReal_toReal hfin.ne).symm)
    rw [weighted_scale hg hb,mul_inv_cancel_left₀ ha.ne',smul_inv_smul₀ hb.ne'] at hle
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hA).mpr hle)
  refine ⟨hv,?_⟩
  have hu : U ≤ ENNReal.ofReal (b^5/g * V₀.toReal) := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [(space_map ha hb).ae hV] with z hz
    rw [weighted_scale hg hb,ENNReal.ofReal_mul hA.le,ENNReal.ofReal_mul hA.le,
      ENNReal.ofReal_toReal hv.ne]
    exact mul_le_mul_of_nonneg_left hz zero_le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hA.le ENNReal.toReal_nonneg))

/-- The weighted supremum lower bound of Theorem 1.3. -/
theorem physical_peak (hg : 0 < g) (hθ : 0 < θ)
    (hf : ∀ T : ℝ, 0 < T → ∃ P, PhysicalLocal T g θ α p P f)
    (hp : 6 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hH : (∫⁻ z : Point, ENNReal.ofReal (relativeDensity (val f 0 z)
        (barometric m g θ (energy g z.1 z.2))) ∂space) ≠ ⊤)
    (hq : 6 < q) (hqp : q < p) (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1^2+v 2^2 ≤ θ →
      c*(1+‖v‖^2+x)^(-p/2) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      C*t^(-(p-q)) ≤ (supError f g θ m t q).toReal ∧ supError f g θ m t q < ⊤ := by
  let b := sqrt θ
  have hb : 0 < b := Real.sqrt_pos.mpr hθ
  have hs : b^2 = θ := Real.sq_sqrt hθ.le
  have hA : 0 < b^5/g := by positivity
  rw [← hs] at hf hH h₀ ⊢
  rw [← scale_entropy hg hb] at hH
  obtain ⟨a,ha',h⟩ := scale_cylinder hg hb hp hc h₀
  obtain ⟨C,hC,hc'⟩ := local_peak (local_scale hg hb hf) hp ha hm hH
    (by linarith : 0 ≤ q) hqp.le ha' h
  refine ⟨C*(g/b)^(-(p-q))/(b^5/g),by positivity,?_⟩
  filter_upwards [(rescale_late hg hb).eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (0:ℝ)] with t ht ht'
  obtain ⟨h₁,h₂⟩ := hc' (g*t/b) (zero_le_one.trans ht)
  obtain ⟨hfin,hle⟩ := scale_peak hg hb h₂
  refine ⟨?_,hfin⟩
  rw [div_mul_eq_mul_div,div_le_iff₀' hA]
  refine le_trans ?_ (h₁.trans hle)
  rw [max_eq_right ht,show g*t/b = g/b*t by ring,Real.mul_rpow (by positivity) ht',mul_assoc]

end
end Column.HTheorem
