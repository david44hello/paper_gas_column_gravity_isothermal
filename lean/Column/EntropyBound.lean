-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.EntropyDensity
public import Column.Integrable
public import Column.EnergyTails

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {m S q t : ℝ}

def entropyMajorant (m S q : ℝ) (z : Point) :=
  ENNReal.ofReal (entropyCost m S * (1+2*energy 1 z.1 z.2)^(-(q-2)/2))

theorem finite_majorant (m S : ℝ) (hq : 7 < q) :
    (∫⁻ z, entropyMajorant m S q z ∂space) ≠ ⊤ := by
  have hF : Measurable (entropyMajorant m S q) := by
    unfold entropyMajorant energy
    fun_prop
  rw [space,lintegral_prod _ hF.aemeasurable]
  exact (integral_finite_of_decay (g := 1) (r := q-2) (F := fun x v =>
    entropyCost m S * (1+2*energy 1 x v)^(-(q-2)/2)) one_pos (by linarith)
    (cost_pos m S).le (Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => le_rfl)).ne

theorem entropy_le (hm : 0 < m) (q : ℝ)
    (hf : ∀ᵐ z ∂space, 0 ≤ val f t z ∧ val f t z ≤ S) :
    entropy f m t ≤ supError f 1 1 m t q * ∫⁻ z, entropyMajorant m S q z ∂space := by
  have hF : Measurable (entropyMajorant m S q) := by
    unfold entropyMajorant energy
    fun_prop
  rw [← lintegral_const_mul _ hF]
  apply lintegral_mono_ae
  have hd : ∀ᵐ z ∂space, ENNReal.ofReal (weightedError f 1 1 m t q z.1 z.2) ≤
      supError f 1 1 m t q := ae_le_essSup (by isBoundedDefault)
  filter_upwards [Isolated.positive one_pos,hf,hd] with z hz h hsup
  refine le_trans ?_ (mul_le_mul_left hsup _)
  have he : 0 ≤ energy 1 z.1 z.2 := hz
  have hr : 0 < 1+2*energy 1 z.1 z.2 := by positivity
  dsimp only [weightedError,entropyMajorant]
  rw [div_one,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (cost_bound hm he h.1 h.2).trans_eq ?_
  unfold val
  rw [show -(q-2)/2 = 1+ -(q/2) by ring,Real.rpow_add hr,Real.rpow_one,Real.rpow_neg hr.le]
  have hh := (Real.rpow_pos_of_pos hr (q/2)).ne'
  field_simp

theorem entropy_zero (hm : 0 < m) (hq : 7 < q)
    (hf : ∀ t : ℝ, 0 ≤ t → ∀ᵐ z ∂space, 0 ≤ val f t z ∧ val f t z ≤ S)
    (hs : Tendsto (fun t => supError f 1 1 m t q) atTop (𝓝 0)) :
    Tendsto (entropy f m) atTop (𝓝 0) := by
  let A := ∫⁻ z, entropyMajorant m S q z ∂space
  have hA : A ≠ ⊤ := finite_majorant _ _ hq
  have hlim : Tendsto (fun t => supError f 1 1 m t q * A) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.mul_const hs (Or.inr hA))
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop 0,ENNReal.tendsto_nhds_zero.mp hlim ε he] with t ht hh
  exact (entropy_le hm q (hf t ht)).trans hh

end
end Column.WallDecay
