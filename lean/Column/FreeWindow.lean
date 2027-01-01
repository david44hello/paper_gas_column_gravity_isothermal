-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ChordPassage
public import Column.PairConstancy
public import Column.ClockSelection

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Falling
variable {m M H : ℝ} {f G : Gas} {w : V} {T : ℕ → ℝ}
  {F : ℝ → ℝ → Falling.Cell}

theorem agrees_on_active (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2))
    (hF : frameMeas F) (ha : agrees G F) :
    ∀ᵐ s ∂clock, ∀ᵐ z : Falling.Label, active s z →
      raysValue F (s,z) = G s (z.1+s*z.2 0) z.2 := by
  have hm := agrees_sample (frame_m hG).aemeasurable hF ha
  have hh : ∀ᵐ p : Falling.Event, sample G (shear p) = sample (cellGas F) (shear p) :=
    shear_preserving.quasiMeasurePreserving.ae hm
  have hh' : ∀ᵐ s : ℝ, ∀ᵐ z : Falling.Label,
      sample G (shear (s,z)) = sample (cellGas F) (shear (s,z)) :=
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) hh
  apply ae_restrict_of_ae
  filter_upwards [hh'] with s hs
  filter_upwards [hs] with z hz he
  unfold active at he
  simpa [raysValue,sample,shear,cellGas,region,he] using hz.symm

theorem window_free (h : MirrorBounds f m M H w) (hi : increments f)
    (hT : Tendsto T atTop atTop)
    (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2))
    (hc : ∀ᵐ s ∂clock, reachesSlice f G T s)
    (hF : frameMeas F) (ha : agrees G F)
    (hm : ∀ᵐ s ∂clock, frameMass s (F s) = ENNReal.ofReal m) :
    freeFlow F := by
  have he := agrees_on_active hG hF ha
  have hs : ∀ᵐ s ∂clock, s ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hp : ∀ᵐ s ∂clock, ∀ᵐ t ∂clock, ∀ᵐ z : Falling.Label,
      active s z → active t z → raysValue F (s,z) = raysValue F (t,z) := by
    filter_upwards [hs,hc,he] with s hs₀ hs' hs''
    filter_upwards [hs,hc,he] with t ht₀ ht' ht''
    filter_upwards [ray_equal h hi hT hG hs₀ ht₀ hs' ht',hs'',ht''] with z hz h₁ h₂ h₃ h₄
    exact (h₁ h₃).trans ((hz h₃ h₄).trans (h₂ h₄).symm)
  obtain ⟨D,hD,heq⟩ := ray_average (ray_integrable hF hm) (pair_constancy hF hp)
  exact unshear hF hD heq

theorem window_discrepancy_meas (h : MirrorBounds f m M H w)
    (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2)) (t : ℝ) :
    Measurable (fun s => discrepancy (val f (t-1+s)) (original G s)) := by
  have hv : Measurable (fun z : ℝ × Point => val f (t-1+z.1) z.2) :=
    h.gas.gas.comp (((measurable_const.add measurable_fst).prodMk measurable_snd.fst).prodMk
      measurable_snd.snd)
  have hj : Measurable (fun z : ℝ × Point =>
      ((z.1,z.2.1+z.1^2/2),fallingVelocity z.1 z.2.2)) := by
    unfold fallingVelocity
    fun_prop
  have h' : Measurable (Function.uncurry (original G)) := hG.comp hj
  exact (continuous_abs.measurable.comp (hv.sub h')).ennreal_ofReal.lintegral_prod_right'

theorem window_choice (h : MirrorBounds f m M H w) (hT : Tendsto T atTop atTop)
    (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2))
    (hc : Tendsto (fun n => ∫⁻ s, discrepancy (val f (T n-1+s)) (original G s) ∂clock)
      atTop (𝓝 0)) :
    (∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ s ∂clock, reachesSlice f G (T ∘ j) s) ∧
    (∀ᵐ s ∂clock, massAt G s = ENNReal.ofReal m) := by
  let d (n : ℕ) (s : ℝ) := discrepancy (val f (T n-1+s)) (original G s)
  obtain ⟨j,hj,hd⟩ := select_clock (d := d) (fun n => window_discrepancy_meas h hG (T n)) hc
  refine ⟨⟨j,hj,hd⟩,?_⟩
  filter_upwards [hd] with s hs
  rw [← original_mass hG s]
  apply window_mass (u := fun n => val f (T (j n)-1+s))
    (fun _ => gas_slice h _) (original_m hG s) _ hs
  filter_upwards [(hT.comp hj.tendsto_atTop).eventually (eventually_ge_atTop (1-s))] with n hn
  apply h.mass_eq
  simp only [Function.comp_apply] at hn
  linarith

end
end Column.Isolated
