-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandData
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open scoped NNReal

private lemma band_change {b K l r : ℝ} {F G : ℝ → ℝ} (hb : 0 < b) (hK : 0 ≤ K)
    (hf : AbsolutelyContinuousOnInterval F l r) (hn : ∀ u, 0 ≤ F u)
    (hg : ∀ᵐ u : ℝ, u ∈ uIcc l r → HasDerivAt F (G u) u) :
    bandLog b K (F r) - bandLog b K (F l) =
      ∫ u in l..r, bandSlope b K (F u) * G u := by
  have hlip : LipschitzOnWith (⟨1/b,by positivity⟩ : ℝ≥0) (bandLog b K) (Ici 0) := by
    apply (convex_Ici (0:ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := bandSlope b K) (fun y hy => (band_deriv hb hy).hasDerivWithinAt)
    intro y hy
    obtain ⟨-,-,-,h₀,h₁,-⟩ := band_values hb hK (show 0 ≤ y from hy)
    change ‖bandSlope b K y‖ ≤ 1/b
    rw [Real.norm_of_nonneg h₀]
    exact h₁
  have hm : MapsTo F (uIcc l r) (Ici 0) := fun x _ => hn x
  have hac := hlip.comp_absolutelyContinuousOnInterval hm hf
  refine hac.integral_deriv_eq_sub.symm.trans ?_
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hg] with u hu hu'
  exact ((band_deriv hb (hn u)).comp u (hu ⟨hu'.1.le,hu'.2⟩)).deriv

theorem band_increment {T α p P A H K : ℝ} {f : Gas} {b : ℝ → ℝ}
    (hf : OnInterval T α p P f) (hb : ∀ e, 0 < b e) (hK : 0 ≤ K) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → 0 ≤ d+l → d+r ≤ T →
      along (bandField A H K b f (d+r)) (a,y,z) r -
        along (bandField A H K b f (d+l)) (a,y,z) l =
        ∫ u in l..r, along (bandSource A H K b f (d+u)) (a,y,z) u := by
  filter_upwards [hf.flights] with a ha
  intro ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd
  intro l r hl hlr hr hdl hdr
  obtain ⟨hac,hder⟩ := hd.2 l r hl hlr hr hdl hdr
  have hn (u : ℝ) : 0 ≤ traceVal f 1 a y z d u := hf.nonneg _ _ _
  have h := band_change (hb (shell a y z)) hK hac hn hder
  simp only [along,bandField,bandSource,bandMark_point,shell_point]
  rw [← mul_sub,← mul_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  apply congrArg (fun s : ℝ => a * (bandMark A H (point (a,y,z) 0) * s))
  simpa only [point,val,net,Q_eq,loss,traceVal,slice,div_one] using h

end
end Column.HTheorem
