-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalData
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

private lemma heat_deriv {δ y : ℝ} (hd : 0 < δ) (hy : 0 ≤ y) (E : ℝ) :
    HasDerivAt (heat δ E) (slope δ E y) y := by
  have ha := (shifted_pos hd hy E).ne'
  have hb := (ref_pos E).ne'
  have hs : HasDerivAt (shifted δ E) 1 y := by
    unfold shifted
    exact (hasDerivAt_id' y).add_const (δ * reference E)
  have hl : HasDerivAt (slope δ E) (1 / shifted δ E y) y := by
    have h := (hs.div_const (reference E)).log (div_ne_zero ha hb)
    rw [show (1 / reference E) / (shifted δ E y / reference E) =
        1 / shifted δ E y by field_simp] at h
    exact h
  have h := ((hs.mul hl).sub hs).add_const (reference E)
  rw [one_mul, mul_one_div, div_self ha, add_sub_cancel_right] at h
  exact h

private lemma heat_support {δ x y : ℝ} (hd : 0 < δ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (E : ℝ) :
    heat δ E x - heat δ E y ≤ slope δ E x * (x-y) := by
  have hx' := shifted_pos hd hx E
  have hy' := shifted_pos hd hy E
  have hb := ref_pos E
  have h := density_nn hy'.le hx'
  have he : log (shifted δ E y / shifted δ E x) =
      slope δ E y - slope δ E x := by
    unfold slope
    rw [Real.log_div hy'.ne' hx'.ne', Real.log_div hy'.ne' hb.ne',
      Real.log_div hx'.ne' hb.ne']
    ring
  unfold relativeDensity at h
  rw [he] at h
  change shifted δ E x * slope δ E x - shifted δ E x + reference E -
      (shifted δ E y * slope δ E y - shifted δ E y + reference E) ≤ _
  unfold shifted at h ⊢
  linarith only [h]

private lemma heat_lipschitz {δ : ℝ} (hd : 0 < δ) (E : ℝ)
    {S : Set ℝ} (hc : IsCompact S) (hn : ∀ x ∈ S, 0 ≤ x) :
    ∃ K : ℝ≥0, LipschitzOnWith K (heat δ E) S := by
  have hcont : ContinuousOn (slope δ E) S := by
    intro x hx
    have hq : ContinuousAt (fun y => shifted δ E y / reference E) x := by
      unfold shifted
      fun_prop
    exact (hq.log (div_ne_zero (shifted_pos hd (hn x hx) E).ne'
      (ref_pos E).ne')).continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hcont
  have hb (x : ℝ) (hx : x ∈ S) : |slope δ E x| ≤ (C.toNNReal : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (hC x hx).trans (by simp)
  have hle (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) :
      heat δ E x - heat δ E y ≤ (C.toNNReal : ℝ) * |x-y| := by
    calc
      _ ≤ slope δ E x * (x-y) := heat_support hd (hn x hx) (hn y hy) E
      _ ≤ |slope δ E x * (x-y)| := le_abs_self _
      _ ≤ (C.toNNReal : ℝ) * |x-y| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hb x hx) (abs_nonneg _)
  refine ⟨C.toNNReal, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  refine abs_le.mpr ⟨?_, hle x hx y hy⟩
  have h := hle y hy x hx
  rw [abs_sub_comm y x] at h
  linarith only [h]

private lemma ac_comp_lipschitz {F G : ℝ → ℝ} {l r : ℝ} {K : ℝ≥0}
    (hf : AbsolutelyContinuousOnInterval F l r)
    (hg : LipschitzOnWith K G (F '' uIcc l r)) :
    AbsolutelyContinuousOnInterval (G ∘ F) l r := by
  have hm : MapsTo F (uIcc l r) (F '' uIcc l r) := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  exact hg.comp_absolutelyContinuousOnInterval hm hf

private lemma heat_ac {δ l r : ℝ} {F : ℝ → ℝ} (hd : 0 < δ) (E : ℝ)
    (hf : AbsolutelyContinuousOnInterval F l r) (hn : ∀ u, 0 ≤ F u) :
    AbsolutelyContinuousOnInterval (heat δ E ∘ F) l r := by
  have hc : IsCompact (F '' uIcc l r) :=
    isCompact_uIcc.image_of_continuousOn hf.continuousOn
  have hp : ∀ x ∈ F '' uIcc l r, 0 ≤ x := by
    rintro _ ⟨u, -, rfl⟩
    exact hn u
  obtain ⟨K,hK⟩ := heat_lipschitz hd E hc hp
  exact ac_comp_lipschitz hf hK

private lemma heat_change {δ l r : ℝ} {F G : ℝ → ℝ}
    (hd : 0 < δ) (E : ℝ)
    (hf : AbsolutelyContinuousOnInterval F l r)
    (hn : ∀ u, 0 ≤ F u)
    (hg : ∀ᵐ u : ℝ, u ∈ uIcc l r → HasDerivAt F (G u) u) :
    heat δ E (F r) - heat δ E (F l) =
      ∫ u in l..r, slope δ E (F u) * G u := by
  have hac := heat_ac hd E hf hn
  calc
    _ = ∫ u in l..r, deriv (heat δ E ∘ F) u :=
      hac.integral_deriv_eq_sub.symm
    _ = _ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hg] with u hu hmem
      have hu' : u ∈ uIcc l r := ⟨hmem.1.le, hmem.2⟩
      exact ((heat_deriv hd (hn u) E).comp u (hu hu')).deriv

theorem heat_increment {T α p P δ : ℝ} {f : Gas} (hf : OnInterval T α p P f)
    (hd : 0 < δ) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → 0 ≤ d+l → d+r ≤ T →
      along (ent δ f (d+r)) (a,y,z) r - along (ent δ f (d+l)) (a,y,z) l =
        ∫ u in l..r, along (prod δ f (d+u)) (a,y,z) u := by
  filter_upwards [hf.flights] with a ha
  intro ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hflight
  intro l r hl hlr hr hdl hdr
  obtain ⟨hac,hder⟩ := hflight.2 l r hl hlr hr hdl hdr
  have hn (u : ℝ) : 0 ≤ traceVal f 1 a y z d u :=
    hf.nonneg _ _ _
  have he (u : ℝ) : energy 1 (height 1 a u) (vel a y z u) = shell a y z := by
    apply energy_flight; norm_num
  have h := heat_change hd (shell a y z) hac hn hder
  unfold along
  rw [← mul_sub, intervalIntegral.integral_const_mul]
  simpa only [ent, prod, point, he, val, net, Q_eq, loss, traceVal,
    slice, div_one] using congrArg (fun x : ℝ => a * x) h

end
end Column.HTheorem
