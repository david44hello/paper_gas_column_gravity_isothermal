-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.EquationVersion
public import Column.Unique

@[expose] public section
namespace Column.Versions
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

variable {f F : Gas} {T α p P g θ : ℝ}

theorem pointwise_ae {t : ℝ} (h : val F t =ᵐ[space] val f t) :
    ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, F t x v = f t x v := by
  change ∀ᵐ x : ℝ, x ∈ Ioi (0:ℝ) → ∀ᵐ v : V, F t x v = f t x v
  rw [← ae_restrict_iff' measurableSet_Ioi]
  exact Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ioi 0)) (ν := volume) h

theorem split_launch {P : Launch → Prop} (h : ∀ᵐ q : Launch, P q) :
    ∀ᵐ a : ℝ, ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ, P ((a,y,z),d) := by
  have h₁ : ∀ᵐ a : Ray, ∀ᵐ d : ℝ, P (a,d) :=
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) h
  have h₂ : ∀ᵐ a : ℝ, ∀ᵐ yz : ℝ × ℝ, ∀ᵐ d : ℝ, P ((a,yz),d) :=
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) h₁
  filter_upwards [h₂] with a ha
  exact Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) ha

theorem Global.borel (hf : Global f g θ α p) :
    ∃ F : Gas, Solution F g θ α p ∧ ∀ t : ℝ, 0 ≤ t → val F t =ᵐ[space] val f t := by
  obtain ⟨G,hm,hn,he,hp⟩ := hf.toFlow.borel hf.gravity window_full fullEnd_meas
    (fun _ => le_rfl) start_ne_full
  have heq (t : ℝ) (ht : 0 ≤ t) := he t (mul_nonneg hf.gravity.le ht)
  refine ⟨G,⟨hf.gravity,hf.temp,hf.accommodation,hf.power,hm,hn,?_,?_⟩,heq⟩
  · obtain ⟨S,hS,hb⟩ := hf.uniform
    refine ⟨S,hS,fun t ht => ?_⟩
    filter_upwards [pointwise_ae (heq t ht),hb t ht] with x hx hb' hpos
    filter_upwards [hx hpos,hb' hpos] with v hv hv'
    rwa [hv]
  filter_upwards [split_launch hp] with a ha hap
  filter_upwards [ha] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd
  obtain ⟨hwall,hac⟩ := hd hap
  constructor
  · intro l r hl hlr hr hdl
    exact hac l r hl hlr hr hdl (hdl.trans (add_le_add_right hlr d))
  intro hdpos
  exact hwall hdpos.le hdpos

theorem Local.borel (hf : Local T α p P f) (hT : 0 < T) :
    ∃ F : Gas, OnInterval T α p P F ∧ ∀ t ∈ Icc 0 T, val F t =ᵐ[space] val f t := by
  obtain ⟨G,hm,hn,he,hp⟩ := hf.toFlow.borel one_pos (window_end T) (endAt_meas T)
    (fun _ => min_le_left _ _) (start_ne_end hT)
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) := he t (by simpa using ht)
  refine ⟨G,⟨hm,hn,?_,?_⟩,heq⟩
  · intro t ht
    filter_upwards [pointwise_ae (heq t ht),hf.bound t ht] with x hx hb hpos
    filter_upwards [hx hpos,hb hpos] with v hv hv'
    rwa [hv]
  filter_upwards [split_launch hp] with a ha hap
  filter_upwards [ha] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd
  obtain ⟨hwall,hac⟩ := hd hap
  refine ⟨fun hd' hpos => hwall ⟨hpos.le,hd'⟩ hpos,?_⟩
  intro l r hl hlr hr hdl hdr
  have hh := hac l r hl hlr hr ⟨hdl,(add_le_add_right hlr d).trans hdr⟩
    ⟨hdl.trans (add_le_add_right hlr d),hdr⟩
  simpa only [segment,div_one] using hh

/-- Theorems 2.1 and 10.1. Spatial equality almost everywhere at each time in the common interval
for solutions with the same initial data and possibly different bounds. -/
theorem unique_local {B : ℝ} (hf : Local T α p P f) (hg : Local T α p B F)
    (hp : 6 < p) (hα : α ∈ Icc (0:ℝ) 1) (hi : val f 0 =ᵐ[space] val F 0) :
    ∀ t ∈ Icc (0:ℝ) T, val f t =ᵐ[space] val F t := by
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · rwa [← h]
  have hT := h.trans_le ht.2
  obtain ⟨k,hk,hk'⟩ := hf.borel hT
  obtain ⟨l,hl,hl'⟩ := hg.borel hT
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have he := (hk' 0 h0).trans (hi.trans (hl' 0 h0).symm)
  exact (hk' t ht).symm.trans ((Stability.uniqueness hk hl hp hα he t ht).trans (hl' t ht))

end
end Column.Versions
