-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PastLimits

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape
variable {m α q σ : ℝ} {G : Grid} {D P Z : State} {u : History}

theorem stationary.scale (h : stationary m α q D) (k : ℝ) :
    stationary m α q (k • D) := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨_,hu.scale k,fun t ht => ?_⟩
  filter_upwards [he t ht] with z hz
  simp only [Pi.smul_apply,hz,fixed]

theorem stationary.divide (h : stationary m α q D) :
    stationary m α q (normed D) := by
  have he : normed D = (size D)⁻¹ • D := by
    funext z
    simp only [normed,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [he]
  exact h.scale _

theorem stationary.finite (h : stationary m α q D) (hq : 5 < q) :
    Integrable D space ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ z ∂space, |D z| ≤ B := by
  obtain ⟨u,hu,he⟩ := h
  have hz := he 0 le_rfl
  refine ⟨((hu.regular hq).slice 0 le_rfl).congr hz,?_⟩
  obtain ⟨C,hC,hb⟩ := hu.decay
  refine ⟨C,hC,?_⟩
  filter_upwards [space_pos,hb 0 le_rfl,hz] with z hp h₀ he'
  change u 0 z = D z at he'
  rw [← he']
  have hE : 0 < energy 1 z.1 z.2 := by unfold energy; positivity
  exact h₀.trans (mul_le_of_le_one_right hC
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)))

theorem stationary.mass_zero (h : stationary m α q D) : ∫ z, D z ∂space = 0 := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨s,hs,hs'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((isOpen_Iio (a := (0:ℝ))).measure_pos volume nonempty_Iio).ne'
    (ae_restrict_of_ae hu.nullMass)
  exact (integral_congr_ae (he s (le_of_lt hs)).symm).trans (hs' hs)

theorem normalized.pos (h : Comparison G P Z m α q σ) (hq : 5 < q)
    (hD : normalized m α q P Z D) : 0 < size D := by
  obtain ⟨⟨v,hv,hv'⟩,C,hC,hD'⟩ := hD
  have hr := hv.regular hq
  have he : Cascade.unitProfile (solutions m α q hq)
      (observe (fixed P)) (observe (fixed Z)) (observe v) := by
    refine ⟨⟨v,hv,rfl⟩,(observed_unit h hr).mpr ⟨C,hC,fun t ht => ?_⟩⟩
    filter_upwards [hv' t ht,hD'] with z hz hz'
    rw [hz]
    exact hz'
  have hlim := (h.estimates hq).means he.1
  rw [(h.estimates hq).unit he] at hlim
  have hi : Integrable D space := (hr.slice 0 le_rfl).congr (hv' 0 le_rfl)
  have hh : 0 ≤ size D := integral_nonneg fun _ => abs_nonneg _
  by_contra! hn
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z => abs_nonneg (D z)) hi.abs).mp (le_antisymm hn hh)
  have ho : observe v = 0 := by
    apply (zero_iff hr).mpr
    intro t ht
    filter_upwards [hv' t ht,hz] with z hvz hz'
    exact hvz.trans (abs_eq_zero.mp hz')
  rw [ho] at hlim
  simp only [map_zero] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

end
end Column.Ancient
