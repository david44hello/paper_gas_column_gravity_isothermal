-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CommonProfile

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Rates Slab Versions

variable {G : Grid} {P Z D : State} {m α q σ p : ℝ} {f : Gas} {u v : History}

theorem Comparison.proportional (h : Comparison G P Z m α q σ) (hq : 5 < q)
    (hv : Member m α q v) (hn : ¬ pastEq v 0) (hu : Member m α q u) :
    ∃ k : ℝ, pastEq u (k • v) := by
  have hu' : observe u ∈ solutions m α q hq := ⟨u,hu,rfl⟩
  have hv' : observe v ∈ solutions m α q hq := ⟨v,hv,rfl⟩
  have he := h.estimates hq
  let κ := Cascade.amplitude (observe (fixed P)) (observe (fixed Z))
  have ha : κ (observe v) ≠ 0 := fun hz =>
    hn ((zero_iff (hv.regular hq)).mp (he.vanish hv' hz))
  let k := κ (observe u) / κ (observe v)
  refine ⟨k,(observe_eq (hu.regular hq) ((hv.regular hq).scale k)).mp ?_⟩
  rw [observe_scale]
  apply sub_eq_zero.mp
  apply he.vanish ((solutions m α q hq).sub_mem hu' ((solutions m α q hq).smul_mem k hv'))
  rw [he.linear hu' hv']
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha).symm

theorem falling.same_sign {E : State} (hd : falling q D) (he : falling q E)
    {k : ℝ} (hk : E =ᵐ[space] k • D) : 0 < k := by
  obtain ⟨c,A,hc,h₁⟩ := hd
  obtain ⟨b,B,hb,h₂⟩ := he
  obtain ⟨z,⟨hd,he,heq⟩,hv,hE,hr,hpos⟩ := far (h₁.and (h₂.and hk)) (max A B)
  obtain ⟨ha,hb'⟩ := max_le_iff.mp hr
  have hp : 0 < D z := lt_of_lt_of_le (by positivity) (hd hv hE ha)
  have ht : 0 < E z := lt_of_lt_of_le (by positivity) (he hv hE hb')
  rw [heq,Pi.smul_apply,smul_eq_mul] at ht
  exact pos_of_mul_pos_left ht hp.le

theorem falling.size_pos (hd : falling q D) (hi : Integrable D space) :
    0 < size D := by
  have h₀ : 0 ≤ size D := integral_nonneg fun _ => abs_nonneg _
  by_contra! hn
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z => abs_nonneg (D z)) hi.abs).mp (le_antisymm hn h₀)
  exact hd.not_zero (hz.mono fun _ he => abs_eq_zero.mp he)

theorem GasData.direction_of_falling (h : GasData f m α p q) (hm : 0 < m) (hq : 5 < q)
    (hc : Comparison G P Z m α q σ) (hv : Member m α q v) (hl : falling q (v 0)) :
    scaledClusters (errorAt f m 1 1) p q (v 0) := by
  intro t ht
  obtain ⟨φ,u,hφ,hu,hf,hu'⟩ := h.cluster hm hq t ht
  obtain ⟨k,hk⟩ := hc.proportional hq hv (fun hz => hl.not_zero (hz 0 le_rfl)) hu
  have he : u 0 =ᵐ[space] k • v 0 := hk 0 le_rfl
  exact ⟨φ,k,hφ,fun _ => hl.same_sign hf he,hu'.congr_end he⟩

/-- The common unit norm limit does not need a rate for the
remainder in the stationary profile. Two falling limits must point
in the same direction by positivity on their common incoming cone. -/
theorem heavy_direction (hm : 0 < m) (he : q = qStar (slabRadius α m))
    (hl : mCrit slabRadius α < m) (seed : ∃ f p, GasData f m α p q)
    (h : Comparison G P Z m α q σ) :
    ∃ D : State, size D = 1 ∧ (∫ z, D z ∂space) = 0 ∧ stationary m α q D ∧
      ∀ f p, GasData f m α p q →
        Tendsto (fun t => size (normed (errorAt f m 1 1 t) - D)) atTop (𝓝 0) := by
  obtain ⟨g,r,hg⟩ := seed
  have hq : 5 < q := he.symm ▸ ((critical_mass hg.global_bound.accommodation).2 m hm).1.mp hl
  obtain ⟨_,v,_,hv,hfall,_⟩ := hg.cluster hm hq _ tendsto_natCast_atTop_atTop
  have hs : stationary m α q (v 0) := ⟨v,hv,h.all_stationary hq hv⟩
  obtain ⟨hi,hb⟩ := hs.finite hq
  refine ⟨normed (v 0),size_normed (hfall.size_pos hi),hs.divide.mass_zero,
    hs.divide,fun f p hx => ?_⟩
  obtain ⟨c,hc,h₀⟩ := hx.floor
  exact heavy_shape hx.global_bound hm hx.mass he hc h₀ hx.pointwise
    (hx.lower hq.le) hl hi hb (hx.direction_of_falling hm hq h hv hfall)

end
end Column.Ancient
