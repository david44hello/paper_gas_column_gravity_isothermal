-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TrackDecay
public import Column.IdentifyLimit
public import Column.LinearMass

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Rates Slab Versions

variable {G : Grid} {P Z D : State} {m α q σ p : ℝ} {f : Gas}

theorem GasData.balanced (h : GasData f m α p q) (hm : 0 < m) :
    Balanced (errorAt f m 1 1) := by
  obtain ⟨c,hc,h₀⟩ := h.floor
  rw [h.mass] at hm ⊢
  exact error_balance h.global_bound hm (gas_mass h.global_bound) hc h₀

theorem GasData.cluster (h : GasData f m α p q) (hm : 0 < m) (hq : 5 < q)
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
    ∃ (φ : ℕ → ℕ) (u : History), StrictMono φ ∧ Member m α q u ∧
      falling q (u 0) ∧ tracks (errorAt f m 1 1) p q (t ∘ φ) u := by
  obtain ⟨φ,u,hφ,hu,hl⟩ := identify_limit h.global_bound hm h.pointwise h.compact t ht
  have ht' := ht.comp hφ.tendsto_atTop
  exact ⟨φ,u,hφ,heavy_member h.global_bound h.pointwise hq ht' (h.balanced hm) hu hl,
    limit_falls h.global_bound hq (h.lower hq.le) ht' hl.terminal,hl⟩

theorem GasData.seed (h : GasData f m α p q) (hm : 0 < m) (hq : 5 < q) :
    ∃ u, Member m α q u ∧ ¬ pastEq u 0 := by
  obtain ⟨_,u,_,hu,hf,_⟩ := h.cluster hm hq _ tendsto_natCast_atTop_atTop
  exact ⟨u,hu,fun hz => hf.not_zero (hz 0 le_rfl)⟩

theorem GasData.light_direction (h : GasData f m α p q) (hm : 0 < m) (hq : q ≤ 5)
    (hr : rigid m α q) :
    scaledClusters (errorAt f m 1 1) p q (cloud m 1 1 0) := by
  intro t ht
  obtain ⟨φ,u,hφ,hu,hl⟩ := identify_limit h.global_bound hm h.pointwise h.compact t ht
  obtain ⟨r,hr',hd⟩ := light_decay h.global_bound h.pointwise hq
    (ht.comp hφ.tendsto_atTop) hl
  obtain ⟨k,hk⟩ := scalar_light hm hq hr' hu hd (linear_conserves hm) hr
  exact ⟨φ,k,hφ,fun h' => (h'.not_ge hq).elim,hl.congr_end (hk 0 le_rfl)⟩

theorem GasData.heavy_direction (h : GasData f m α p q) (hm : 0 < m) (hq : 5 < q)
    (hd : normalized m α q P Z D)
    (hp : ∀ᵐ z ∂space, 0 ≤ P z) (hs : 0 < σ) (hz : fastError q σ Z)
    (hmul : ∀ u, Member m α q u → ∃ k : ℝ, pastEq u (k • fixed D)) :
    scaledClusters (errorAt f m 1 1) p q D := by
  intro t ht
  obtain ⟨φ,u,hφ,hu,hf,hl⟩ := h.cluster hm hq t ht
  obtain ⟨k,hk⟩ := hmul u hu
  have he : u 0 =ᵐ[space] k • D := hk 0 le_rfl
  exact ⟨φ,k,hφ,fun _ => hf.positive hd hp hs hz he,hl.congr_end he⟩

/-- Light and critical cases, using conservation of the ancient mass
and rigidity for decay strictly faster than the fifth power. -/
theorem light (hm : 0 < m) (he : q = qStar (slabRadius α m))
    (hl : m ≤ mCrit slabRadius α) (h : GasData f m α p q)
    (hR : rigid m α q) :
    onCompacts atTop (fun t => normed (errorAt f m 1 1 t))
      (fun z => -(1/(2*m)) * barometric m 1 1 (energy 1 z.1 z.2)) := by
  have hq : q ≤ 5 := by
    rw [he,← not_lt,← ((critical_mass h.global_bound.accommodation).2 m hm).1]
    exact not_lt.mpr hl
  obtain ⟨c,hc',h₀⟩ := h.floor
  exact light_shape h.global_bound hm h.mass he hc' h₀ h.pointwise
    h.lower hl (h.light_direction hm hq hR)

/-- A single normalized limit for all gases with the same parameters.
One eligible gas supplies a nonzero member. The classification,
stationarity and independence of the limit then follow from the stated
analytic estimates. -/
theorem heavy (hm : 0 < m) (he : q = qStar (slabRadius α m))
    (hl : mCrit slabRadius α < m) (seed : ∃ f p, GasData f m α p q)
    (h : Comparison G P Z m α q σ) (hf : finalEstimate m α q P Z)
    (hz : fastError q σ Z) :
    ∃ D : State, normalized m α q P Z D ∧
      (∀ E, normalized m α q P Z E → E =ᵐ[space] D) ∧
      (∀ u, Member m α q u → ∃ k : ℝ, pastEq u (k • fixed D)) ∧
      0 < size D ∧ size (normed D) = 1 ∧ stationary m α q (normed D) ∧
      (∫ z, normed D z ∂space) = 0 ∧
      ∀ f p, GasData f m α p q →
        Tendsto (fun t => size (normed (errorAt f m 1 1 t) - normed D)) atTop (𝓝 0) := by
  obtain ⟨g,r,hg⟩ := seed
  have hq : 5 < q := he.symm ▸ ((critical_mass hg.global_bound.accommodation).2 m hm).1.mp hl
  obtain ⟨D,hD,hu,hM⟩ := classify h hq hf (hg.seed hm hq)
  have hp := normalized.pos h hq hD
  have hs := hD.1.divide
  refine ⟨D,hD,hu,hM,hp,size_normed hp,hs,hs.mass_zero,fun f p hx => ?_⟩
  obtain ⟨c,hc,h₀⟩ := hx.floor
  obtain ⟨hi,hb⟩ := hD.1.finite hq
  exact heavy_shape hx.global_bound hm hx.mass he hc h₀ hx.pointwise
    (hx.lower hq.le) hl hi hb (hx.heavy_direction hm hq hD h.main_nonneg h.gain hz hM)

end
end Column.Ancient
