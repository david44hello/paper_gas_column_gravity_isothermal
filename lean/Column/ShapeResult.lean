-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeNormalize
public import Column.GasMass
public import Column.CriticalMass

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

open Slab Rates Versions
variable {f : Gas} {g θ a p m Q c : ℝ}

theorem cloud_bound (hg : 0 < g) (ht : 0 < θ) (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ z ∂space, |cloud m g θ 0 z| ≤ B := by
  let A := m*g/θ*(2*π*θ)^(-(3:ℝ)/2)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A,ha,?_⟩
  filter_upwards [space_pos] with z hz
  have hE : 0 < energy g z.1 z.2 := by unfold energy; positivity
  rw [abs_of_nonneg (cloud_nonneg hg ht hm _ _)]
  simp only [cloud,sub_zero,barometric]
  exact mul_le_of_le_one_right ha (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hE.le) ht.le))

/-- Theorems 1.8(i) and 13.2(i) given compactness and identification of
the local limits up to a scalar. Tightness is derived only for the deficit. -/
theorem light_shape (hf : Global f g θ a p)
    (hm : 0 < m) (hm' : m = initialMass f) (he : Q = qStar (slabRadius a m))
    (hc : 0 < c) (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy g x v/θ)^(-p/2) ≤ f 0 x v)
    (hu : Pointwise f g θ m p Q)
    (hs : 5 ≤ Q → ConeRate.incoming_cone f g θ m p Q)
    (hl : m ≤ mCrit slabRadius a)
    (hk : scaledClusters (errorAt f m g θ) p Q (cloud m g θ 0)) :
    onCompacts atTop (fun t => normed (errorAt f m g θ t))
      (fun z => -(1/(2*m)) * barometric m g θ (energy g z.1 z.2)) := by
  have hQ : Q ≤ 5 := by
    rw [he,← not_lt,← ((critical_mass hf.accommodation).2 m hm).1]
    exact not_lt.mpr hl
  have h₆ : Q < 6 := by linarith
  obtain ⟨A,hA,ha⟩ := raw_lower hf hm hc h₀ hs hu h₆
  obtain ⟨C,hC,hu'⟩ := raw_upper hf hu h₆
  have hlog : logBound (errorAt f m g θ) g θ := by
    rcases hQ.eq_or_lt with heq|hlt
    · rw [heq] at hu ha
      exact log_critical hf hu hA ha
    exact log_light hf hlt hu hA ha
  obtain ⟨B,hB,hv⟩ := cloud_bound hf.gravity hf.temp hm
  have hclus : lightClusters (errorAt f m g θ) (cloud m g θ 0) := by
    intro τ ht
    obtain ⟨φ,k,hφ,_,hφ'⟩ := normalize_subseq hA hC ha hu' hB hv hk τ ht
    exact ⟨φ,-k,hφ,by simpa only [neg_neg] using hφ'⟩
  obtain ⟨L,hL,hlo⟩ := Versions.light_lower hf hm hc h₀
  subst m
  have hb := error_balance hf hm (Ancient.gas_mass hf) hc h₀
  exact column_light hf.gravity hf.temp hm hb
    (light_tight hf hm hb.finite hL (fun t ht => by
      rw [size_distance hf (by linarith : 0 ≤ t)]; exact hlo t ht) hlog) hclus

/-- Theorems 1.8(ii) and 13.2(ii), convergence in L¹ to the normalized
cascade given a bounded, integrable profile and positive local multiples.
This statement does not construct the stationary cascade. -/
theorem heavy_shape (hf : Global f g θ a p)
    (hm : 0 < m) (hm' : m = initialMass f) (he : Q = qStar (slabRadius a m))
    (hc : 0 < c) (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy g x v/θ)^(-p/2) ≤ f 0 x v)
    (hu : Pointwise f g θ m p Q)
    (hs : ConeRate.incoming_cone f g θ m p Q) (hl : mCrit slabRadius a < m)
    {D : State} (hd : Integrable D space) (hv : ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ z ∂space, |D z| ≤ B)
    (hk : scaledClusters (errorAt f m g θ) p Q D) :
    Tendsto (fun t => size (normed (errorAt f m g θ t) - normed D)) atTop (𝓝 0) := by
  have hQ : 5 < Q := he.symm ▸ ((critical_mass hf.accommodation).2 m hm).1.mp hl
  have h₆ : Q < 6 := he.symm ▸ (radius_laws.curve a hf.accommodation m hm).root.1.2
  obtain ⟨A,hA,ha⟩ := raw_lower hf hm hc h₀ (fun _ => hs) hu h₆
  obtain ⟨C,hC,hu'⟩ := raw_upper hf hu h₆
  obtain ⟨B,hB,hv⟩ := hv
  have hclus : heavyClusters (errorAt f m g θ) D := by
    intro τ ht
    obtain ⟨φ,k,hφ,hk',hφ'⟩ := normalize_subseq hA hC ha hu' hB hv hk τ ht
    exact ⟨φ,k,hφ,hk' hQ,hφ'⟩
  subst m
  have hb := error_balance hf hm (Ancient.gas_mass hf) hc h₀
  exact column_heavy hd hb (heavy_tight hf hQ hu hb.finite hA ha) hclus

end
end Column.Shape
