-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {m : ℝ}

def lateFlux (f : Gas) (m : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ᵐ t : ℝ, T ≤ t → fluxError f m t ≤ δ

theorem choose_times (ha : meanFlux f m) (h : ¬ lateFlux f m)
    {U : ℝ → Prop} (hh : ∀ᵐ s : ℝ, 0 < s → U s) :
    ∃ (δ : ℝ) (t : ℕ → ℝ), 0 < δ ∧ Tendsto t atTop atTop ∧
      (∀ n, U (t n)) ∧ (∀ n, δ < fluxError f m (t n)) ∧
      ∀ n, fluxMass f m (t n) ((n:ℝ)+1) ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
  unfold lateFlux at h
  push Not at h
  obtain ⟨δ,hδ,hb⟩ := h
  have step (n : ℕ) : ∃ s : ℝ, n ≤ s ∧ U s ∧ δ < fluxError f m s ∧
      fluxMass f m s ((n:ℝ)+1) ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
    have hi := ha ((n:ℝ)+1) (by positivity)
    obtain ⟨T,hT⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.mp hi
      (ENNReal.ofReal ((1/2:ℝ)^n)) (ENNReal.ofReal_pos.mpr (by positivity)))
    by_contra hbad
    apply hb (max T ((n:ℝ)+1))
    filter_upwards [hh] with s hs ht
    obtain ⟨hsT,hsn⟩ := max_le_iff.mp ht.1
    exact hbad ⟨s,by linarith,hs (by linarith),ht.2,hT s hsT⟩
  choose t ht hu hδ' hq using step
  exact ⟨δ,t,hδ,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,hu,hδ',hq⟩

end
end Column.WallDecay
