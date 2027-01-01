-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ObserveEstimates

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {G : Grid} {P Z D : State} {m α q σ : ℝ} {u : History}

theorem observed_unit (h : Comparison G P Z m α q σ) (hu : Regular u) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |observe u x - observe (fixed P) x| ≤
      C * observe (fixed Z) x) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space,
      |u t z - P z| ≤ C * Z z) := by
  have hs (C : ℝ) := h.remainder_iff hu 0 C
  simp only [within,Cascade.remainder,Pi.sub_apply,fixed,zero_mul,zero_add] at hs
  exact ⟨fun ⟨C,hC,h'⟩ => ⟨C,hC,(hs C).mpr h'⟩,fun ⟨C,hC,h'⟩ => ⟨C,hC,(hs C).mp h'⟩⟩

theorem Comparison.all_stationary (h : Comparison G P Z m α q σ)
    (hq : 5 < q) (hu : Member m α q u) : pastEq u (fixed (u 0)) := by
  refine observe_fixed_of_shifts (hu.regular hq) fun s => ?_
  have hw : observe u ∈ solutions m α q hq := ⟨u,hu,rfl⟩
  exact (h.estimates hq).stationary (observe_fixed s P) (observe_fixed s Z)
    hw (shift_closed s _ hw)

theorem zero_iff (hu : Regular u) : observe u = 0 ↔ pastEq u 0 := by
  rw [← observe_zero]
  exact observe_eq hu regular_zero

/-- Conditional classification of the signed ancient solutions in unit
variables. The profile estimates and propagation are in Comparison.
The remaining assumptions are the final flight estimate and existence
of a nonzero ancient solution. -/
theorem classify (h : Comparison G P Z m α q σ) (hq : 5 < q)
    (hf : finalEstimate m α q P Z)
    (hn : ∃ u, Member m α q u ∧ ¬ pastEq u 0) :
    ∃ D : State, normalized m α q P Z D ∧
      (∀ E, normalized m α q P Z E → E =ᵐ[space] D) ∧
      (∀ u, Member m α q u → ∃ k : ℝ, pastEq u (k • fixed D)) := by
  obtain ⟨u,hu,hn⟩ := hn
  have hn' : observe u ≠ 0 := mt (zero_iff (hu.regular hq)).mp hn
  obtain ⟨w,⟨hw,hunit⟩,huniq,hmul,_⟩ := Cascade.classify
    (h.estimates hq) ⟨observe u,⟨u,hu,rfl⟩,hn'⟩ (h.final_obs hq hf)
  obtain ⟨v,hv,rfl⟩ := hw
  have hv' := hv.regular hq
  have hconst := h.all_stationary hq hv
  obtain ⟨C,hC,hrem⟩ := (observed_unit h hv').mp hunit
  refine ⟨v 0,⟨⟨v,hv,hconst⟩,C,hC,hrem 0 le_rfl⟩,?_,?_⟩
  · rintro E ⟨⟨y,hy,he⟩,B,hB,hb⟩
    have hy' := hy.regular hq
    have hh : observe y = observe v := by
      apply huniq
      refine ⟨⟨y,hy,rfl⟩,(observed_unit h hy').mpr ⟨B,hB,fun t ht => ?_⟩⟩
      filter_upwards [he t ht,hb] with z hz hz'
      rw [hz]
      exact hz'
    exact (he 0 le_rfl).symm.trans (((observe_eq hy' hv').mp hh) 0 le_rfl)
  intro y hy
  let k := Cascade.amplitude (observe (fixed P)) (observe (fixed Z)) (observe y)
  have hh : observe y = observe (k • v) := by
    rw [observe_scale]
    exact hmul (observe y) ⟨y,hy,rfl⟩
  have hk := (observe_eq (hy.regular hq) (hv'.scale k)).mp hh
  refine ⟨k,fun t ht => (hk t ht).trans ?_⟩
  filter_upwards [hconst t ht] with z hz
  simp only [Pi.smul_apply,hz]

end
end Column.Ancient
