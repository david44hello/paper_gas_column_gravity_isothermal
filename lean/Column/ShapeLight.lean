-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeSequence

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

variable {u : ℝ → State} {v : State} {m : ℝ}

/-- Local compactness and identification up to a real multiple, after
normalization by the full distance. No sign or magnitude is specified. -/
def lightClusters (u : ℝ → State) (v : State) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∃ (φ : ℕ → ℕ) (k : ℝ), StrictMono φ ∧
      onCompacts atTop (fun n => normed (u (t (φ n)))) (fun z => -k*v z)

theorem light_coefficient {t : ℕ → ℝ} {k : ℝ}
    (hb : Balanced u) (hv : Integrable v space) (hn : ∀ z, 0 ≤ v z)
    (hm : size v = m) (hm₀ : 0 < m)
    (ht : Tendsto t atTop atTop) (htail : localized atTop (fun x => deficit (normed (u x))))
    (hl : onCompacts atTop (fun n => normed (u (t n))) (fun z => -k*v z)) :
    k = 1 / (2*m) := by
  let w := fun n => deficit (normed (u (t n)))
  have hw : ∀ᶠ n in atTop, Integrable (w n) space := by
    filter_upwards [ht.eventually hb.finite] with n hi
    exact deficit_integrable (hi.div_const _)
  have hs : ∀ᶠ n in atTop, size (w n) = 1/2 := by
    filter_upwards [ht.eventually hb.finite,ht.eventually hb.nonzero,ht.eventually hb.zero]
      with n hi hp hz
    exact deficit_normed hi hp hz
  have hloc : localized atTop w := by
    intro ε hε
    filter_upwards [htail ε hε] with R hR
    exact ht.eventually hR
  have h₁ := deficit_local hl
  rw [deficit_multiple k hn] at h₁
  have hlim := local_to_integral (hv.const_mul (max k 0)) hw h₁ hloc
  have hv' := same_size (hv.const_mul (max k 0)) hw hs hlim
  rw [size_multiple,hm,abs_of_nonneg (le_max_right _ _)] at hv'
  rcases le_total k 0 with hk|hk
  · rw [max_eq_right hk,zero_mul] at hv'
    norm_num at hv'
  rw [max_eq_left hk] at hv'
  exact (eq_div_iff (by positivity : 2*m ≠ 0)).mpr (by linarith)

theorem light_limit (hb : Balanced u) (hv : Integrable v space) (hn : ∀ z, 0 ≤ v z)
    (hm : size v = m) (hm₀ : 0 < m)
    (htail : localized atTop (fun x => deficit (normed (u x)))) (hc : lightClusters u v) :
    onCompacts atTop (fun x => normed (u x)) (fun z => -(1 / (2*m))*v z) := by
  intro R ε hε
  apply eventual
  intro t ht
  obtain ⟨φ,k,hφ,hl⟩ := hc t ht
  have he := light_coefficient hb hv hn hm hm₀ (ht.comp hφ.tendsto_atTop) htail hl
  subst k
  exact ⟨φ,hl R _ hε⟩

end
end Column.Shape
