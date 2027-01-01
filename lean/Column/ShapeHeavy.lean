-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeSequence

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

variable {u : ℝ → State} {v : State}

/-- Positive multiples of the same stationary profile as local limits.
The cascade construction and classification are separate inputs. -/
def heavyClusters (u : ℝ → State) (v : State) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∃ (φ : ℕ → ℕ) (k : ℝ), StrictMono φ ∧ 0 < k ∧
      onCompacts atTop (fun n => normed (u (t (φ n)))) (fun z => k*v z)

theorem heavy_limit (hb : Balanced u) (hv : Integrable v space)
    (htail : localized atTop (fun x => normed (u x))) (hc : heavyClusters u v) :
    Tendsto (fun x => size (normed (u x) - normed v)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventual
  intro t ht
  obtain ⟨φ,k,hφ,hk,hl⟩ := hc t ht
  have htt := ht.comp hφ.tendsto_atTop
  let w := fun n => normed (u (t (φ n)))
  have hw : ∀ᶠ n in atTop, Integrable (w n) space := by
    filter_upwards [htt.eventually hb.finite] with n hi
    exact hi.div_const _
  have hs : ∀ᶠ n in atTop, size (w n) = 1 := by
    filter_upwards [htt.eventually hb.nonzero] with n hi
    exact size_normed hi
  have hloc : localized atTop w := by
    intro δ hδ
    filter_upwards [htail δ hδ] with R hR
    exact htt.eventually hR
  have hlim := local_to_integral (hv.const_mul k) hw hl hloc
  have hv' := same_size (hv.const_mul k) hw hs hlim
  rw [size_multiple,abs_of_pos hk] at hv'
  have heq : (fun z => k*v z) = normed v := by
    funext z
    have hn := right_ne_zero_of_mul_eq_one hv'
    rw [normed,eq_div_iff hn,mul_right_comm,hv',one_mul]
  rw [heq] at hlim
  exact ⟨φ,Metric.tendsto_nhds.mp hlim _ hε⟩

end
end Column.Shape
