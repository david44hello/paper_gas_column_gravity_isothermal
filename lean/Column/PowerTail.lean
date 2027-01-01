-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandPowerScale
public import Column.LocalBand
public import Column.LocalOrder

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Versions
variable {f : Gas} {α p m c q : ℝ}

theorem local_tail (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f) (hp : 6 < p)
    (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hc : 0 < c) (hq : 0 < q)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, c*(1+2*energy 1 x v)^(-q/2) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∃ A : ℝ, max 1 t ≤ A ∧ C*(max 1 t)^(5-q) ≤ bandNorm A A f m t ∧
        bandNorm A A f m t ≤ comparison f 1 1 m t := by
  obtain ⟨C,hC,h⟩ := power_parameters hq hc hm (lossBudget f m 4)
  refine ⟨C,hC,fun t ht => ?_⟩
  have ht' := le_max_left (1:ℝ) t
  obtain ⟨A,l,htA,hl,ht'',hle,hb⟩ := h (max 1 t) ht'
  have htime := (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) t)
    (lossBudget_nn f m (by norm_num : (0:ℝ) ≤ 4))).trans ht''
  have hh : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, horizontal A v → energy 1 x v ∈ shellBand A →
      exp 4*l ≤ f 0 x v := by
    filter_upwards [h₀] with x hx hx'
    filter_upwards [hx hx'] with v hv _ he
    exact (hb _ he).2.trans hv
  obtain ⟨h₁,h₂⟩ := band_local (K := 4) (b := fun _ => l) hf ht hp ha hm hH (ht'.trans htA)
    ⟨zero_lt_one.trans_le (ht'.trans htA),le_rfl⟩ (by norm_num) hl (fun _ => hl) measurable_const (Or.inl rfl) (fun _ _ => le_rfl)
    (fun e he => (hb e he).1) htime hh
  exact ⟨A,htA,hle.trans h₁,h₂⟩

end
end Column.HTheorem
