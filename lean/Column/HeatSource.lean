-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatFiber
public import Column.HeatIncrement
public import Column.HeatReference
public import Column.HeatInput
public import Column.HeatTransport
public import Column.HeatComparison
public import Column.HeatBounds

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {T t α p P δ m : ℝ} {f : Gas}

def incBound (p P : ℝ) :=
  (∫ z : Point, (1+‖z.2‖)*reference (energy 1 z.1 z.2) ∂space) +
    2*P * ∫ z, Shape.weight 1 1 (p-1) z ∂space

theorem cost_bound (hf : OnInterval T α p P f) (hp : 6 < p) (hP : 0 ≤ P)
    (ht : t ∈ Icc (0:ℝ) T) :
    Integrable (incCost f t) space ∧ (∫ z, incCost f t z ∂space) ≤ incBound p P := by
  have h₁ : Integrable (fun z : Point =>
      (1+‖z.2‖)*reference (energy 1 z.1 z.2)) space := by
    simpa only [reference,neg_one_mul] using reference_moment zero_lt_one
  obtain ⟨-,h₂,hb⟩ := first_moment_control hf ht hp hP
  have he : incCost f t = fun z : Point =>
      (1+‖z.2‖)*reference (energy 1 z.1 z.2) + (1+‖z.2‖)*val f t z := by
    funext z
    rw [incCost,first,inc,mul_add]
    rfl
  rw [he,incBound,integral_add h₁ h₂]
  exact ⟨h₁.add h₂,add_le_add le_rfl hb⟩

theorem small_production (hf : OnInterval T α p P f) (hp : 6 < p) (hP : 0 ≤ P) :
    ∃ δ ∈ Ioc (0:ℝ) 1,
      Integrable (Function.uncurry (prod δ f)) ((times T).prod space) ∧
      (∫ z, prod δ f z.1 z.2 ∂(times T).prod space) ≤ 1 := by
  obtain ⟨D,-,hr⟩ := reference_fiber hp
  let C := uqM p (D+P) * ∫ _t, incBound p P ∂times T
  let δ := 1 / (|C| + 1)
  have hd : δ ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold δ; positivity, div_le_self zero_le_one (by linarith [abs_nonneg C])⟩
  have hδ : δ * C ≤ 1 := by
    rw [show δ * C = C / (|C|+1) by unfold δ; ring,div_le_iff₀ (by positivity)]
    linarith [le_abs_self C]
  have hi : Integrable (fun _ => incBound p P) (times T) := by
    unfold times
    exact integrable_const _
  have h := aggregate (A := prodDom δ p P) (B := δ*uqM p (D+P))
    (heat_net_meas (δ := δ) hf) hi (ν := space)
  obtain ⟨hi',-,hle⟩ := h (by
    filter_upwards [show ∀ᵐ t ∂times T, t ∈ Ioc (0:ℝ) T from
      ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc (0:ℝ) T := ⟨ht.1.le,ht.2⟩
    obtain ⟨hc,hle⟩ := cost_bound hf hp hP ht'
    obtain ⟨h₁,h₂,h₃⟩ := time_heat hf hp hP ht' hd hr hc
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left hle (prodDom_nonneg δ p hP)),
      h₃.trans (mul_le_mul_of_nonneg_left hle (mul_nonneg hd.1.le (uqM_nonneg _ _)))⟩)
  exact ⟨δ,hd,hi',hle.trans ((mul_assoc _ _ _).le.trans hδ)⟩

end
end Column.HTheorem
