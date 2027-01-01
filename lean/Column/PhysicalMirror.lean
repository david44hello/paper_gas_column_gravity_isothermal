-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FamilyApproach
public import Column.UnitGas

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Column.Units ReturnUnits

variable {f : Gas} {m M H g e₀ : ℝ} {w : V}

theorem physical_weight (hg : 0 < g) (m θ : ℝ) (w : V) (f : Gas) (t : ℝ) :
    weighted 1 (val (convertGas g 1 f) (g*t)) (cloud m 1 θ w) =
      weighted g (val f t) (cloud m g θ w) := by
  let D : State := fun z => (1+E g z) * |val f t z-cloud m g θ w z|
  have he : (fun z => (1+E 1 z) *
      |val (convertGas g 1 f) (g*t) z-cloud m 1 θ w z|) = expand g 1 D := by
    funext z
    have ht : 1 / g * (g*t) = t := by field_simp
    have hE (v : V) : energy g (1/g*z.1) v = energy 1 z.1 v := by
      unfold energy
      rw [← mul_assoc,mul_one_div_cancel hg.ne']
    have hM : 1/g * cloud m g θ w (1/g*z.1,z.2) = cloud m 1 θ w z := by
      simp only [cloud,hE,barometric,mul_one]
      field_simp
    simp only [expand,E,D,val,convertGas,velocity,one_pow,one_smul,ht,hE]
    rw [← hM,← mul_sub,abs_mul,abs_of_pos (show 0 < 1/g by positivity)]
    ring
  change mass (fun z => (1+E 1 z) *
    |val (convertGas g 1 f) (g*t) z-cloud m 1 θ w z|) = mass D
  rw [he,expand_mass hg zero_lt_one]

/-- Weighted convergence for any positive gravity from the corresponding
unit-variable bounds, interval compactness and mild equation. -/
theorem mirror_physical (hg : 0 < g) (hm : 0 < m) (hM : 0 ≤ M) (hh : 0 ≤ H)
    (hw : w 0 = 0) (h : MirrorBounds (convertGas g 1 f) m M H w)
    (hi : increments (convertGas g 1 f)) (hc : localWindows (convertGas g 1 f))
    (hcont : continuousMass (convertGas g 1 f))
    (he : ∀ t : ℝ, 0 ≤ t → amount 1 (val (convertGas g 1 f) t) = ENNReal.ofReal e₀)
    (hb : propagation (convertGas g 1 f) 1) :
    ∃ θ : ℝ, 0 < θ ∧ e₀ = m*(‖w‖^2/2+5/2*θ) ∧
      Tendsto (fun t => weighted g (val f t) (cloud m g θ w)) atTop (𝓝 0) := by
  obtain ⟨θ,hθ,hE,hlim⟩ := identified_limit hm hM hh hw h hi hc hcont he hb
  have ht : Tendsto (fun t : ℝ => g*t) atTop atTop := tendsto_id.const_mul_atTop hg
  exact ⟨θ,hθ,hE,(hlim.comp ht).congr (physical_weight hg m θ w f)⟩

end
end Column.Isolated
