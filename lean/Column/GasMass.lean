-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.NetBalance
public import Column.UnitGas

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Versions ReturnUnits Column.Units WallDecay

variable {f : Gas} {g θ α p : ℝ}

theorem unit_mass (hf : Global f 1 1 α p) (t : ℝ) (ht : 0 ≤ t) :
    totalMass f t = totalMass f 0 := by
  rcases ht.eq_or_lt with h|h
  · rw [← h]
  obtain ⟨F,hF,he⟩ := hf.borel
  obtain ⟨P,hP,hF'⟩ := Solution_local hF t
  have heq (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      totalMass f s = ENNReal.ofReal (∫ z, val F s z ∂space) := by
    have hi := (first_moment_control hF' hs hf.power hP.le).1
    have hp : 0 ≤ᵐ[space] val F s := Eventually.of_forall (fun z => hF.nonneg _ _ _)
    rw [← mass_val hf hs.1,ofReal_integral_eq_lintegral_ofReal hi hp]
    exact lintegral_congr_ae ((he s hs.1).symm.mono fun _ hv => congrArg ENNReal.ofReal hv)
  rw [heq t ⟨ht,le_rfl⟩,heq 0 ⟨le_rfl,ht⟩,interval_conservation hF' h hf.power hP.le]

/-- Mass conservation for every physical solution satisfying the
global weighted estimate, including the completely diffuse wall. -/
theorem gas_mass (hf : Global f g θ α p) (t : ℝ) (ht : 0 ≤ t) :
    totalMass f t = totalMass f 0 := by
  let b := sqrt θ
  have hb : 0 < b := Real.sqrt_pos.mpr hf.temp
  have hg := hf.gravity
  have hθ : b ^ 2 = θ := Real.sq_sqrt hf.temp.le
  have h : Global f g (b^2) α p := hθ.symm ▸ hf
  have hc := unit_mass (global_scale hb h) (g*t/b) (by positivity)
  rwa [convert_mass hb h _ (by positivity),convert_mass hb h 0 le_rfl,
    time_eq hg hb,mul_zero] at hc

end
end Column.Ancient
