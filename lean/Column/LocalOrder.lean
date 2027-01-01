-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Versions Column.Units

theorem order_initial {α p P q c : ℝ} {f : Gas} (hf : Local 1 α p P f)
    (hc : 0 < c) (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy 1 x v)^(-q/2) ≤ f 0 x v) :
    p ≤ q := by
  by_contra! h
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < (p-q)/2 by linarith)).eventually (eventually_gt_atTop (P/c)))
  have hx : volume (Ioi (max (0:ℝ) R)) ≠ 0 := by simp
  obtain ⟨x,hx',h₁,h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hx
    (ae_restrict_of_ae (h₀.and (hf.bound 0 ⟨le_rfl,zero_le_one⟩)))
  have hxp : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx'
  have hxl : R < x := lt_of_le_of_lt (le_max_right _ _) hx'
  obtain ⟨v,hv,hw⟩ := ((h₁ hxp).and (h₂ hxp)).exists
  let U := 1+2*energy 1 x v
  have hu : 0 < U := by unfold U energy; positivity
  have hlarge := (div_lt_iff₀ hc).mp (hR U (by unfold U energy; linarith [sq_nonneg ‖v‖]))
  have hprod := (mul_le_mul_of_nonneg_left hv (Real.rpow_pos_of_pos hu (p/2)).le).trans hw
  change U^(p/2) * (c * U^(-q/2)) ≤ P at hprod
  rw [mul_left_comm,← Real.rpow_add hu,show p/2 + -q/2 = (p-q)/2 by ring,mul_comm] at hprod
  exact hlarge.not_ge hprod

theorem local_scale {g b α p : ℝ} {f : Gas} (hg : 0 < g) (hb : 0 < b)
    (hf : ∀ T : ℝ, 0 < T → ∃ P, PhysicalLocal T g (b^2) α p P f) :
    ∀ T : ℝ, 0 < T → ∃ P, Local T α p P (convertGas g b f) := by
  intro T hT
  obtain ⟨P,hP⟩ := hf (b/g*T) (by positivity)
  have h := convert_local hg hb hP
  rw [show g*(b/g*T)/b = T by field_simp] at h
  exact ⟨_,h⟩

theorem rescale_late {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    Tendsto (fun t : ℝ => g*t/b) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a*b/g)] with t ht
  rw [le_div_iff₀ hb,mul_comm g]
  exact (div_le_iff₀ hg).mp ht

end
end Column.HTheorem
