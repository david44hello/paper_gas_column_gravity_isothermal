-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Exponential

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p S m : ℝ}

/-- Theorem 4.1(i), with the physical parameters left in the equation. -/
theorem hot_lower (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    (ha : α < 1) {c β : ℝ} (hc : 0 < c) (hb : 0 < β) (hhot : β < 1 / θ)
    (h₀ : InitialFloor f g (fun E => c * exp (-β * E))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      ENNReal.ofReal (exp (-C * t ^ ((2:ℝ) / 3))) ≤ distance f g θ m t := by
  have hw : ∀ᶠ E : ℝ in atTop, β*E ≤ β*E ∧ β*E ≤ β*E^((2:ℝ)/2) := by
    norm_num
  have hi : BandFloor f g 1 (fun E => c * exp (-(β*E))) := by
    simpa only [neg_mul] using (h₀.band (H := 1))
  simpa only [show (1:ℝ)+2=3 by norm_num] using
    tail_lower hf hm ha zero_lt_one hc hhot hb (by norm_num : (0:ℝ)<2) le_rfl
      (W := fun E => β*E) hw hi

/-- Stretched exponential tails on a fixed square of horizontal velocities.
This includes the horizontal cylinder hypothesis in Theorem 6.2(ii). -/
theorem stretched_lower (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    (ha : α < 1) {H c b k : ℝ} (hH : 0 < H) (hc : 0 < c) (hb : 0 < b)
    (hk : 0 < k) (hk' : k < 2)
    (h₀ : BandFloor f g H (fun E => c * exp (-(b * (1+2*E)^(k/2))))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ENNReal.ofReal (exp (-C * t^(k/(1+k)))) ≤ distance f g θ m t := by
  have hθ := hf.temp
  let C := b*3^(k/2)
  let β := (1/θ)/2
  have hC : 0 < C := by unfold C; positivity
  have hβ : 0 < β := by unfold β; positivity
  have hhot : β < 1/θ := half_lt_self (by positivity)
  apply tail_lower hf hm ha hH hc hhot hC hk hk'.le _ h₀
  have hlim := tendsto_rpow_neg_atTop (show 0 < 1-k/2 by linarith)
  filter_upwards [eventually_ge_atTop (1:ℝ), hlim.eventually (gt_mem_nhds (div_pos hβ hC))]
    with E hE he
  have he' : 0 < E := by linarith
  have aux : b*(1+2*E)^(k/2) ≤ C*E^(k/2) := by
    unfold C
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) he'.le]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (by linarith) (by positivity)) hb.le
  refine ⟨aux.trans ?_,aux⟩
  have h := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hC).mp he).le he'.le
  rw [mul_comm _ C, mul_assoc, ← Real.rpow_add_one he'.ne',
    show -(1-k/2)+1 = k/2 by ring] at h
  exact h

end
end Column
