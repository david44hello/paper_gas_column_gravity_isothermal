-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatMoment
public import Column.BandData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Versions

variable {T α p P m : ℝ} {f : Gas}

theorem thermal_first (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (hP : 0 ≤ P) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤) :
    (∫ z, firstGas f T z ∂space) ≤ momentBudget f m := by
  obtain ⟨hi,hb⟩ := thermal_bound hf hT hp hP ha hm hH
  have hfirst := (first_moment_control hf ⟨hT,le_rfl⟩ hp hP).2.1
  refine (integral_mono_ae hfirst hi ?_).trans hb
  filter_upwards [Shape.space_pos] with z hz
  apply mul_le_mul_of_nonneg_right _ (hf.nonneg T z.1 z.2)
  unfold energy
  linarith [sq_nonneg (‖z.2‖-1),sq_nonneg ‖z.2‖]

/-- The weighted integral in the energy estimate of Section 2.
The constant works for every finite interval and every local bound. -/
theorem thermal_energy (f : Gas) (α p m : ℝ) (hp : 6 < p)
    (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (_hn : ∀ᵐ z ∂space, 0 ≤ val f 0 z) (hH : entropy f m 0 ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ T P : ℝ, 0 < T → Local T α p P f → ∀ t ∈ Icc 0 T,
      (∫⁻ z : Point, ENNReal.ofReal ((1+2*energy 1 z.1 z.2)*val f t z) ∂space) ≤
        ENNReal.ofReal C := by
  refine ⟨max 1 (momentBudget f m),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro T P hT h t ht
  obtain ⟨F,hF,he⟩ := h.borel hT
  have he₀ := he 0 ⟨le_rfl,hT.le⟩
  have hH' : entropy F m 0 ≠ ⊤ := (entropy_congr he₀).symm ▸ hH
  obtain ⟨hi,hb⟩ := thermal_bound (hF.shorten ht.2 (le_max_left P 0)) ht.1 hp
    (le_max_right P 0) ha hm hH'
  have hn : ∀ᵐ z ∂space, 0 ≤ (2+2*energy 1 z.1 z.2)*val F t z := by
    filter_upwards [Isolated.positive (g := 1) one_pos] with z hz
    change 0 ≤ energy 1 z.1 z.2 at hz
    exact mul_nonneg (by positivity) (hF.nonneg t z.1 z.2)
  rw [budget_congr he₀] at hb
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hb.trans (le_max_right _ _)))
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_mono_ae
  filter_upwards [he t ht] with z hz
  rw [← hz]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (hF.nonneg t z.1 z.2))

end
end Column.HTheorem
