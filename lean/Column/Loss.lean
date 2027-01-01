-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

theorem vel_sq (a y z u : ℝ) :
    ‖vel a y z u‖ ^ 2 = (a-u)^2 + y^2 + z^2 := by
  simp [vel, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, sq_abs, add_assoc]

theorem energy_flight {g : ℝ} (hg : 0 < g) (a y z u : ℝ) :
    energy g (height g a u) (vel a y z u) = shell a y z := by
  rw [energy, vel_sq, height, shell]
  field_simp
  ring

theorem vel_bound {a y z u : ℝ} (ha : 0 ≤ a) (hh : y^2 + z^2 ≤ a^2)
    (hu : u ∈ Icc 0 (2*a)) : ‖vel a y z u‖ ≤ 2*a := by
  have hs := vel_sq a y z u
  nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2), sq_nonneg a]

/-- Splitting off enough decay in the height leaves an integrable
velocity weight even after multiplication by the collision speed. -/
def decay (p : ℝ) : ℝ := (p-2)/4

def kernel (p : ℝ) (w : V) : ℝ := (1 + ‖w‖ ^ 2) ^ (-p/4)

theorem kernel_int {p : ℝ} (hp : 6 < p) : Integrable (kernel p) := by
  have h : (Module.finrank ℝ V : ℝ) < p / 2 := by
    simp only [V, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
    linarith
  unfold kernel
  simpa only [show -(p/2)/2 = -p/4 by ring] using
    (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V)) h)

theorem split_power {p X : ℝ} (hp : 6 < p) (hX : 1 ≤ X) (w : V) :
    (X + ‖w‖ ^ 2) ^ (-p/2) ≤
      X ^ (-decay p) * kernel p w * (√(1+‖w‖^2))⁻¹ := by
  have h₀ : 0 < X := by linarith
  have h₁ : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h₂ : 0 < X + ‖w‖ ^ 2 := by positivity
  have aux : (√(1+‖w‖^2))⁻¹ = (1+‖w‖^2) ^ (-(1:ℝ)/2) := by
    rw [show -(1:ℝ)/2 = -(1/2:ℝ) by norm_num, Real.rpow_neg h₁.le, Real.sqrt_eq_rpow]
  rw [aux, kernel]
  calc
    _ = (X+‖w‖^2) ^ (-decay p) * (X+‖w‖^2) ^ (-p/4) *
          (X+‖w‖^2) ^ (-(1:ℝ)/2) := by
      rw [← Real.rpow_add h₂, ← Real.rpow_add h₂]
      congr 1
      unfold decay
      ring
    _ ≤ _ := by
      have hd : -decay p ≤ 0 := by unfold decay; linarith
      have hp' : -p/4 ≤ 0 := by linarith
      have hw : 1+‖w‖^2 ≤ X+‖w‖^2 := by linarith
      exact mul_le_mul (mul_le_mul
        (Real.rpow_le_rpow_of_nonpos h₀ (by nlinarith [sq_nonneg ‖w‖]) hd)
        (Real.rpow_le_rpow_of_nonpos h₁ hw hp') (by positivity) (by positivity))
        (Real.rpow_le_rpow_of_nonpos h₁ hw (by norm_num)) (by positivity) (by positivity)

theorem speed_bound {a : ℝ} (ha : 1 ≤ a) {v : V} (hv : ‖v‖ ≤ 2*a) (w : V) :
    ‖v - w‖ ≤ 3*a * √(1 + ‖w‖^2) := by
  have h : 1 ≤ √(1+‖w‖^2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w‖])
  have hw : ‖w‖ ≤ √(1+‖w‖^2) := Real.le_sqrt_of_sq_le (by linarith)
  nlinarith [norm_sub_le v w, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]

def lossConstant (p S : ℝ) : ℝ := 3 * S * ∫ w : V, kernel p w

theorem lossConstant_nonneg {p S : ℝ} (hS : 0 ≤ S) : 0 ≤ lossConstant p S := by
  unfold lossConstant
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by unfold kernel; positivity)

theorem frequency_le {k : V → ℝ} {p S a X : ℝ} (hp : 6 < p) (hS : 0 < S)
    (ha : 1 ≤ a) (hX : 1 ≤ X) (hk : ∀ w, 0 ≤ k w)
    (henv : ∀ᵐ w : V, k w ≤ S * (X + ‖w‖^2) ^ (-p/2))
    {v : V} (hv : ‖v‖ ≤ 2*a) :
    frequency k v ≤ lossConstant p S * a * X ^ (-decay p) := by
  have hx : 0 < X := by linarith
  have ha' : 0 < a := by linarith
  let C := 3*S*a*X^(-decay p)
  calc
    _ ≤ ∫ w : V, C * kernel p w := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun w => mul_nonneg
        (norm_nonneg _) (hk w)) ((kernel_int hp).const_mul C)
      filter_upwards [henv] with w hw
      have hpos : 0 < √(1 + ‖w‖^2) := by positivity
      calc
        ‖v-w‖ * k w ≤ 3*a*√(1+‖w‖^2) *
            (S * (X ^ (-decay p) * kernel p w * (√(1+‖w‖^2))⁻¹)) :=
          mul_le_mul (speed_bound ha hv w)
            (hw.trans (mul_le_mul_of_nonneg_left (split_power hp hX w) hS.le))
            (hk w) (by positivity)
        _ = C * kernel p w := by unfold C; field_simp
    _ = _ := by rw [integral_const_mul]; unfold C lossConstant; ring

end
end Column
