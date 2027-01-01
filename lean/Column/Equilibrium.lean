-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.WallIntegral
public import Column.Equation
public import Column.Finite

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section


theorem angular_prob : IsProbabilityMeasure angular := by
  have h : (volume : Measure V).toSphere univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    exact mul_ne_zero (by simp [V]) (Metric.measure_ball_pos volume (0:V) one_pos).ne'
  constructor
  rw [angular,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem collision_energy (v w : V) (σ : Direction) :
    ‖(1/2:ℝ) • (v+w) + (‖v-w‖/2) • σ.val‖^2 +
    ‖(1/2:ℝ) • (v+w) - (‖v-w‖/2) • σ.val‖^2 =
    ‖v‖^2 + ‖w‖^2 := by
  have hσ : ‖σ.val‖ = 1 := by simp [Direction]
  rw [parallelogram_law_with_norm ℝ, norm_smul, norm_smul, hσ,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖v-w‖/2)]
  linarith [parallelogram_law_with_norm ℝ v w]

theorem detailed_balance (m g θ t x : ℝ) (v w : V) (σ : Direction) :
    let k := equilibrium m g θ t x
    k ((1/2:ℝ) • (v+w) + (‖v-w‖/2) • σ.val) *
    k ((1/2:ℝ) • (v+w) - (‖v-w‖/2) • σ.val) = k v * k w := by
  have e := collision_energy v w σ
  dsimp only [equilibrium,barometric,energy]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm _ (exp _ : ℝ) _ (exp _ : ℝ),
    ← Real.exp_add]
  congr 2
  rw [← add_div, ← add_div]
  congr 1
  linarith

theorem gain_eq_loss (m g θ t x : ℝ) (v : V) :
    gain (equilibrium m g θ t x) v =
      frequency (equilibrium m g θ t x) v * equilibrium m g θ t x v := by
  let _ := angular_prob
  let k := equilibrium m g θ t x
  rw [gain,frequency,← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  have h (σ : Direction) :
      ‖v-w‖ * k ((1/2:ℝ) • (v+w) + (‖v-w‖/2) • σ.val) *
        k ((1/2:ℝ) • (v+w) - (‖v-w‖/2) • σ.val) = ‖v-w‖ * k w * k v := by
    rw [mul_assoc,detailed_balance m g θ t x v w σ]
    ring
  calc
    _ = ∫ _σ : Direction, ‖v-w‖ * k w * k v ∂angular :=
      integral_congr_ae (Eventually.of_forall h)
    _ = _ := by simp [k]

variable {g θ α p m : ℝ}

theorem equilibrium_trace (hg : 0 < g) (m θ a y z d u : ℝ) :
    traceVal (equilibrium m g θ) g a y z d u = barometric m g θ (shell a y z) := by
  simp only [traceVal,slice,equilibrium,energy_flight hg]

theorem equilibrium_flight (hg : 0 < g) (m θ a y z d : ℝ) :
    ACFlight (equilibrium m g θ) g a y z d := by
  intro l r _ _ _ _
  have hconst : traceVal (equilibrium m g θ) g a y z d =
      fun _ => barometric m g θ (shell a y z) :=
    funext (equilibrium_trace hg m θ a y z d)
  constructor
  · rw [hconst]
    exact (contDiff_const.contDiffOn).absolutelyContinuousOnInterval
  refine Eventually.of_forall fun u _ => ?_
  rw [show gain (slice (equilibrium m g θ) g a d u) (vel a y z u) =
    loss (equilibrium m g θ) g a y z d u * traceVal (equilibrium m g θ) g a y z d u
      from gain_eq_loss m g θ _ _ _, sub_self, zero_div,hconst]
  exact hasDerivAt_const _ _

theorem equilibrium_wall (hg : 0 < g) (hθ : 0 < θ) (hm : 0 < m) (α a y z d : ℝ) :
    Wall (equilibrium m g θ) g θ α a y z d := by
  let A := m*g/θ*(2*π*θ)^(-(3:ℝ)/2)
  have hA : 0 < A := by unfold A; positivity
  intro _
  have heq : equilibrium m g θ (d/g) 0 = fun w => A*exp (-‖w‖^2/(2*θ)) := by
    funext w
    dsimp only [equilibrium, barometric,energy,A]
    congr 2
    ring
  have hv : ‖vel a y z 0‖^2 = 2*shell a y z := by rw [vel_sq]; unfold shell; ring
  rw [equilibrium_trace hg,equilibrium_trace hg,outgoing,heq,wall_integral hθ hA,
    hv,show -(2*shell a y z)/(2*θ) = -shell a y z/θ by ring]
  change A * _ = (1-α)*(A*_) + _
  field_simp
  ring

/-- The barometric family provides solutions for all positive mass, gravity
and temperature parameters and all positive accommodation fractions. -/
theorem equilibrium_solution (hg : 0 < g) (hθ : 0 < θ) (hm : 0 < m)
    (hα : α ∈ Ioc (0:ℝ) 1) (hp : 6 < p) :
    Solution (equilibrium m g θ) g θ α p := by
  refine ⟨hg,hθ,hα,hp,?_,?_,?_,?_⟩
  · unfold equilibrium barometric energy
    fun_prop
  · intro t x v
    unfold equilibrium barometric
    positivity
  · obtain ⟨C,hC,h⟩ := gaussian_weight
      (show 0 < m*g/θ*(2*π*θ)^(-(3:ℝ)/2) by positivity)
      zero_lt_one (show 0 < p by linarith)
    refine ⟨C,hC, fun t _ => Eventually.of_forall fun x hx => Eventually.of_forall fun v => ?_⟩
    have he : 0 ≤ energy g x v := by unfold energy; positivity
    have h' := h (energy g x v/θ) (by positivity)
    have hpos : 0 < 1+2*energy g x v/θ := by positivity
    rw [neg_one_mul, ← neg_div,← mul_div_assoc, show -p/2 = -(p/2) by ring,
      Real.rpow_neg hpos.le, ← div_eq_mul_inv,le_div_iff₀ (by positivity)] at h'
    rw [abs_of_nonneg (show 0 ≤ equilibrium m g θ t x v by unfold equilibrium barometric; positivity),
      mul_comm]
    exact h'
  · exact Eventually.of_forall fun a _ => Eventually.of_forall fun y =>
      Eventually.of_forall fun z => Eventually.of_forall fun d =>
        ⟨equilibrium_flight hg m θ a y z d,equilibrium_wall hg hθ hm α a y z d⟩

end
end Column
