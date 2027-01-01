-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Transport

@[expose] public section
namespace Column.Falling
open MeasureTheory Filter Set Real
open scoped ENNReal Topology ContDiff
noncomputable section

private def logCombination (k : V → ℝ) (v w : V) : ℝ :=
  (4 * (log (k (v + (1 : ℝ) • w)) + log (k (v + (-1 : ℝ) • w))) -
    (log (k (v + (2 : ℝ) • w)) + log (k (v + (-2 : ℝ) • w)))) / 6

private theorem logCombination_value (M : Cell) (v w : V) :
    logCombination (value M) v w = log (value M v) := by
  by_cases hc : 0 < M.c
  · simp only [logCombination, value, ite_eq_left hc, Real.log_exp, polynomial,
      realV_sq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp [logCombination, value, hc]

private theorem logCombination_meas {X : Type} [MeasurableSpace X]
    (f : X → V → ℝ) (hf : Measurable (Function.uncurry f)) (v : V) :
    Measurable (fun p : X × V => logCombination (f p.1) v p.2) := by
  have hs (a : ℝ) :
      Measurable (fun p : X × V => log (f p.1 (v + a • p.2))) := by
    have hp : Measurable (fun p : X × V => (p.1, v + a • p.2)) := by
      fun_prop
    exact Real.measurable_log.comp (hf.comp hp)
  unfold logCombination
  exact ((measurable_const.mul ((hs 1).add (hs (-1)))).sub
    ((hs 2).add (hs (-2)))).div measurable_const

private theorem logCombination_ae (k : V → ℝ) (M : Cell) (v : V)
    (hk : ∀ᵐ w : V, k w = value M w) :
    ∀ᵐ w : V, logCombination k v w = log (value M v) := by
  have hshift (a : ℝ) (ha : a ≠ 0) :
      ∀ᵐ w : V, k (v + a • w) = value M (v + a • w) := by
    exact (Measure.quasiMeasurePreserving_smul (volume : Measure V) ha).ae
      ((measurePreserving_add_left (volume : Measure V) v).quasiMeasurePreserving.ae hk)
  filter_upwards [hshift 1 one_ne_zero, hshift (-1) (by norm_num),
    hshift 2 (by norm_num), hshift (-2) (by norm_num)] with w h₁ h₂ h₃ h₄
  rw [← logCombination_value M v w]
  unfold logCombination
  rw [h₁, h₂, h₃, h₄]

private theorem unit_ball_volume_ne_zero :
    volume.real (Metric.ball (0 : V) 1) ≠ 0 := by
  have hp : 0 < volume (Metric.ball (0 : V) 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hf : volume (Metric.ball (0 : V) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : V) 1).measure_lt_top
  exact (ENNReal.toReal_pos hp.ne' hf.ne).ne'

theorem recover_log {X : Type} [MeasurableSpace X] (f : X → V → ℝ)
    (hf : Measurable (Function.uncurry f)) (v : V) :
    ∃ L : X → ℝ, Measurable L ∧ ∀ (x : X) (M : Cell),
      (∀ᵐ w : V, f x w = value M w) → L x = log (value M v) := by
  let s : Set V := Metric.ball 0 1
  let F : X × V → ℝ := fun p => logCombination (f p.1) v p.2
  have hF : Measurable F := logCombination_meas f hf v
  have hI : Measurable (fun x : X => ∫ w in s, F (x, w)) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact hF.stronglyMeasurable
  refine ⟨fun x => (∫ w in s, F (x, w)) / volume.real s,
    hI.div measurable_const, ?_⟩
  intro x M hx
  change (∫ w in s, F (x, w)) / volume.real s = log (value M v)
  have he : (∫ w in s, F (x, w)) = ∫ _w in s, log (value M v) := by
    apply integral_congr_ae
    exact ae_restrict_of_ae (logCombination_ae (f x) M v hx)
  have hs : volume.real s ≠ 0 := unit_ball_volume_ne_zero
  rw [he, setIntegral_const, smul_eq_mul]
  exact (div_eq_iff hs).2 (mul_comm _ _)

end
end Column.Falling
