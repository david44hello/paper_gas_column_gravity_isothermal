-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.OddPair

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem scattering_joint_meas (q : ℝ) :
    Measurable (fun p : Direction × Direction => scattering q p.1 p.2) := by
  let t : Direction × Direction → ℝ := fun p => inner ℝ p.1.val p.2.val
  have ht : Measurable t := by
    have hc : Continuous t := by
      unfold t
      fun_prop
    exact hc.measurable
  change Measurable (fun p => if 0 < t p then 8 * (t p)^(q-3) else (0 : ℝ))
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    (measurable_const.mul (ht.pow_const (q-3))) measurable_const

private lemma gain_pair_integrable {q : ℝ} (hq : 5 ≤ q) {f g : Direction → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ v, |f v| ≤ 1) (bg : ∀ v, |g v| ≤ 1) :
    Integrable (fun p : Direction × Direction =>
      scattering q p.1 p.2 * f p.2 * g p.1) (angular.prod angular) := by
  let _ := Column.angular_prob
  have hm : Measurable (fun p : Direction × Direction =>
      scattering q p.1 p.2 * f p.2 * g p.1) :=
    ((scattering_joint_meas q).mul (hf.comp measurable_snd)).mul
      (hg.comp measurable_fst)
  refine (integrable_const (μ := angular.prod angular) (8 : ℝ)).mono'
    hm.aestronglyMeasurable (ae_of_all _ ?_)
  rintro ⟨v,w⟩
  change ‖scattering q v w * f w * g v‖ ≤ (8 : ℝ)
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (scattering_nonneg q v w)]
  have hs : scattering q v w ≤ 8 :=
    (scattering_anti (show (3 : ℝ) ≤ q by linarith) v w).trans
      (scattering_three v w)
  calc
    scattering q v w * |f w| * |g v|
        ≤ scattering q v w * |f w| :=
      mul_le_of_le_one_right
        (mul_nonneg (scattering_nonneg q v w) (abs_nonneg _)) (bg v)
    _ ≤ scattering q v w :=
      mul_le_of_le_one_right (scattering_nonneg q v w) (bf w)
    _ ≤ 8 := hs

theorem gain_symmetry {q : ℝ} (hq : 5 ≤ q) {f g : Direction → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ v, |f v| ≤ 1) (bg : ∀ v, |g v| ≤ 1) :
    (∫ v, angularGain q f v * g v ∂angular) =
      ∫ v, f v * angularGain q g v ∂angular := by
  let _ := Column.angular_prob
  let k : Direction → Direction → ℝ :=
    fun v w => scattering q v w * f w * g v
  have hk : Integrable (Function.uncurry k) (angular.prod angular) :=
    gain_pair_integrable hq hf hg bf bg
  calc
    (∫ v, angularGain q f v * g v ∂angular)
        = ∫ v, ∫ w, k v w ∂angular ∂angular := by
      apply integral_congr_ae
      refine ae_of_all _ fun v => ?_
      change (∫ w, scattering q v w * f w ∂angular) * g v =
        ∫ w, scattering q v w * f w * g v ∂angular
      rw [← integral_mul_const]
    _ = ∫ w, ∫ v, k v w ∂angular ∂angular :=
      integral_integral_swap hk
    _ = ∫ w, f w * angularGain q g w ∂angular := by
      apply integral_congr_ae
      refine ae_of_all _ fun w => ?_
      change (∫ v, k v w ∂angular) =
        f w * (∫ v, scattering q w v * g v ∂angular)
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun v => ?_
      change scattering q v w * f w * g v =
        f w * (scattering q w v * g v)
      rw [scattering_symm q v w]
      ring

theorem gain_integral {q : ℝ} (hq : 5 ≤ q) {f : Direction → ℝ}
    (hf : Measurable f) (bf : ∀ v, |f v| ≤ 1) :
    (∫ v, angularGain q f v ∂angular) = 4/(q-2) * ∫ v, f v ∂angular := by
  have hq' : 2 < q := by linarith
  have hone : ∀ v : Direction, angularGain q (fun _ => 1) v = 4/(q-2) := by
    intro v
    simpa only [angularGain, mul_one] using (scattering_integral hq' v).2
  have h := gain_symmetry hq (g := fun _ => 1) hf measurable_const bf
    (fun _ => by simp)
  simp only [mul_one, hone, integral_mul_const] at h
  exact h.trans (mul_comm _ _)

end
end Column.Slab
