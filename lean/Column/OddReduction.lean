-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlipGain
public import Column.TransportEnergy

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def skew (f : Direction → ℝ) (v : Direction) := (f v - f (reflected v))/2

theorem skew_meas {f : Direction → ℝ} (h : Measurable f) : Measurable (skew f) :=
  (h.sub (h.comp reflected_mp.measurable)).div_const _

theorem skew_abs {f : Direction → ℝ} (hb : ∀ v, |f v| ≤ 1) (v : Direction) :
    |skew f v| ≤ 1 := by
  unfold skew
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sub (f v) (f (reflected v)),hb v,hb (reflected v)]

theorem angle_bounded {f : Direction → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : ∀ v, |f v| ≤ c) : Integrable f angular := by
  let _ := Column.angular_prob
  refine (integrable_const c).mono' hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun v => (Real.norm_eq_abs _).le.trans (hc v)

theorem skew_pair_int {f g : Direction → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ v, |f v| ≤ 1) (bg : ∀ v, |g v| ≤ 1) :
    Integrable (fun v => 2 * skew f v * skew g v) angular := by
  refine angle_bounded ((measurable_const.mul (skew_meas hf)).mul (skew_meas hg))
    (c := 2) (fun v => ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_of_le_one_right (by positivity) (skew_abs bg v)).trans
    (mul_le_of_le_one_right (by norm_num) (skew_abs bf v))

theorem skew_sq_int {f : Direction → ℝ} (hf : Measurable f) (bf : ∀ v, |f v| ≤ 1) :
    Integrable (fun v => skew f v ^ 2) angular := by
  refine angle_bounded ((skew_meas hf).pow_const (2:ℕ)) (c := 1) (fun v => ?_)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (skew_abs bf v)

theorem odd_reduction {f g : Direction → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ v, |f v| ≤ 1) (bg : ∀ v, |g v| ≤ 1)
    (h : (∫ v, 2*skew f v*skew g v ∂angular) ≤ 2 * ∫ v, skew f v^2 ∂angular) :
    (∫ v, f v*(g v-f v) ∂angular) ≤ ∫ v, f (reflected v)*(g v-f v) ∂angular := by
  let D := fun v => (f v-f (reflected v))*(g v-f v)
  have hi (r : Direction → ℝ) (hr : Measurable r) (br : ∀ v, |r v| ≤ 2) :
      Integrable (fun v => r v*(g v-f v)) angular := by
    refine angle_bounded (hr.mul (hg.sub hf)) (c := 4) (fun v => ?_)
    rw [abs_mul]
    have hl := (abs_sub (g v) (f v)).trans (add_le_add (bg v) (bf v))
    exact (mul_le_mul (br v) hl (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hm : Measurable (fun v => f (reflected v)) := hf.comp reflected_mp.measurable
  have hd : Integrable D angular := hi _ (hf.sub hm)
    (fun v => by linarith [abs_sub (f v) (f (reflected v)),bf v,bf (reflected v)])
  have hr : Integrable (fun v => D (reflected v)) angular :=
    reflected_mp.integrable_comp_of_integrable hd
  have he : (∫ v, D v ∂angular) + (∫ v, D v ∂angular) =
      2 * ((∫ v, 2*skew f v*skew g v ∂angular) - 2*(∫ v, skew f v^2 ∂angular)) := by
    conv_lhs => rhs; rw [← integral_reflected hd]
    rw [← integral_add hd hr,← integral_const_mul,
      ← integral_sub (skew_pair_int hf hg bf bg) ((skew_sq_int hf bf).const_mul _),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    simp only [D,reflected_twice,skew]
    ring
  rw [← sub_nonpos,← integral_sub (hi _ hf (fun v => (bf v).trans (by norm_num)))
    (hi _ hm (fun v => (bf _).trans (by norm_num)))]
  simp_rw [← sub_mul]
  change (∫ v, D v ∂angular) ≤ 0
  linarith

end
end Column.Slab
