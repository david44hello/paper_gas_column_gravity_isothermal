-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabOperator

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma power_le_of_root_le {x b : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (hn : (n : ℝ) ≠ 0)
    (hr : x ^ (1 / (n : ℝ)) ≤ b) : x ≤ b^n := by
  calc
    x = (x ^ (1 / (n : ℝ))) ^ n := by
      rw [← Real.rpow_mul_natCast hx, one_div,
        inv_mul_cancel₀ hn, Real.rpow_one]
    _ ≤ b^n := pow_le_pow_left₀ (Real.rpow_nonneg hx _) hr n

theorem small_scaled_power {A : Action Site} {t : ℝ} (ht : rad A < t) :
    ∃ n : ℕ, ‖(t:ℂ)⁻¹ ^ n • ((A^n) (1 : C(Site,ℂ)))‖ ≤ 1/2 := by
  have ha : 0 ≤ rad A := ENNReal.toReal_nonneg
  have ht₀ : 0 < t := ha.trans_lt ht
  obtain ⟨b, hab, hbt⟩ := exists_between ht
  have hb : 0 < b := ha.trans_lt hab
  have hlim : Tendsto (fun n : ℕ => ‖A^n‖ ^ (1 / (n : ℝ)))
      atTop (𝓝 (rad A)) := by
    simpa only [one_div] using (rad_limit A)
  have hroot : ∀ᶠ n : ℕ in atTop, ‖A^n‖ ^ (1 / (n : ℝ)) < b :=
    hlim.eventually (Iio_mem_nhds hab)
  have hgeo : Tendsto (fun n : ℕ => (b/t)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb.le ht₀.le)
      ((div_lt_one ht₀).2 hbt)
  have hdecay : Tendsto (fun n : ℕ => (b/t)^n * ‖(1 : C(Site,ℂ))‖)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using hgeo.mul_const ‖(1 : C(Site,ℂ))‖
  have hsmall : ∀ᶠ n : ℕ in atTop, (b/t)^n * ‖(1 : C(Site,ℂ))‖ < 1/2 :=
    hdecay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨n, hn, hr, hs⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hroot.and hsmall)).exists
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpow : ‖A^n‖ ≤ b^n :=
    power_le_of_root_le (x := ‖A^n‖) (norm_nonneg (A^n)) hn' hr.le
  have hinv : 0 ≤ (t⁻¹)^n := pow_nonneg (inv_nonneg.mpr ht₀.le) n
  refine ⟨n, ?_⟩
  calc
    ‖(t:ℂ)⁻¹ ^ n • ((A^n) (1 : C(Site,ℂ)))‖
        = (t⁻¹)^n * ‖(A^n) (1 : C(Site,ℂ))‖ := by
          rw [norm_smul, norm_pow, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos ht₀]
    _ ≤ (t⁻¹)^n * (‖A^n‖ * ‖(1 : C(Site,ℂ))‖) :=
      mul_le_mul_of_nonneg_left ((A^n).le_opNorm _) hinv
    _ ≤ (t⁻¹)^n * (b^n * ‖(1 : C(Site,ℂ))‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) hinv
    _ = (b/t)^n * ‖(1 : C(Site,ℂ))‖ := by
      rw [← mul_assoc, ← mul_pow, mul_comm t⁻¹ b, div_eq_mul_inv]
    _ ≤ 1/2 := hs.le

end
end Column.Slab
