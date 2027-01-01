-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandIntegrable
public import Column.BandCost
public import Column.ThermalBudget

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {T t A H K α p P m : ℝ} {b : ℝ → ℝ} {f : Gas}

theorem band_source_point (hf : OnInterval T α p P f)
    (hb : ∀ e, 0 < b e) (hK : 0 ≤ K) (A t x : ℝ) (v : V) :
    -bandSource A H K b f t (x,v) ≤ bandMark A H (x,v) * frequency (f t x) v := by
  rw [bandSource,← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (bandMark_nonneg _ _ _)
  obtain ⟨-,-,-,hs,-,hsy⟩ :=
    band_values (hb (energy 1 x v)) hK (hf.nonneg t x v)
  have hν : 0 ≤ frequency (f t x) v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg t x w)
  have hn := mul_nonneg hs (gain_nonneg (hf.nonneg t x) v)
  have hle := mul_le_mul_of_nonneg_left hsy hν
  simp only [net,Q_eq,val]
  linarith only [hn,hle]

theorem band_loss_at (hf : OnInterval T α p P f) (ht : t ∈ Icc (0:ℝ) T)
    (hp : 6 < p) (hP : 0 ≤ P) (hA : 1 ≤ A) (hwidth : H ∈ Ioc (0:ℝ) A) (hb : ∀ e, 0 < b e) (hK : 0 ≤ K)
    (hi : Integrable (bandSource A H K b f t) space) :
    -(∫ z, bandSource A H K b f t z ∂space) ≤
      24*A^2*H^2 * (∫ z, firstGas f t z ∂space) := by
  have hfirst : Integrable (firstGas f t) space := (first_moment_control hf ht hp hP).2.1
  rw [space,integral_prod _ hi,integral_prod _ hfirst,← integral_neg,← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_left.neg (hfirst.integral_prod_left.const_mul _)
  filter_upwards [hi.prod_right_ae,hfirst.prod_right_ae,ae_restrict_mem measurableSet_Ioi]
    with x hix hfx hx
  obtain ⟨hc,hle⟩ := band_cost (k := f t x) hA hwidth hx (hf.at_slice _ _) (hf.nonneg t x) hfx
  refine le_trans ?_ hle
  rw [Pi.neg_apply,← integral_neg]
  exact integral_mono hix.neg hc (band_source_point (H := H) hf hb hK A t x)

theorem band_loss (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (hP : 0 ≤ P) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hA : 1 ≤ A) (hwidth : H ∈ Ioc (0:ℝ) A) (hb : ∀ e, 0 < b e) (hK : 0 ≤ K)
    (hi : Integrable (Function.uncurry (bandSource A H K b f)) ((times T).prod space)) :
    -(∫ t, ∫ z, bandSource A H K b f t z ∂space ∂times T) ≤
      T * (24*A^2*H^2 * momentBudget f m) := by
  rw [← integral_neg]
  apply integrate_time hT hi.integral_prod_left.neg
  filter_upwards [hi.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with t ht hi'
  have ht' : t ∈ Icc (0:ℝ) T := Ioc_subset_Icc_self hi'
  have h := thermal_first (hf.shorten ht'.2 le_rfl) ht'.1 hp hP ha hm hH
  exact (band_loss_at hf ht' hp hP hA hwidth hb hK ht).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

end
end Column.HTheorem
