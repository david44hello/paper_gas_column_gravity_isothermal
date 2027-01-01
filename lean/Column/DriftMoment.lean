-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.EnergyTails
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Tactic

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

theorem cloud_meas (m g θ : ℝ) (w : V) : Measurable (cloud m g θ w) := by
  unfold cloud barometric energy
  fun_prop

theorem translated (F : Point → ℝ≥0∞) (hF : Measurable F) (w : V) :
    (∫⁻ z, F (z.1,z.2+w) ∂space) = ∫⁻ z, F z ∂space := by
  have hm : Measurable (fun z : Point => F (z.1,z.2+w)) := by fun_prop
  rw [space,lintegral_prod _ hm.aemeasurable,lintegral_prod _ hF.aemeasurable]
  exact lintegral_congr (fun x => lintegral_add_right_eq_self (fun v => F (x,v)) w)

theorem reversed (F : Point → ℝ≥0∞) (hF : Measurable F) (w : V) :
    (∫⁻ z, F (z.1,w-z.2) ∂space) = ∫⁻ z, F z ∂space := by
  have hm : Measurable (fun z : Point => F (z.1,w-z.2)) := by fun_prop
  rw [space,lintegral_prod _ hm.aemeasurable,lintegral_prod _ hF.aemeasurable]
  exact lintegral_congr (fun x => lintegral_sub_left_eq_self (fun v => F (x,v)) w)

theorem drift_moment {m g θ : ℝ} (hg : 0 < g) (ht : 0 < θ) (hm : 0 < m)
    (hM : mass (cloud m g θ 0) = ENNReal.ofReal m)
    (hE : amount g (cloud m g θ 0) = ENNReal.ofReal (m*(5/2*θ))) (w : V) :
    amount g (cloud m g θ w) = ENNReal.ofReal (m*(‖w‖^2/2+5/2*θ)) := by
  let u := cloud m g θ 0
  let F := fun z : Point => ENNReal.ofReal (E g z * cloud m g θ w z)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp ((E_meas g).mul (cloud_meas _ _ _ _))
  have hA : Measurable (fun z : Point => F (z.1,z.2+w)) := by fun_prop
  have hE' : Measurable (fun z => ENNReal.ofReal (E g z*u z)) :=
    ENNReal.measurable_ofReal.comp ((E_meas g).mul (cloud_meas _ _ _ _))
  have double (x : ℝ) : 2 * ENNReal.ofReal x = ENNReal.ofReal (2*x) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hs : (2:ℝ≥0∞) * amount g (cloud m g θ w) =
      2 * ENNReal.ofReal (m*(‖w‖^2/2+5/2*θ)) := by
    calc
      _ = ∫⁻ z, F (z.1,z.2+w) + F (z.1,w-z.2) ∂space := by
        rw [lintegral_add_left hA, translated _ hF,reversed _ hF,two_mul]
        rfl
      _ = 2*amount g u + ENNReal.ofReal (‖w‖^2)*mass u := by
        have h2 : Measurable (fun z => 2 * ENNReal.ofReal (E g z*u z)) := measurable_const.mul hE'
        unfold amount mass
        rw [← lintegral_const_mul _ hE',← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_add_left h2]
        apply lintegral_congr_ae
        have hq : ∀ᵐ z ∂space, 0 < z.1 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [hq] with z hz
        have hu : 0 ≤ u z := by unfold u cloud barometric; positivity
        have hn (v : V) : 0 ≤ E g (z.1,v) := by simp only [E,energy]; positivity
        have h₁ : cloud m g θ w (z.1,z.2+w) = u z := by simp [u,cloud]
        have h₂ : cloud m g θ w (z.1,w-z.2) = u z := by
          simp [u,cloud,energy,sub_right_comm w z.2 w]
        dsimp only [F]
        rw [h₁,h₂, ← ENNReal.ofReal_add (mul_nonneg (hn _) hu) (mul_nonneg (hn _) hu),
          double,
          ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_add
            (mul_nonneg (by norm_num) (mul_nonneg (hn z.2) hu)) (mul_nonneg (sq_nonneg _) hu)]
        congr 1
        simp only [E,energy, add_comm z.2 w]
        linarith only [congrArg (fun s => s*u z) (parallelogram_law_with_norm ℝ w z.2)]
      _ = _ := by
        unfold u
        rw [hM,hE,double,double,← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hm' := congrArg (fun x : ℝ≥0∞ => (2:ℝ≥0∞)⁻¹*x) hs
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num),one_mul] using hm'

end
end Column.Isolated
