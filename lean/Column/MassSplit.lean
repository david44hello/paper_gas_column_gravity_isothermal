-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Tactic

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

def below (κ : ℝ) (v : State) :=
  ∫⁻ z, (if κ ≤ (z.2 0)^2/2 + z.1 then 0 else ENNReal.ofReal (v z)) ∂space

private lemma split_real_high {a b : ℝ} : |a-b| + b ≤ a + 2*|a-b| := by
  have h := neg_abs_le (a-b)
  linarith

private lemma split_real_low {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a-b| + b ≤ a + 2*b := by
  have h : |a-b| ≤ a+b := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma split_lift {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : |a-b| + b ≤ a + 2*c) :
    ENNReal.ofReal |a-b| + ENNReal.ofReal b ≤
      ENNReal.ofReal a + 2 * ENNReal.ofReal c := by
  have h2 : (2:ℝ≥0∞) * ENNReal.ofReal c = ENNReal.ofReal (2*c) := by
    rw [two_mul, two_mul, ENNReal.ofReal_add hc hc]
  have h2c : (0:ℝ) ≤ 2*c := by linarith
  rw [h2, ← ENNReal.ofReal_add (abs_nonneg _) hb, ← ENNReal.ofReal_add ha h2c]
  exact ENNReal.ofReal_le_ofReal h

private lemma measurable_vertical : Measurable (fun z : Point => z.2 0) := by
  fun_prop

private lemma measurableSet_high (κ : ℝ) :
    MeasurableSet {z : Point | κ ≤ (z.2 0)^2/2 + z.1} :=
  measurableSet_le measurable_const
    (((measurable_vertical.pow_const 2).div_const 2).add measurable_fst)

theorem distance_bound {u v : State} (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ z, 0 ≤ u z) (hv0 : ∀ z, 0 ≤ v z)
    (he : mass u = mass v) (hf : mass v ≠ ⊤) (κ : ℝ) :
    discrepancy u v ≤ 2 * (above κ u v + below κ v) := by
  have hmu : Measurable (fun z : Point => ENNReal.ofReal (u z)) := hu.ennreal_ofReal
  have hmv : Measurable (fun z : Point => ENNReal.ofReal (v z)) := hv.ennreal_ofReal
  have hB : Measurable (fun z : Point =>
      if κ ≤ (z.2 0)^2/2 + z.1 then (0:ℝ≥0∞) else ENNReal.ofReal (v z)) :=
    Measurable.ite (measurableSet_high κ) measurable_const hmv
  have h2 : (2:ℝ≥0∞) ≠ ⊤ := by norm_num
  have hpt : ∀ z : Point,
      ENNReal.ofReal |u z - v z| + ENNReal.ofReal (v z) ≤
        ENNReal.ofReal (u z) + 2 *
          ((if κ ≤ (z.2 0)^2/2 + z.1 then ENNReal.ofReal |u z - v z| else 0) +
            (if κ ≤ (z.2 0)^2/2 + z.1 then 0 else ENNReal.ofReal (v z))) := by
    intro z
    by_cases h : κ ≤ (z.2 0)^2/2 + z.1
    · rw [ite_eq_left h, ite_eq_left h, add_zero]
      exact split_lift (hu0 z) (hv0 z) (abs_nonneg _) split_real_high
    · rw [ite_eq_right h, ite_eq_right h, zero_add]
      exact split_lift (hu0 z) (hv0 z) (hv0 z) (split_real_low (hu0 z) (hv0 z))
  have hint : discrepancy u v + mass v ≤
      mass u + 2 * (above κ u v + below κ v) := by
    calc
      discrepancy u v + mass v =
          ∫⁻ z : Point, (ENNReal.ofReal |u z - v z| + ENNReal.ofReal (v z)) ∂space :=
        (lintegral_add_right _ hmv).symm
      _ ≤ ∫⁻ z : Point, (ENNReal.ofReal (u z) + 2 *
          ((if κ ≤ (z.2 0)^2/2 + z.1 then ENNReal.ofReal |u z - v z| else 0) +
            (if κ ≤ (z.2 0)^2/2 + z.1 then 0 else ENNReal.ofReal (v z)))) ∂space :=
        lintegral_mono fun z => hpt z
      _ = mass u + 2 * (above κ u v + below κ v) := by
        rw [lintegral_add_left hmu, lintegral_const_mul' (2:ℝ≥0∞) _ h2,
          lintegral_add_right _ hB]
        rfl
  rw [he, add_comm (mass v)] at hint
  exact (ENNReal.add_le_add_iff_right hf).mp hint

end
end Column.Isolated
