-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightExp
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma flight_exp_indicator {m : ℝ} (hm : 0 < m) (a : ℝ) :
    Integrable ((Ioi a).indicator (fun t => exp (-m*t))) := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hm) _

private lemma flight_ceil_step {x : ℝ} (hx : 0 < x) :
    ⌈x⌉₊ = ⌈x-1⌉₊ + 1 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (x-1)]
  · cases hn : ⌈x⌉₊ with
    | zero =>
      have hu := Nat.le_ceil x
      rw [hn, Nat.cast_zero] at hu
      exact (not_lt_of_ge hu hx).elim
    | succ n =>
      have hu := Nat.le_ceil x
      rw [hn, Nat.cast_succ] at hu
      apply Nat.succ_le_succ
      apply Nat.ceil_le.mpr
      linarith

/-- The exponentially weighted fraction lost at preceding contacts. -/
private def flightDeficit (m α d D t : ℝ) : ℝ :=
  (1-(1-α)^⌈(t-d)/D⌉₊) * exp (-m*t)

private lemma flightDeficit_zero (m α : ℝ) {d D t : ℝ}
    (hD : 0 < D) (ht : t ≤ d) :
    flightDeficit m α d D t = 0 := by
  have hz : ⌈(t-d)/D⌉₊ = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [Nat.ceil_le, Nat.cast_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hD.le
  simp [flightDeficit, hz]

private lemma flightDeficit_int {m α d D : ℝ}
    (hm : 0 < m) (ha : α ∈ Ioc (0:ℝ) 1) (hD : 0 < D) :
    Integrable (flightDeficit m α d D) := by
  have hn : Monotone (fun t : ℝ => ⌈(t-d)/D⌉₊) := by
    intro s t hst
    apply Nat.ceil_le.mpr
    exact (div_le_div_of_nonneg_right
      (show s-d ≤ t-d by linarith) hD.le).trans (Nat.le_ceil _)
  have hp : Measurable (fun n : ℕ => (1-α)^n) :=
    measurable_of_countable _
  have hw : Measurable (fun t : ℝ => (1-α)^⌈(t-d)/D⌉₊) :=
    hp.comp hn.measurable
  have he : Measurable (fun t : ℝ => exp (-m*t)) := by
    fun_prop
  have hmeas : Measurable (flightDeficit m α d D) := by
    unfold flightDeficit
    exact (measurable_const.sub hw).mul he
  refine (flight_exp_indicator hm d).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with t
  by_cases ht : d < t
  · rw [Set.indicator_of_mem (show t ∈ Ioi d from ht)]
    have h0 : 0 ≤ 1-α := sub_nonneg.mpr ha.2
    have h1 : 1-α ≤ 1 := sub_le_self _ ha.1.le
    have hw0 : 0 ≤ 1-(1-α)^⌈(t-d)/D⌉₊ :=
      sub_nonneg.mpr (pow_le_one₀ h0 h1)
    unfold flightDeficit
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (exp_pos _).le)]
    exact mul_le_of_le_one_left (exp_pos _).le
      (sub_le_self _ (pow_nonneg h0 _))
  · rw [flightDeficit_zero m α hD (le_of_not_gt ht), norm_zero,
      Set.indicator_of_notMem (show t ∉ Ioi d from ht)]

/-- Beyond the first contact, the remaining loss is a translated
copy of the full loss, multiplied by the survival and flight factors. -/
private lemma flightDeficit_step (m α d : ℝ) {D : ℝ}
    (hD : 0 < D) (t : ℝ) :
    flightDeficit m α d D t -
      α * (Ioi d).indicator (fun s => exp (-m*s)) t =
      (1-α)*exp (-m*D) * flightDeficit m α d D (t + -D) := by
  by_cases ht : d < t
  · rw [Set.indicator_of_mem (show t ∈ Ioi d from ht)]
    have hshift : (t + -D - d)/D = (t-d)/D - 1 := by
      field_simp
      ring
    have hc : ⌈(t-d)/D⌉₊ = ⌈(t + -D - d)/D⌉₊ + 1 := by
      rw [hshift]
      exact flight_ceil_step (div_pos (sub_pos.mpr ht) hD)
    have he : exp (-m*t) = exp (-m*D) * exp (-m*(t + -D)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold flightDeficit
    rw [hc, pow_succ, he]
    ring
  · rw [flightDeficit_zero m α hD (le_of_not_gt ht),
      Set.indicator_of_notMem (show t ∉ Ioi d from ht),
      flightDeficit_zero m α hD (show t + -D ≤ d by linarith)]
    ring

private lemma flightDeficit_integral {m α d D : ℝ}
    (hm : 0 < m) (ha : α ∈ Ioc (0:ℝ) 1) (hD : 0 < D)
    (hg : Integrable (flightDeficit m α d D)) :
    (∫ t, flightDeficit m α d D t) =
      α * (exp (-m*d)/m) / (1-(1-α)*exp (-m*D)) := by
  have hrec :
      (∫ t, flightDeficit m α d D t) - α * (exp (-m*d)/m) =
        (1-α)*exp (-m*D) * (∫ t, flightDeficit m α d D t) := by
    calc
      _ = ∫ t, flightDeficit m α d D t -
          α * (Ioi d).indicator (fun s => exp (-m*s)) t := by
        rw [integral_sub hg ((flight_exp_indicator hm d).const_mul α),
          integral_const_mul, integral_indicator measurableSet_Ioi,
          flight_tail hm]
      _ = ∫ t, (1-α)*exp (-m*D) *
          flightDeficit m α d D (t + -D) := by
        apply integral_congr_ae
        filter_upwards with t
        exact flightDeficit_step m α d hD t
      _ = _ := by
        rw [integral_const_mul, integral_add_right_eq_self]
  have he : exp (-m*D) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hm) hD)
  have hr : (1-α)*exp (-m*D) < 1 :=
    lt_of_le_of_lt
      (mul_le_of_le_one_left (exp_pos _).le (sub_le_self _ ha.1.le)) he
  have hne : 1-(1-α)*exp (-m*D) ≠ 0 := (sub_pos.mpr hr).ne'
  apply (eq_div_iff hne).mpr
  linear_combination hrec

private lemma flightDeficit_restrict {m α d D : ℝ}
    (hd : 0 ≤ d) (hD : 0 < D) :
    (∫ t in Ioi (0:ℝ), flightDeficit m α d D t) =
      ∫ t, flightDeficit m α d D t := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht)]
  · rw [Set.indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht),
      flightDeficit_zero m α hD ((le_of_not_gt ht).trans hd)]

theorem flight_loss {m α d D : ℝ} (hm : 0 < m) (ha : α ∈ Ioc (0:ℝ) 1)
    (hd : 0 ≤ d) (hD : 0 < D) :
    (∫ t in Ioi (0:ℝ), (1-α)^⌈(t-d)/D⌉₊ * exp (-m*t)) =
      (1-α*exp (-m*d)/(1-(1-α)*exp (-m*D)))/m := by
  have hg : Integrable (flightDeficit m α d D) :=
    flightDeficit_int hm ha hD
  have hgi : IntegrableOn (flightDeficit m α d D) (Ioi 0) :=
    hg.integrableOn
  calc
    _ = ∫ t in Ioi (0:ℝ), exp (-m*t) - flightDeficit m α d D t := by
      apply integral_congr_ae
      filter_upwards with t
      unfold flightDeficit
      ring
    _ = _ := by
      rw [integral_sub (flight_int hm) hgi,
        flight_tail hm, mul_zero, exp_zero,
        flightDeficit_restrict hd hD, flightDeficit_integral hm ha hD hg]
      ring

end
end Column.Slab
