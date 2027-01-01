-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabFlight
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem flight_int {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun t : ℝ => exp (-m*t)) (Ioi 0) := by
  apply integrableOn_exp_mul_Ioi
  exact neg_neg_of_pos hm

theorem flight_tail {m : ℝ} (hm : 0 < m) (b : ℝ) :
    (∫ t in Ioi b, exp (-m*t)) = exp (-m*b)/m := by
  rw [integral_exp_mul_Ioi]
  · field_simp
  · exact neg_neg_of_pos hm

theorem flight_mean {m b : ℝ} (hm : 0 < m) (hb : 0 < b) :
    ∃ d ∈ Icc (0:ℝ) b, (∫ t in Ioc 0 b, exp (-m*t)) = (1-exp (-m*b))/m ∧
      (∫ t in Ioc 0 b, exp (-m*t)*t) = (1-exp (-m*b))/m*d := by
  have hi : IntegrableOn (fun t : ℝ => exp (-m*t)) (Ioc 0 b) :=
    (flight_int hm).mono_set (fun _ ht => ht.1)
  have ht : IntegrableOn (fun t : ℝ => exp (-m*t)) (Ioi b) :=
    (flight_int hm).mono_set (fun _ hx => lt_trans hb hx)
  have hd : Disjoint (Ioc 0 b) (Ioi b) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have hu : Ioc 0 b ∪ Ioi b = Ioi (0:ℝ) := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact lt_trans hb h
    · intro h
      rcases le_or_gt t b with htb | hbt
      · exact Or.inl ⟨h, htb⟩
      · exact Or.inr hbt
  have hden : (∫ t in Ioc 0 b, exp (-m*t)) = (1-exp (-m*b))/m := by
    have hsplit := setIntegral_union hd measurableSet_Ioi hi ht
    rw [hu, flight_tail hm 0, flight_tail hm b, mul_zero, Real.exp_zero] at hsplit
    rw [sub_div]
    exact eq_sub_of_add_eq hsplit.symm
  have hpos : 0 < (1-exp (-m*b))/m := by
    apply div_pos _ hm
    apply sub_pos.mpr
    exact Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hm) hb)
  have hmoment : IntegrableOn (fun t : ℝ => exp (-m*t)*t) (Ioc 0 b) := by
    have hc : Continuous (fun t : ℝ => exp (-m*t)*t) := by fun_prop
    have hcc : IntegrableOn (fun t : ℝ => exp (-m*t)*t) (Icc 0 b) :=
      hc.integrableOn_Icc
    exact hcc.mono_set (fun _ hx => ⟨hx.1.le, hx.2⟩)
  have hmem : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 b), t ∈ Ioc 0 b :=
    ae_restrict_mem measurableSet_Ioc
  have hnonneg : 0 ≤ ∫ t in Ioc 0 b, exp (-m*t)*t := by
    apply integral_nonneg_of_ae
    filter_upwards [hmem] with t hx
    exact mul_nonneg (Real.exp_pos _).le hx.1.le
  have hupper : (∫ t in Ioc 0 b, exp (-m*t)*t) ≤ (1-exp (-m*b))/m*b := by
    rw [← hden, ← integral_mul_const]
    apply integral_mono_ae hmoment (Integrable.mul_const hi b)
    filter_upwards [hmem] with t hx
    exact mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos _).le
  refine ⟨(∫ t in Ioc 0 b, exp (-m*t)*t) / ((1-exp (-m*b))/m),
    ⟨div_nonneg hnonneg hpos.le, (div_le_iff₀ hpos).mpr ?_⟩, hden, ?_⟩
  · rw [mul_comm b]
    exact hupper
  · symm
    rw [mul_comm, div_mul_cancel₀ _ hpos.ne']

end
end Column.Slab
