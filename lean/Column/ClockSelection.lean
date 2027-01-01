-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorDrift

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Falling

private lemma clock_indices {a : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 0)) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ n, a (j n) < r ^ n := by
  have h : ∀ n : ℕ, ∃ k : ℕ, ∀ i ≥ k, a i < r ^ n := by
    intro n
    have hp : 0 < r ^ n :=
      bot_lt_iff_ne_bot.mpr (pow_ne_zero n hr.ne')
    exact eventually_atTop.1 (ha.eventually (gt_mem_nhds hp))
  choose k hk using h
  let j : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) (k 0)
      (fun n i => max (i + 1) (k (n + 1)))
  have hj : StrictMono j := by
    apply strictMono_nat_of_lt_succ
    intro n
    change j n < max (j n + 1) (k (n + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hjk : ∀ n, k n ≤ j n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n =>
      change k (n + 1) ≤ max (j n + 1) (k (n + 1))
      exact le_max_right _ _
  exact ⟨j, hj, fun n => hk n (j n) (hjk n)⟩

theorem select_clock {d : ℕ → ℝ → ℝ≥0∞} (hm : ∀ n, Measurable (d n))
    (ht : Tendsto (fun n => ∫⁻ s, d n s ∂clock) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ᵐ s ∂clock, Tendsto (fun n => d (j n) s) atTop (𝓝 0) := by
  obtain ⟨r, hr, hr1⟩ := exists_between (zero_lt_one : (0 : ℝ≥0∞) < 1)
  obtain ⟨j, hj, hb⟩ := clock_indices ht hr
  refine ⟨j, hj, ?_⟩
  have hgeom : (∑' n : ℕ, r ^ n) < ⊤ := by
    rw [ENNReal.tsum_geometric, lt_top_iff_ne_top]
    intro h
    exact (tsub_pos_of_lt hr1).ne' (ENNReal.inv_eq_top.mp h)
  have hfin : (∫⁻ s, ∑' n, d (j n) s ∂clock) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hm (j n)).aemeasurable)]
    exact (lt_of_le_of_lt
      (tsum_le_tsum (fun n => (hb n).le)) hgeom).ne
  have hmeas : Measurable (fun s => ∑' n, d (j n) s) := by
    have hsum : ∀ k : ℕ,
        Measurable (fun s => ∑ n ∈ Finset.range k, d (j n) s) := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact measurable_const
      | succ k ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (hm (j k))
    simp only [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup hsum
  have hae : ∀ᵐ s ∂clock, (∑' n, d (j n) s) < ⊤ := by
    apply ae_lt_top
    · exact hmeas
    · exact hfin
  filter_upwards [hae] with s hs
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs.ne

private lemma clock_mass_bound (a b : State) (hb : Measurable b) :
    mass a ≤ mass b + discrepancy a b := by
  unfold mass discrepancy
  rw [← lintegral_add_left hb.ennreal_ofReal]
  refine lintegral_mono fun z => ?_
  calc
    ENNReal.ofReal (a z) ≤ ENNReal.ofReal (b z + |a z - b z|) := by
      apply ENNReal.ofReal_le_ofReal
      linarith [le_abs_self (a z - b z)]
    _ ≤ ENNReal.ofReal (b z) + ENNReal.ofReal |a z - b z| := by
      apply ENNReal.ofReal_add_le

private lemma clock_limit_le {x y : ℝ≥0∞} {e : ℕ → ℝ≥0∞}
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, x ≤ y + e n) : x ≤ y := by
  have hl : Tendsto (fun n => y + e n) atTop (𝓝 (y + 0)) :=
    tendsto_const_nhds.add he
  rw [add_zero] at hl
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hl h

theorem window_mass {u : ℕ → State} {v : State} {m : ℝ}
    (hu : ∀ i, Measurable (u i)) (hv : Measurable v)
    (hm : ∀ᶠ i in atTop, mass (u i) = ENNReal.ofReal m)
    (hd : Tendsto (fun i => discrepancy (u i) v) atTop (𝓝 0)) :
    mass v = ENNReal.ofReal m := by
  refine le_antisymm (clock_limit_le hd ?_) (clock_limit_le hd ?_)
  · filter_upwards [hm] with i hi
    have hs : discrepancy v (u i) = discrepancy (u i) v := by
      unfold discrepancy
      apply lintegral_congr_ae
      exact Eventually.of_forall fun z =>
        congrArg ENNReal.ofReal (abs_sub_comm (v z) (u i z))
    rw [← hi, ← hs]
    exact clock_mass_bound v (u i) (hu i)
  · filter_upwards [hm] with i hi
    rw [← hi]
    exact clock_mass_bound (u i) v hv

end
end Column.Isolated
