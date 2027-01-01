-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Windows

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Metric
theorem compact_ae {F : ℕ → State} {D : State} (h : onCompacts atTop F D) :
    ∀ᵐ z ∂space, Tendsto (fun n => F n z) atTop (𝓝 (D z)) := by
  have hall : ∀ᵐ z ∂space, ∀ R k : ℕ, ∀ᶠ n : ℕ in atTop,
      z ∈ closedBall (0 : Point) R → |F n z - D z| ≤ 1 / ((k : ℝ) + 1) := by
    refine ae_all_iff.mpr fun R => ?_
    refine ae_all_iff.mpr fun k => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (h R (1 / ((k : ℝ) + 1)) (by positivity))
    have htail : ∀ᵐ z ∂space, ∀ n : ℕ, N ≤ n →
        z ∈ closedBall (0 : Point) R → |F n z - D z| ≤ 1 / ((k : ℝ) + 1) := by
      refine ae_all_iff.mpr fun n => ?_
      by_cases hn : N ≤ n
      · exact (hN n hn).mono fun z hz _ => hz
      · exact Eventually.of_forall fun z hle => (hn hle).elim
    exact htail.mono fun z hz => eventually_atTop.2 ⟨N, hz⟩
  refine hall.mono fun z hz => ?_
  obtain ⟨R, hR⟩ := exists_nat_gt (dist z (0 : Point))
  have hmem : z ∈ closedBall (0 : Point) R := Metric.mem_closedBall.mpr hR.le
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine (hz R k).mono fun n hn => ?_
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hn hmem) hk

end
end Column.Ancient
