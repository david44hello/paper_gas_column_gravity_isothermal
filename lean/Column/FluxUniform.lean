-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.GoodTimes
public import Column.ChooseTimes
public import Column.DelayDecay

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {m α p : ℝ}

/-- Spikes on sets of positive measure would give a sequence of times with
large flux error and summably small error over growing preceding intervals. -/
theorem flux_uniform (hf : Solution f 1 1 α p) (hm : 0 < m)
    (h : flightGrowth f m) (ha : meanFlux f m) : lateFlux f m := by
  obtain ⟨P,k,T,_,hh⟩ := ordinary hf hm h
  by_contra hn
  obtain ⟨δ,t,hδ,ht,hu,hd,hb⟩ := choose_times ha hn hh
  have hj := delay_decay (flux_meas hf m) (fun s => abs_nonneg _) (t := t) hb
  have hsmall := flux_limit hf ht hu (speed_delays hj)
  obtain ⟨n,hlt⟩ := (hsmall.eventually (gt_mem_nhds hδ)).exists
  exact (hd n).not_ge hlt.le

end
end Column.WallDecay
