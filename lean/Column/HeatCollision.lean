-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatPair
public import Column.HeatBounds
public import Column.HeatClip
public import Column.Exhaustion
public import Column.HeatWall

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {δ p P x : ℝ} {k : V → ℝ}

theorem collision_heat_le (hk : Fiber k p P x) (hp : 6 < p)
    (hd : δ ∈ Ioc (0:ℝ) 1) (hP : 0 ≤ P) (hx : 0 < x)
    (hi : Integrable (first (inc x k))) :
    (∫ v, testLog δ x k v * Q k v) ≤ δ*((∫ v, first (inc x k) v)*(∫ v, first (inc x k) v))/2 := by
  obtain ⟨j,hj,hb,hjk,he⟩ := clipped_fiber hk hp hx hP
  have hI : first (inc x j) =ᵐ[volume] first (inc x k) := by
    filter_upwards [hjk] with v hv
    simp only [first,inc,hv]
  have hl : (fun v => testLog δ x j v * Q j v) =ᵐ[volume] fun v => testLog δ x k v * Q k v := by
    filter_upwards [hjk,he] with v hv hv'
    simp only [testLog,hv,hv']
  obtain ⟨hA,hE⟩ := bounded_log_pair hj hp hd hP hx hb
  rw [← integral_congr_ae hl,hE,← integral_congr_ae hI]
  exact pair_integral hj.pos hj.meas hd (hi.congr hI.symm) hA (log_pair_cost hd.1 hj.pos)

theorem heat_net_meas {T α p P δ : ℝ} {f : Gas} (hf : OnInterval T α p P f) :
    Measurable (Function.uncurry (prod δ f)) := by
  have hs : Measurable (fun z : ℝ × Point =>
      slope δ (energy 1 z.2.1 z.2.2) (val f z.1 z.2)) := by
    have h : Measurable (fun z : ℝ × Point => val f z.1 z.2) := hf.meas
    unfold slope shifted reference energy
    fun_prop
  exact hs.mul (net_meas hf)

theorem heat_field_meas {T α p P δ : ℝ} {f : Gas} (hf : OnInterval T α p P f) :
    Measurable (Function.uncurry (ent δ f)) := by
  exact heat_meas.comp (measurable_const.prodMk
    ((show Measurable (fun z : ℝ × Point => energy 1 z.2.1 z.2.2)
      by unfold energy; fun_prop).prodMk hf.meas))

end
end Column.HTheorem
