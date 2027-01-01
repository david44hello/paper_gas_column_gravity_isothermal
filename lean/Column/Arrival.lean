-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ReturnError
public import Column.Edge

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {m α p R δ T : ℝ} {k : ℕ}

theorem flux_meas (hf : Solution f 1 1 α p) (m : ℝ) : Measurable (fluxError f m) := by
  have hm : Measurable (fun z : ℝ × V => |z.2 0| * f z.1 0 z.2) :=
    Measurable.mul (by fun_prop)
      (hf.measurable.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  have h : Measurable (incoming f) := (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict {v : V | v 0 < 0})).measurable
  exact continuous_abs.measurable.comp
    (h.sub (measurable_const (a := incoming (equilibrium m 1 1) 0)))

theorem contact_meas (hf : Solution f 1 1 α p) (m : ℝ) (k : ℕ) :
    Measurable (fun z : ℝ × ℝ => contacts f m z.1 k z.2) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (ih.comp (show Measurable (fun z : ℝ × ℝ => (z.1,z.2-2*z.1)) by fun_prop)).add
      ((flux_meas hf m).comp measurable_snd)

def arrives (f : Gas) (m δ R T : ℝ) (k : ℕ) (t : ℝ) (q : Ray) :=
  1+2*shell q.1 q.2.1 q.2.2 ≤ R^2 → T ≤ t →
    |f t 0 (minus q) - equilibrium m 1 1 t 0 (minus q)| ≤
      δ + contacts f m q.1 k (t-2*q.1)

theorem arrival_meas (hf : Solution f 1 1 α p) :
    MeasurableSet {b : Ray × ℝ | arrives f m δ R T k b.2 b.1} := by
  have h : Measurable (fun b : Ray × ℝ => f b.2 0 (minus b.1)) :=
    hf.measurable.comp ((measurable_snd.prodMk measurable_const).prodMk
      (minus_meas.comp measurable_fst))
  apply MeasurableSet.imp (measurableSet_le (by unfold shell; fun_prop) measurable_const)
  apply MeasurableSet.imp (measurableSet_le measurable_const measurable_snd)
  apply measurableSet_le
  · have hM : Measurable (fun b : Ray × ℝ => equilibrium m 1 1 b.2 0 (minus b.1)) := by
      unfold equilibrium barometric energy
      fun_prop
    exact continuous_abs.measurable.comp (h.sub hM)
  · exact measurable_const.add ((contact_meas hf m k).comp (by fun_prop :
        Measurable (fun b : Ray × ℝ => (b.1.1,b.2-2*b.1.1))))

theorem arrivals (hf : Solution f 1 1 α p) (hm : 0 < m)
    (h : flightGrowth f m) (hδ : 0 < δ) (hR : 1 ≤ R) :
    ∃ (k : ℕ) (T : ℝ), ∀ᵐ t : ℝ, ∀ᵐ q ∂rays, arrives f m δ R T k t q := by
  obtain ⟨k,hk⟩ := contacts_bound hf hm h hδ
  obtain ⟨T,_,ht⟩ := hk R hR
  refine ⟨k,T,?_⟩
  have hmeas := arrival_meas (m := m) (δ := δ) (R := R) (T := T) (k := k) hf
  apply (Measure.ae_ae_comm (μ := rays) (ν := volume)
    (p := fun q t => arrives f m δ R T k t q) hmeas).mp
  apply ae_ray
  case hm =>
    simp only [ae_iff]
    exact measurableSet_eq_fun
      (measurable_measure_prodMk_left (ν := volume) hmeas.compl) measurable_const
  filter_upwards [ht] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  by_cases hE : 1+2*shell a y z ≤ R^2
  · filter_upwards [(measurePreserving_sub_right volume (2*a)).quasiMeasurePreserving.ae
      (hz hE)] with t hh _ htt
    have hu := hh (2*a) ⟨by positivity,le_rfl⟩ (by rwa [sub_add_cancel])
    rw [deviation,← equilibrium_trace one_pos m 1 a y z (t-2*a) (2*a)] at hu
    simpa only [traceVal,slice,sub_add_cancel,div_one,height,sub_self,mul_zero,zero_div,
      minus,wallSpeed,duration]
      using hu
  exact Eventually.of_forall fun _ hh => (hE hh).elim

end
end Column.WallDecay
