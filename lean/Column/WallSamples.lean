-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BoundedSequence
public import Column.Surface

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {U : ℕ → History} {r C T : ℝ}

theorem alongAE.prior {P : ℝ → ℝ → ℝ → ℝ → Prop} (h : alongAE P) :
    alongAE (fun a y z d => P a y z (d-2*a)) := by
  filter_upwards [h] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  exact (measurePreserving_sub_right volume (2*a)).quasiMeasurePreserving.ae hz

theorem landing_ae {P : ℝ → V → Prop} (hm : MeasurableSet {p : ℝ × V | P p.1 p.2})
    (h : alongAE (fun a y z d => P d (vel a y z (2*a)))) :
    ∀ᵐ d : ℝ, ∀ᵐ v ∂volume.restrict {v : V | v 0 < 0}, P d v := by
  have hs : MeasurableSet {p : Ray × ℝ | P p.2 (minus p.1)} :=
    hm.preimage (measurable_snd.prodMk (minus_meas.comp measurable_fst))
  have hw : ∀ᵐ b ∂rays, ∀ᵐ d : ℝ, P d (minus b) := by
    refine ae_ray (P := fun b => ∀ᵐ d : ℝ, P d (minus b)) ?_ ?_
    · exact h
    simp only [ae_iff]
    exact measurableSet_eq_fun
      (measurable_measure_prodMk_left (ν := volume) hs.compl) measurable_const
  filter_upwards [(Measure.ae_ae_comm (p := fun b d => P d (minus b)) hs).mp hw] with d hd
  rw [← measure_in.map_eq]
  exact (ae_map_iff measure_in.measurable.aemeasurable
    (hm.preimage ((measurable_const (a := d)).prodMk measurable_id))).mpr hd

theorem BoundedSequence.wall_values (h : BoundedSequence U r C) :
    alongAE (fun a y z d => d < 0 →
      Tendsto (fun n => U n d (0,vel a y z 0)) atTop (𝓝 (pointLimit U d (0,vel a y z 0))) ∧
      Tendsto (fun n => U n d (0,vel a y z (2*a))) atTop
        (𝓝 (pointLimit U d (0,vel a y z (2*a))))) := by
  have hl := h.cauchy.flight_limit h.toSequenceRegular
  filter_upwards [hl,hl.prior] with a ha ha' ha₀
  filter_upwards [ha ha₀,ha' ha₀] with y hy hy'
  filter_upwards [hy,hy'] with z hz hz'
  filter_upwards [hz,hz'] with d hd hd' ht
  constructor
  · simpa only [ray,value,height,zero_mul,zero_div,add_zero] using
      hd ht 0 ⟨le_rfl,by positivity⟩ (by linarith)
  simpa only [ray,value,height,sub_self,mul_zero,zero_div,sub_add_cancel] using
    hd' (by linarith) (2*a) ⟨by positivity,le_rfl⟩ (by linarith)

theorem BoundedSequence.incoming (h : BoundedSequence U r C) :
    ∀ᵐ d : ℝ, d < 0 → ∀ᵐ v ∂volume.restrict {v : V | v 0 < 0},
      Tendsto (fun n => U n d (0,v)) atTop (𝓝 (pointLimit U d (0,v))) := by
  let P (d : ℝ) (v : V) := d < 0 →
    Tendsto (fun n => U n d (0,v)) atTop (𝓝 (pointLimit U d (0,v)))
  have hm : MeasurableSet {p : ℝ × V | P p.1 p.2} := by
    have hj : Measurable (fun p : ℝ × V => (p.1,(0:ℝ),p.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    exact (measurableSet_lt measurable_fst measurable_const).imp
      (measurableSet_tendsto_fun (l := atTop) (fun n => (h.meas n).comp hj)
        (h.toSequenceRegular.pointLimit_meas.comp hj))
  have hw : alongAE (fun a y z d => P d (vel a y z (2*a))) := by
    filter_upwards [h.wall_values] with a ha ha'
    filter_upwards [ha ha'] with y hy
    filter_upwards [hy] with z hz
    filter_upwards [hz] with d hd ht
    exact (hd ht).2
  filter_upwards [landing_ae hm hw] with d hd ht
  exact hd.mono fun _ hv => hv ht

theorem BoundedSequence.incoming_bound (h : BoundedSequence U r C) (hT : 0 < T) :
    ∀ᶠ n in atTop, ∀ᵐ d : ℝ, d ∈ Ioo (-T) 0 → ∀ᵐ v ∂volume.restrict {v : V | v 0 < 0},
      |U n d (0,v)| ≤ C * (1+‖v‖^2)^(-r/2) := by
  filter_upwards [h.flights T,h.bound T hT] with n hreg hb
  let P (d : ℝ) (v : V) := d ∈ Ioo (-T) 0 → |U n d (0,v)| ≤ C * (1+‖v‖^2)^(-r/2)
  have hm : MeasurableSet {p : ℝ × V | P p.1 p.2} := by
    have hj : Measurable (fun p : ℝ × V => (p.1,(0:ℝ),p.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    exact (measurable_fst measurableSet_Ioo).imp
      (measurableSet_le (continuous_abs.measurable.comp ((h.meas n).comp hj)) (by fun_prop))
  have hh := window_decay hT (h.meas n) hreg hb
  have hw : alongAE (fun a y z d => P d (vel a y z (2*a))) := by
    filter_upwards [alongAE.prior hh] with a ha ha'
    filter_upwards [ha ha'] with y hy
    filter_upwards [hy] with z hz
    filter_upwards [hz] with d hd ht
    have ht₁ := ht.1
    have ht₂ := ht.2
    have h₁ := hd (by linarith) (by linarith) (2*a) ⟨by positivity,le_rfl⟩
      ⟨by linarith,by linarith⟩
    have he : ‖vel a y z (2*a)‖^2 = 2*shell a y z := minus_norm (a,y,z)
    simpa only [P,he,ray,value,height,sub_self,mul_zero,zero_div,sub_add_cancel] using h₁
  filter_upwards [landing_ae hm hw] with d hd ht
  exact hd.mono fun _ hv => hv ht

end
end Column.Ancient
