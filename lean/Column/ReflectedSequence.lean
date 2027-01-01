-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.WallSamples
public import Column.RescaledWall
public import Column.TraceFlux

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape
variable {U : ℕ → History} {τ : ℕ → ℝ} {m α p q r C : ℝ} {F : Gas}

theorem shifted_paths (hf : Solution F 1 1 α p) (τ : ℕ → ℝ) :
    alongAE (fun a y z d => ∀ n, ACFlight F 1 a y z (τ n + d) ∧
      Wall F 1 1 α a y z (τ n + d)) := by
  refine alongAE.all fun n => ?_
  filter_upwards [hf.equation] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  exact (measurePreserving_add_left volume (τ n)).quasiMeasurePreserving.ae hz

private theorem eventual_ae_time {P : ℕ → ℝ → Prop} (h : ∀ᶠ n in atTop, ∀ᵐ d : ℝ, P n d) :
    ∀ᵐ d : ℝ, ∀ᶠ n in atTop, P n d := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [ae_all_iff.mpr fun n : Ici N => hN n n.property] with d hd
  exact eventually_atTop.mpr ⟨N,fun n hn => hd ⟨n,hn⟩⟩

theorem BoundedSequence.outgoing_limit (h : BoundedSequence U r C) :
    ∀ᵐ d : ℝ, d < 0 → fluxFinite (pointLimit U) d ∧ (∀ᶠ n in atTop, fluxFinite (U n) d) ∧
      ∀ w : V, Tendsto (fun n => outgoing 1 (fun v => U n d (0,v)) w)
        atTop (𝓝 (outgoing 1 (fun v => pointLimit U d (0,v)) w)) := by
  have hb (k : ℕ) := eventual_ae_time (h.incoming_bound (show 0 < (k:ℝ)+1 by positivity))
  filter_upwards [ae_all_iff.mpr hb,h.incoming] with d h₁ h₂ hd
  obtain ⟨k,hk⟩ := exists_nat_gt (-d)
  exact flux_convergence h.power h.positive.le h.meas h.toSequenceRegular.pointLimit_meas
    ((h₁ k).mono fun _ hn => hn ⟨by linarith,hd⟩) (h₂ hd)

theorem reflection_limit (hm : 0 < m) (hf : Solution F 1 1 α p) (ht : Tendsto τ atTop atTop)
    (h : BoundedSequence (rescaled F m p q τ) r C) :
    alongAE (fun a y z d => reflection α (pointLimit (rescaled F m p q τ)) a y z d) := by
  filter_upwards [shifted_paths hf τ,h.wall_values] with a ha ha' ha₀
  filter_upwards [ha ha₀,ha' ha₀] with y hy hy'
  filter_upwards [hy,hy'] with z hz hz'
  filter_upwards [hz,hz',h.outgoing_limit] with d hd hd' hflux hneg
  obtain ⟨h₁,h₂,h₃⟩ := hflux hneg
  obtain ⟨hleave,harrive⟩ := hd' hneg
  refine ⟨h₁,tendsto_nhds_unique hleave ?_⟩
  apply Tendsto.congr' _ ((harrive.const_mul (1-α)).add ((h₃ (vel a y z 0)).const_mul α))
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_gt_atTop (-d)),h₂] with n hn hn' hn''
  exact ((rescaled_reflect hm hn (by linarith) (hd n).2 hn'') hneg).2.symm

end
end Column.Ancient
