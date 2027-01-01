-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ClosedCauchy

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Metric Versions

variable {U : ℕ → History} {s K ε : ℝ}

theorem stripCauchy.slice_pairs (h : stripCauchy U) (hr : SequenceRegular U)
    (hs : s ≤ 0) (hK : 0 < K) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᵐ z ∂space, energy 1 z.1 z.2 ≤ K →
      ∀ i ≥ N, ∀ j ≥ N, |U i s z - U j s z| ≤ ε := by
  obtain ⟨N,hN⟩ := h.pairs hr (show 0 < 1-s by linarith) hK hε
  have htail (i j : Ici N) : ∀ᵐ z ∂space, energy 1 z.1 z.2 ≤ K →
      |U i s z - U j s z| ≤ ε := by
    obtain ⟨hm,hc,hb⟩ := hN i i.property j j.property
    exact closed_slice hm hc hb (by linarith) hs
  refine ⟨N,?_⟩
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (htail i)] with z hz he i hi j hj
  exact hz ⟨i,hi⟩ ⟨j,hj⟩ he

theorem stripCauchy.slice_limit (h : stripCauchy U) (hr : SequenceRegular U)
    (hs : s ≤ 0) : ∀ᵐ z ∂space,
      Tendsto (fun n => U n s z) atTop (𝓝 (pointLimit U s z)) := by
  have hh (R k : ℕ) := h.slice_pairs hr hs (show 0 < (R:ℝ)+1 by positivity)
    (show 0 < 1/((k:ℝ)+1) by positivity)
  choose N hN using hh
  filter_upwards [ae_all_iff.mpr fun R => ae_all_iff.mpr (hN R)] with z hz
  obtain ⟨R,hR⟩ := exists_nat_gt (energy 1 z.1 z.2)
  apply pointLimit_of_cauchy
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  refine ⟨N R k,fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  exact (hz R k (by linarith) i hi j hj).trans_lt hk

theorem stripCauchy.uniform_slice (h : stripCauchy U) (hr : SequenceRegular U)
    (hs : s ≤ 0) : onCompacts atTop (fun n => U n s) (pointLimit U s) := by
  intro R ε hε
  obtain ⟨N,hN⟩ := h.slice_pairs hr hs (show 0 < ((R:ℝ)+1)^2 by positivity) hε
  filter_upwards [eventually_ge_atTop N] with i hi
  filter_upwards [h.slice_limit hr hs,hN] with z hz hz' hzR
  exact le_of_tendsto ((tendsto_const_nhds.sub hz).abs)
    ((eventually_ge_atTop N).mono fun j hj => hz' (energy_on_ball R z hzR) i hi j hj)

theorem stripCauchy.tracks_original {f F : Gas} {m p q α : ℝ} {τ : ℕ → ℝ}
    (h : stripCauchy (rescaled F m p q τ)) (hf : Solution F 1 1 α p)
    (he : ∀ t, 0 ≤ t → val F t =ᵐ[space] val f t) (ht : Tendsto τ atTop atTop) :
    tracks (errorAt f m 1 1) p q τ (pointLimit (rescaled F m p q τ)) := by
  intro s hs R ε hε
  filter_upwards [h.uniform_slice (rescaled_regular hf ht m q) hs R ε hε,
    ht.eventually (eventually_ge_atTop (-s))] with n hn ht'
  have hz := rescaled_eq (m := m) (p := p) (q := q) (τ := τ) (n := n) (s := s)
    he (by linarith)
  filter_upwards [hn,hz] with z h₁ h₂ hzR
  simpa only [← show rescaled F m p q τ n s z =
    errorAt f m 1 1 (τ n+s) z / massScale p q (τ n) from h₂] using h₁ hzR

end
end Column.Ancient
