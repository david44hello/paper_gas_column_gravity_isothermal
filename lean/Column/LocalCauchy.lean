-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.OpenPassage
public import Column.LocalEverywhere

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Metric Versions

/-- Pointwise representative of the limit on the entire domain.
Values off the good trajectories do not enter the flight identity. -/
def pointLimit (U : ℕ → History) : History :=
  fun t z => limsup (fun n => U n t z) atTop

structure SequenceRegular (U : ℕ → History) : Prop where
  meas : ∀ n, Measurable (Function.uncurry (U n))
  flights : ∀ T : ℝ, ∀ᶠ n in atTop, regularFlights (U n) T

variable {U : ℕ → History} {f F : Gas} {τ : ℕ → ℝ} {m p q α T : ℝ}

theorem SequenceRegular.pointLimit_meas (hr : SequenceRegular U) :
    Measurable (Function.uncurry (pointLimit U)) :=
  Measurable.limsup (f := fun n => Function.uncurry (U n)) hr.meas

theorem regularFlights.sub {u v : History}
    (hu : regularFlights u T) (hv : regularFlights v T) :
    regularFlights (u-v) T := by
  filter_upwards [hu,hv] with a ha ha' h
  filter_upwards [ha h,ha' h] with y hy hy'
  filter_upwards [hy,hy'] with z hz hz'
  filter_upwards [hz,hz'] with d hd hd' l r hl hlr hr h₁ h₂
  exact (hd l r hl hlr hr h₁ h₂).sub (hd' l r hl hlr hr h₁ h₂)

theorem rescaled_regular (hf : Solution F 1 1 α p) (ht : Tendsto τ atTop atTop)
    (m q : ℝ) : SequenceRegular (rescaled F m p q τ) := by
  constructor
  · intro n
    have ha : Measurable (fun z : ℝ × Point => F (τ n+z.1) z.2.1 z.2.2) :=
      hf.measurable.comp (((measurable_const.add measurable_fst).prodMk measurable_snd.fst).prodMk
        measurable_snd.snd)
    exact (ha.sub ((cloud_meas m 1 1 0).comp measurable_snd)).div_const _
  intro T
  filter_upwards [ht.eventually (eventually_ge_atTop T)] with n hn
  filter_upwards [hf.equation] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [(measurePreserving_add_left volume (τ n)).quasiMeasurePreserving.ae hz]
    with d hd l r hl hlr hr h₁ _
  have hc := (hd.1 l r hl hlr hr (by linarith)).1.continuousOn
  rw [uIcc_of_le hlr] at hc
  have he : ray (rescaled F m p q τ n) a y z d = fun s =>
      (traceVal F 1 a y z (τ n+d) s - barometric m 1 1 (shell a y z)) / massScale p q (τ n) := by
    funext s
    simp only [ray,rescaled,value,errorAt,cloud,sub_zero,traceVal,slice,div_one,
      energy_flight zero_lt_one,add_assoc]
  rw [he]
  exact (hc.sub continuousOn_const).div_const _

theorem rescaled_eq (he : ∀ t, 0 ≤ t → val F t =ᵐ[space] val f t)
    {s : ℝ} {n : ℕ} (ht : 0 ≤ τ n+s) :
    rescaled F m p q τ n s =ᵐ[space] rescaled f m p q τ n s := by
  filter_upwards [he _ ht] with z hz
  unfold val at hz
  simp only [rescaled,errorAt,hz]

theorem stripCauchy.transfer (h : stripCauchy (rescaled f m p q τ))
    (he : ∀ t, 0 ≤ t → val F t =ᵐ[space] val f t) (ht : Tendsto τ atTop atTop) :
    stripCauchy (rescaled F m p q τ) := by
  intro T K ε hT hK hε
  obtain ⟨N,hN⟩ := h T K ε hT hK hε
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop T))
  refine ⟨max N J,fun i hi j hj => ?_⟩
  obtain ⟨hi,hi'⟩ := max_le_iff.mp hi
  obtain ⟨hj,hj'⟩ := max_le_iff.mp hj
  filter_upwards [hN i hi j hj] with s hs hs'
  have h₁ := rescaled_eq (m := m) (p := p) (q := q) (τ := τ) (n := i) (s := s) he
    (by linarith [hs'.1,hJ i hi'])
  have h₂ := rescaled_eq (m := m) (p := p) (q := q) (τ := τ) (n := j) (s := s) he
    (by linarith [hs'.1,hJ j hj'])
  filter_upwards [hs hs',h₁,h₂] with z hz hz₁ hz₂
  rwa [hz₁,hz₂]

/-- A sufficiently late pair has a common open strip estimate and
continuous traces on every shorter closed segment. -/
theorem stripCauchy.pairs (h : stripCauchy U) (hr : SequenceRegular U)
    {T K ε : ℝ} (hT : 0 < T) (hK : 0 < K) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, Measurable (Function.uncurry (U i-U j)) ∧
      regularFlights (U i-U j) T ∧ openBound (U i-U j) T K ε := by
  obtain ⟨N,hN⟩ := h T K ε hT hK hε
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hr.flights T)
  refine ⟨max N J,fun i hi j hj => ?_⟩
  obtain ⟨hi,hi'⟩ := max_le_iff.mp hi
  obtain ⟨hj,hj'⟩ := max_le_iff.mp hj
  have hm : Measurable (Function.uncurry (U i-U j)) := (hr.meas i).sub (hr.meas j)
  exact ⟨hm,(hJ i hi').sub (hJ j hj'),strip hm (hN i hi j hj)⟩

end
end Column.Ancient
