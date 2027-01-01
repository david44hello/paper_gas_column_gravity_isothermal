-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ScatteringSet
public import Column.CommonDecay
public import Column.GainWeight
public import Column.RayWindow

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Versions Rates

structure BoundedSequence (U : ℕ → History) (r C : ℝ) : Prop extends SequenceRegular U where
  cauchy : stripCauchy U
  power : 4 < r
  positive : 0 < C
  bound : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, ∀ s ∈ Ioo (-T) 0, ∀ᵐ z ∂space,
    |U n s z| ≤ C * (1+2*energy 1 z.1 z.2)^(-r/2)

variable {U : ℕ → History} {r C T : ℝ} {f F : Gas} {τ : ℕ → ℝ} {m p q α : ℝ}

theorem rescaled_bounded (hf : Global f 1 1 α p) (hu : Pointwise f 1 1 m p q)
    (hF : Solution F 1 1 α p) (he : ∀ t, 0 ≤ t → val F t =ᵐ[space] val f t)
    (ht : Tendsto τ atTop atTop) (hc : stripCauchy (rescaled f m p q τ)) :
    ∃ r C : ℝ, BoundedSequence (rescaled F m p q τ) r C := by
  obtain ⟨r,C,hr,hC,hb⟩ := common_decay hf hu
  refine ⟨r,C,rescaled_regular hF ht m q,hc.transfer he ht,hr,hC,fun T hT => ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (max 4 (2*T)))] with n hn s hs
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp hn
  have hz := rescaled_eq (m := m) (p := p) (q := q) (τ := τ) (n := n) (s := s) he
    (by linarith [hs.1])
  filter_upwards [hz,hb _ ht₁ s (by linarith [hs.1]) hs.2.le] with z hz' h
  rw [hz']
  simpa only [rescaled,Shape.weight,div_one] using h

/-- Convergence and a common dominating function with the same
threshold for all the velocities sampled in the mixed gains. -/
def controlled (F : ℕ → V → ℝ) (D : V → ℝ) (r C : ℝ) (N : ℕ) (v : V) :=
  Tendsto (fun n => F n v) atTop (𝓝 (D v)) ∧
    ∀ n ≥ N, |F n v| ≤ C * shellWeight r v

theorem BoundedSequence.samples (h : BoundedSequence U r C) (hT : 0 < T) :
    ∃ N : ℕ, alongAE (fun a y z d => ∀ᵐ s : ℝ, s ∈ Ioo 0 (2*a) → d+s ∈ Ioo (-T) 0 →
      Samples (controlled (fun n => value (U n) a d s)
        (value (pointLimit U) a d s) r C N) (vel a y z s)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.bound T hT)
  let P (t x : ℝ) := controlled (fun n v => U n t (x,v))
    (fun v => pointLimit U t (x,v)) r C N
  refine ⟨N,sample_strip (P := P) ?_ ?_⟩
  · let j : Versions.Phase → ℝ × Point := fun p => (p.1.1,p.1.2,p.2)
    have hj : Measurable j := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    have hm (n) := (h.meas n).comp hj
    have hd := h.toSequenceRegular.pointLimit_meas.comp hj
    have hc := measurableSet_tendsto_fun (l := atTop) hm hd
    have hb : MeasurableSet {p : Versions.Phase | ∀ n ≥ N,
        |U n p.1.1 (p.1.2,p.2)| ≤ C * shellWeight r p.2} := by
      simp only [ofPred_forall]
      apply MeasurableSet.iInter
      intro n
      apply MeasurableSet.iInter
      intro _
      exact measurableSet_le (continuous_abs.measurable.comp (hm n))
        (by unfold shellWeight; fun_prop)
    exact hc.inter hb
  intro t ht
  have hh := h.cauchy.slice_limit h.toSequenceRegular ht.2.le
  filter_upwards [hh,Shape.space_pos,ae_all_iff.mpr fun n : Ici N =>
    hN n n.property t ht] with z hz hx hn
  refine ⟨hz,fun i hi => (hn ⟨i,hi⟩).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ h.positive.le
  unfold shellWeight
  apply Real.rpow_le_rpow_of_nonpos (by positivity)
  · unfold energy
    linarith
  linarith [h.power]

end
end Column.Ancient
