-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Inherit

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def belowEnergy (g R : ℝ) (u : State) (z : Point) :=
  if R ≤ 1+E g z then (0:ℝ≥0∞) else ENNReal.ofReal (E g z * u z)

variable {g R T ε e₀ : ℝ} {f : Gas} {u : State}

theorem belowEnergy_meas (g R : ℝ) (hu : Measurable u) :
    Measurable (belowEnergy g R u) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_const.add (E_meas g)))
    measurable_const ((E_meas g).mul hu).ennreal_ofReal

theorem below_and_above (g R : ℝ) (hu : Measurable u) :
    (∫⁻ z, belowEnergy g R u z ∂space) + tail g R u = amount g u := by
  rw [tail,← lintegral_add_left (belowEnergy_meas g R hu)]
  apply lintegral_congr
  intro z
  unfold belowEnergy
  split <;> simp

theorem tail_obstruction {v : ℕ → State} {r : ℕ → ℝ}
    (hε : 0 < ε) (hv : ∀ n, Measurable (v n))
    (he : ∀ n, amount g (v n) = ENNReal.ofReal e₀) (hu : amount g u = ENNReal.ofReal e₀)
    (hr : Tendsto r atTop atTop) (h : ∀ᵐ z ∂space, Tendsto (fun n => v n z) atTop (𝓝 (u z)))
    (hb : ∀ n, ENNReal.ofReal ε < tail g (r n) (v n)) : False := by
  have hsplit (n : ℕ) := (below_and_above g (r n) (hv n)).trans (he n)
  have he₀ : 0 < ENNReal.ofReal e₀ :=
    (ENNReal.ofReal_pos.mpr hε).trans ((hb 0).trans_le
      ((le_add_of_nonneg_left zero_le).trans_eq (hsplit 0)))
  have hbound (n : ℕ) :
      (∫⁻ z, belowEnergy g (r n) (v n) z ∂space) ≤ ENNReal.ofReal e₀ - ENNReal.ofReal ε :=
    ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
      ((add_le_add le_rfl (hb n).le).trans_eq (hsplit n))
  have hlim : ∀ᵐ z ∂space, Tendsto (fun n => belowEnergy g (r n) (v n) z)
      atTop (𝓝 (ENNReal.ofReal (E g z * u z))) := by
    filter_upwards [h] with z hz
    apply (ENNReal.tendsto_ofReal (hz.const_mul (E g z))).congr'
    filter_upwards [hr.eventually (eventually_gt_atTop (1+E g z))] with n hn
    simp only [belowEnergy,ite_eq_right hn.not_ge]
  have hl : amount g u ≤ ENNReal.ofReal e₀ - ENNReal.ofReal ε :=
    inherit_integral (F := fun n => belowEnergy g (r n) (v n))
      (fun n => belowEnergy_meas _ _ (hv n)) hlim (Eventually.of_forall hbound)
  rw [hu] at hl
  exact (ENNReal.sub_lt_self ENNReal.ofReal_ne_top he₀.ne'
    (ENNReal.ofReal_pos.mpr hε).ne').not_ge hl

/-- No higher moment is needed for this bounded-time conclusion. A
sequence of escaping tails would lose energy at a limit point in time. -/
theorem compact_tail_general (hm : ∀ t : ℝ, 0 ≤ t → Measurable (val f t))
    (he : ∀ t : ℝ, 0 ≤ t → amount g (val f t) = ENNReal.ofReal e₀)
    (hc : continuousMass f) (T : ℝ) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc (0:ℝ) T, tail g R (val f t) ≤ ENNReal.ofReal ε := by
  suffices h : ∃ n : ℕ, ∀ t ∈ Icc (0:ℝ) T, tail g n (val f t) ≤ ENNReal.ofReal ε by
    obtain ⟨n,hn⟩ := h
    filter_upwards [eventually_ge_atTop (n:ℝ)] with R hR t ht
    exact (tail_smaller hR g _).trans (hn t ht)
  by_contra! h
  choose t ht hb using h
  obtain ⟨s,hs,j,hj,hs'⟩ := isCompact_Icc.tendsto_subseq ht
  have hlim := (hc s hs.1).comp (tendsto_nhdsWithin_iff.mpr
    ⟨hs',Eventually.of_forall fun n => (ht (j n)).1⟩)
  obtain ⟨k,hk,hconv⟩ := ae_subseq (u := fun i => val f (t (j i)))
    (fun i => hm _ (ht _).1) (hm s hs.1) hlim
  exact tail_obstruction (r := fun n => (j (k n):ℝ)) (v := fun n => val f (t (j (k n))))
    hε (fun n => hm _ (ht _).1) (fun n => he _ (ht _).1) (he s hs.1)
    (tendsto_natCast_atTop_atTop.comp (hj.tendsto_atTop.comp hk.tendsto_atTop)) hconv
    (fun n => hb _)

/-- Energy tails on a compact time interval for a nonnegative gas with
finite mass, conserved nonnegative energy and positive gravity. -/
theorem compact_tail (_hg : 0 < g) (_he₀ : 0 ≤ e₀)
    (_hn : ∀ t : ℝ, 0 ≤ t → ∀ᵐ z ∂space, 0 ≤ val f t z)
    (_hf : ∀ t : ℝ, 0 ≤ t → mass (val f t) < ⊤)
    (hm : ∀ t : ℝ, 0 ≤ t → Measurable (val f t))
    (he : ∀ t : ℝ, 0 ≤ t → amount g (val f t) = ENNReal.ofReal e₀)
    (hc : continuousMass f) (T : ℝ) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc (0:ℝ) T, tail g R (val f t) ≤ ENNReal.ofReal ε := by
  exact compact_tail_general hm he hc T hε

theorem short_tail {m : ℝ} (h : Data f g m e₀) {T ε : ℝ} (_ht : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc (0:ℝ) T, tail g R (val f t) ≤ ENNReal.ofReal ε :=
  compact_tail_general h.measurable h.conserved h.continuous T hε

end
end Column.Isolated
