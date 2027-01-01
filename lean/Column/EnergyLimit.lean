-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.WeightedLimit
public import Column.ThermalEnergy
public import Column.Concentration

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {g m θ e₀ : ℝ} {w : V} {f : Gas} {u v : State} {t : ℕ → ℝ}

theorem amount_le (hg : 0 < g) (hv : Measurable v)
    (hb : ∀ᵐ z ∂space, 0 ≤ v z) :
    amount g u ≤ amount g v + weighted g u v := by
  have hm : Measurable (fun z => ENNReal.ofReal (E g z*v z)) :=
    ENNReal.measurable_ofReal.comp ((E_meas g).mul hv)
  unfold amount weighted
  rw [← lintegral_add_left hm]
  apply lintegral_mono_ae
  filter_upwards [positive hg,hb] with z hz hvz
  rw [← ENNReal.ofReal_add (mul_nonneg hz hvz) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [abs_nonneg (u z-v z),mul_le_mul_of_nonneg_left (le_abs_self (u z-v z)) hz]

theorem reverse_weight (g : ℝ) (u v : State) : weighted g v u = weighted g u v := by
  exact lintegral_congr (fun z => by rw [abs_sub_comm])

theorem conserve_limit (h : Data f g m e₀) (hg : 0 < g)
    (hv : Measurable v) (hb : ∀ᵐ z ∂space, 0 ≤ v z) (ht : Tendsto t atTop atTop)
    (hw : Tendsto (fun n => weighted g (val f (t n)) v) atTop (𝓝 0)) :
    amount g v = ENNReal.ofReal e₀ := by
  have hev := ht.eventually (eventually_ge_atTop 0)
  apply le_antisymm
  · have hl : Tendsto (fun n => ENNReal.ofReal e₀ + weighted g (val f (t n)) v)
        atTop (𝓝 (ENNReal.ofReal e₀)) := by simpa using hw.const_add (ENNReal.ofReal e₀)
    apply ge_of_tendsto hl
    filter_upwards [hev] with n hn
    rw [← h.conserved _ hn, ← reverse_weight]
    exact amount_le hg (h.measurable _ hn) (h.nonneg _ hn)
  have hl : Tendsto (fun n => amount g v + weighted g (val f (t n)) v)
      atTop (𝓝 (amount g v)) := by simpa using hw.const_add (amount g v)
  apply ge_of_tendsto hl
  filter_upwards [hev] with n hn
  rw [← h.conserved _ hn]
  exact amount_le hg hv hb

theorem select_temp (h : Data f g m e₀) (hg : 0 < g) (hm : 0 < m)
    (hM : ∀ s : ℝ, 0 < s → mass (cloud m g s 0) = ENNReal.ofReal m)
    (hf : tight f g) (hθ : 0 < θ) (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun n => discrepancy (val f (t n)) (cloud m g θ w)) atTop (𝓝 0)) :
    e₀ = m*(‖w‖^2/2+5/2*θ) ∧
    Tendsto (fun n => weighted g (val f (t n)) (cloud m g θ w)) atTop (𝓝 0) := by
  have he := drift_moment hg hθ hm (hM θ hθ) (zero_drift hg hθ hm hM) w
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he.le
  have hv := cloud_meas m g θ w
  have hb := Eventually.of_forall (f := ae space) (cloud_nonneg hg hθ hm w)
  have hw := upgrade hg hf h.measurable h.nonneg hv hb hfin ht hd
  have he' := he.symm.trans (conserve_limit h hg hv hb ht hw)
  have hp : 0 < m*(‖w‖^2/2+5/2*θ) := by positivity
  have he₀ := ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hp).trans_eq he')
  refine ⟨?_,hw⟩
  simpa only [ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal he₀.le] using
    congrArg ENNReal.toReal he'.symm

theorem full_limit (h : Data f g m e₀) (hg : 0 < g) (hm : 0 < m)
    (hM : ∀ s : ℝ, 0 < s → mass (cloud m g s 0) = ENNReal.ofReal m)
    (hf : tight f g) (hl : reachesFamily f m g w) :
    ∃ θ : ℝ, 0 < θ ∧ e₀ = m*(‖w‖^2/2+5/2*θ) ∧
      Tendsto (fun t => weighted g (val f t) (cloud m g θ w)) atTop (𝓝 0) := by
  obtain ⟨ι,θ,hι,hθ,hd⟩ := hl (fun n => n) tendsto_natCast_atTop_atTop
  have hc := select_temp h hg hm hM hf hθ
    (tendsto_natCast_atTop_atTop.comp hι.tendsto_atTop) hd
  refine ⟨θ,hθ,hc.1,ENNReal.tendsto_nhds_zero.mpr ?_⟩
  intro ε hε
  by_contra hbad
  have hfreq : ∃ᶠ t : ℝ in atTop, ε < weighted g (val f t) (cloud m g θ w) := by
    simpa [frequently_atTop] using hbad
  choose s hs hfar using fun n : ℕ => frequently_atTop.mp hfreq (n:ℝ)
  have hs' : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_natCast_atTop_atTop
  obtain ⟨j,τ,hj,hτ,hclose⟩ := hl s hs'
  obtain ⟨henergy,hw⟩ := select_temp h hg hm hM hf hτ (hs'.comp hj.tendsto_atTop) hclose
  have hsame := mul_left_cancel₀ hm.ne' (henergy.symm.trans hc.1)
  have hθ' : τ = θ := by linarith
  subst τ
  obtain ⟨n,hn⟩ := (ENNReal.tendsto_nhds_zero.mp hw ε hε).exists
  exact (hfar (j n)).not_ge hn

end
end Column.Isolated
