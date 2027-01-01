-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorIdentify

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {m M H : ℝ} {f : Gas} {w : V}

theorem in_range (h : MirrorBounds f m M H w) (hm : 0 < m) (hM : 0 ≤ M)
    (hh : 0 ≤ H) (hw : w 0 = 0) (hp : increments f) (hc : localWindows f)
    {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    ∃ (j : ℕ → ℕ) (θ : ℝ), StrictMono j ∧ θ ∈ Icc (minimumTemp m H) (maximumTemp m M) ∧
      Tendsto (fun n => discrepancy (val f (T (j n))) (cloud m 1 θ w)) atTop (𝓝 0) := by
  obtain ⟨j,θ,u,hj,hθ,hu,hd⟩ := mirror_subsequence h hm hp hc ht
  obtain ⟨hs,hrel⟩ := inherited h hm hM hθ (ht.comp hj.tendsto_atTop) hd
  have hE := energy_formula (g := 1) one_pos hm hθ
  obtain ⟨heq,hhi⟩ := drift_and_upper hm hθ hM hw hu hE hrel
  have he : amount 1 (cloud m 1 θ 0) = ENNReal.ofReal (m*(5/2*θ)) := by simpa using hE 0
  have hlo := lower_temp hm hθ hh (cloud_mass_zero one_pos hm hθ) he hs
  exact ⟨j,θ,hj,⟨hlo,hhi⟩,heq ▸ hd⟩

/-- Theorem 8.5. The temperature interval depends only on the three
bounds. The second conclusion records the subsequences used in 9.17. -/
theorem family_limit (hm : 0 < m) (hM : 0 ≤ M) (hh : 0 ≤ H) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
      ∀ (f : Gas) (w : V), w 0 = 0 → MirrorBounds f m M H w →
      increments f → localWindows f →
        Tendsto (fun t => ⨅ θ ∈ Icc lo hi, discrepancy (val f t) (cloud m 1 θ w))
          atTop (𝓝 0) ∧ reachesFamily f m 1 w := by
  have hlo := minimum_pos hm H
  refine ⟨minimumTemp m H,maximumTemp m M,hlo,minimum_lt hm hM H,?_⟩
  intro f w hw h hp hc
  constructor
  · apply ENNReal.tendsto_atTop_zero.mpr
    intro ε hε
    by_contra hbad
    push Not at hbad
    choose t ht hfar using fun n : ℕ => hbad (n:ℝ)
    have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    obtain ⟨j,θ,_,hθ,hd⟩ := in_range h hm hM hh hw hp hc ht'
    obtain ⟨n,hn⟩ := (ENNReal.tendsto_nhds_zero.mp hd ε hε).exists
    exact (hfar (j n)).not_ge ((iInf₂_le θ hθ).trans hn)
  intro t ht
  obtain ⟨j,θ,hj,hθ,hd⟩ := in_range h hm hM hh hw hp hc ht
  exact ⟨j,θ,hj,hlo.trans_le hθ.1,hd⟩

/-- The weighted limit in unit gravity using free transport compactness
in place of convergence to a specified family. -/
theorem identified_limit {e₀ : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hh : 0 ≤ H)
    (hw : w 0 = 0) (h : MirrorBounds f m M H w) (hp : increments f)
    (hc : localWindows f) (hcont : continuousMass f)
    (he : ∀ t : ℝ, 0 ≤ t → amount 1 (val f t) = ENNReal.ofReal e₀)
    (hb : propagation f 1) :
    ∃ θ : ℝ, 0 < θ ∧ e₀ = m*(‖w‖^2/2+5/2*θ) ∧
      Tendsto (fun t => weighted 1 (val f t) (cloud m 1 θ w)) atTop (𝓝 0) := by
  obtain ⟨_,_,_,_,hf⟩ := family_limit hm hM hh
  have hd : Data f 1 m e₀ :=
    ⟨fun t _ => gas_slice h t,fun t _ => Eventually.of_forall fun z => h.gas.nonneg t z.1 z.2,
      h.mass_eq,he,⟨H+1,by positivity,fun t ht => (h.entropy t ht).trans
        (ENNReal.ofReal_le_ofReal (by linarith))⟩,hcont⟩
  exact isolated_limit one_pos hm w hd hb (hf f w hw h hp hc).2

end
end Column.Isolated
