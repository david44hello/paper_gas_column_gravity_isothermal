-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PairWeight
public import Column.Surface

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem flux_convergence {U : ℕ → History} {D : History} {r C d : ℝ}
    (hr : 4 < r) (hC : 0 ≤ C)
    (hm : ∀ n, Measurable (Function.uncurry (U n))) (hm' : Measurable (Function.uncurry D))
    (hb : ∀ᶠ n in atTop, ∀ᵐ v ∂volume.restrict {v : V | v 0 < 0},
      |U n d (0,v)| ≤ C * (1+‖v‖^2)^(-r/2))
    (hc : ∀ᵐ v ∂volume.restrict {v : V | v 0 < 0},
      Tendsto (fun n => U n d (0,v)) atTop (𝓝 (D d (0,v)))) :
    fluxFinite D d ∧ (∀ᶠ n in atTop, fluxFinite (U n) d) ∧
    ∀ w : V, Tendsto (fun n => outgoing 1 (fun v => U n d (0,v)) w)
      atTop (𝓝 (outgoing 1 (fun v => D d (0,v)) w)) := by
  let μ : Measure V := volume.restrict {v : V | v 0 < 0}
  let W : V → ℝ := fun v => C * (1+‖v‖^2)^(-r/2)
  let F : History → V → ℝ := fun u v => |v 0| * u d (0,v)
  have hW : Measurable W := by
    unfold W
    fun_prop
  have hWW : ∀ᵐ v : V, |W v| ≤ W v := by
    refine Eventually.of_forall fun v => ?_
    have hw : 0 ≤ W v := by
      unfold W
      positivity
    exact (abs_of_nonneg hw).le
  have hI : Integrable (momentOne W) μ := by
    exact (decay_moment hr hC hW hWW).1.restrict
  have hmeas (u : History) (hu : Measurable (Function.uncurry u)) :
      AEStronglyMeasurable (F u) μ := by
    have hmap : Measurable (fun v : V => (d, ((0 : ℝ), v))) := by
      fun_prop
    have hcoord : Measurable (fun v : V => |v 0|) := by
      simpa only [Real.norm_eq_abs] using uq_coord.norm
    have hslice : Measurable (fun v : V => u d (0,v)) :=
      hu.comp hmap
    exact (hcoord.mul hslice).aestronglyMeasurable
  have hmU : ∀ᶠ n in atTop, AEStronglyMeasurable (F (U n)) μ :=
    Eventually.of_forall fun n => hmeas (U n) (hm n)
  have hbound : ∀ᶠ n in atTop, ∀ᵐ v ∂μ,
      ‖F (U n) v‖ ≤ momentOne W v := by
    filter_upwards [hb] with n hn
    filter_upwards [hn] with v hv
    change ‖|v 0| * U n d (0,v)‖ ≤ (1+‖v‖) * |W v|
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    have hfirst : |v 0| ≤ 1 + ‖v‖ :=
      (uq_first v).trans (le_add_of_nonneg_left zero_le_one)
    have hu : |U n d (0,v)| ≤ W v := hv
    exact mul_le_mul hfirst (hu.trans (le_abs_self _))
      (abs_nonneg _) (by positivity)
  have hlim : ∀ᵐ v ∂μ,
      Tendsto (fun n => F (U n) v) atTop (𝓝 (F D v)) := by
    filter_upwards [hc] with v hv
    dsimp only [F]
    exact tendsto_const_nhds.mul hv
  have hDbound : ∀ᵐ v ∂μ, ‖F D v‖ ≤ momentOne W v := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
    have hall : ∀ᵐ v ∂μ, ∀ n : ℕ, N ≤ n →
        ‖F (U n) v‖ ≤ momentOne W v := by
      refine ae_all_iff.2 ?_
      intro n
      by_cases hn : N ≤ n
      · filter_upwards [hN n hn] with v hv
        exact fun _ => hv
      · exact Eventually.of_forall fun _ h => (hn h).elim
    filter_upwards [hlim, hall] with v hv hv'
    exact le_of_tendsto hv.norm (eventually_atTop.2 ⟨N, hv'⟩)
  have hD : Integrable (F D) μ :=
    hI.mono' (hmeas D hm') hDbound
  have hU : ∀ᶠ n in atTop, Integrable (F (U n)) μ := by
    filter_upwards [hbound] with n hn
    exact hI.mono' (hmeas (U n) (hm n)) hn
  have hint : Tendsto (fun n => ∫ v, F (U n) v ∂μ) atTop
      (𝓝 (∫ v, F D v ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence
      (momentOne W) hmU hbound hI hlim
  refine ⟨hD, hU, ?_⟩
  intro w
  unfold outgoing
  exact tendsto_const_nhds.mul hint

end
end Column.Ancient
