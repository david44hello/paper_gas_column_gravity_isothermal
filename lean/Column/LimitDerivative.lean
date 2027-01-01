-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem
public import Column.Equilibrium

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem ac_increment {l r t : ℝ} (hl : l ≤ r) (ht : t ∈ Icc l r)
    {f g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f l r)
    (hd : ∀ᵐ s : ℝ, s ∈ Icc l r → HasDerivAt f (g s) s) :
    AEStronglyMeasurable g (volume.restrict (Ioc l t)) ∧
      (∫ s in Ioc l t, g s) = f t - f l := by
  have hsub : uIcc l t ⊆ uIcc l r := by
    rw [uIcc_of_le ht.1, uIcc_of_le hl]
    exact Icc_subset_Icc le_rfl ht.2
  have hac : AbsolutelyContinuousOnInterval f l t :=
    hf.mono hsub
  have hi : IntervalIntegrable (deriv f) volume l t :=
    hac.intervalIntegrable_deriv
  have heq : deriv f =ᵐ[volume.restrict (Ioc l t)] g := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [hd] with s hs hst
    exact (hs ⟨hst.1.le, hst.2.trans ht.2⟩).deriv
  refine ⟨hi.1.aestronglyMeasurable.congr heq, ?_⟩
  calc
    (∫ s in Ioc l t, g s) = ∫ s in Ioc l t, deriv f s :=
      integral_congr_ae heq.symm
    _ = ∫ s in l..t, deriv f s :=
      (intervalIntegral.integral_of_le ht.1).symm
    _ = f t - f l := hac.integral_deriv_eq_sub

private theorem dominated_increment {l t B : ℝ}
    {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioc l t)))
    (hb : ∀ n, ∀ᵐ s ∂volume.restrict (Ioc l t), ‖g n s‖ ≤ B)
    (hg : ∀ᵐ s ∂volume.restrict (Ioc l t),
      Tendsto (fun n => g n s) atTop (𝓝 (G s))) :
    IntegrableOn G (Ioc l t) ∧
      Tendsto (fun n => ∫ s in Ioc l t, g n s) atTop
        (𝓝 (∫ s in Ioc l t, G s)) := by
  have hB : Integrable (fun _ : ℝ => B) (volume.restrict (Ioc l t)) :=
    (show IntervalIntegrable (fun _ : ℝ => B) volume l t from
      intervalIntegrable_const).1
  have hmeas : AEStronglyMeasurable G (volume.restrict (Ioc l t)) := by
    exact aestronglyMeasurable_of_tendsto_ae atTop hm hg
  have hall : ∀ᵐ s ∂volume.restrict (Ioc l t), ∀ n, ‖g n s‖ ≤ B :=
    ae_all_iff.mpr hb
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc l t), ‖G s‖ ≤ B := by
    filter_upwards [hg, hall] with s hs hbs
    exact le_of_tendsto hs.norm (Eventually.of_forall hbs)
  refine ⟨hB.mono' hmeas hlim, ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ => B) hm hB hb hg

private theorem primitive_on_closed_interval {l r : ℝ} (hl : l ≤ r)
    {F G : ℝ → ℝ}
    (hi : ∀ t ∈ Icc l r, IntervalIntegrable G volume l t)
    (he : ∀ t ∈ Icc l r, (∫ s in l..t, G s) = F t - F l) :
    AbsolutelyContinuousOnInterval F l r ∧
      ∀ᵐ s : ℝ, s ∈ Icc l r → HasDerivAt F (G s) s := by
  have hG := hi r ⟨hl, le_rfl⟩
  let P : ℝ → ℝ := fun t => ∫ s in l..t, G s
  have hp : AbsolutelyContinuousOnInterval P l r :=
    hG.absolutelyContinuousOnInterval_intervalIntegral (c := l) (by simp)
  have hd : ∀ᵐ s : ℝ, s ∈ uIcc l r → HasDerivAt P (G s) s := by
    filter_upwards [hG.ae_hasDerivAt_integral] with s hs hmem
    exact hs hmem l (by simp)
  have heq : EqOn (fun t => P t + F l) F (uIcc l r) := by
    rw [uIcc_of_le hl]
    intro t ht
    change (∫ s in l..t, G s) + F l = F t
    rw [he t ht, sub_add_cancel]
  constructor
  · have hadd : AbsolutelyContinuousOnInterval (fun t => P t + F l) l r :=
      hp.add contDiffOn_const.absolutelyContinuousOnInterval
    exact hadd.congr heq
  · rw [uIcc_of_le hl] at hd heq
    have hne (a : ℝ) : ∀ᵐ s : ℝ, s ≠ a := by
      simp [ae_iff]
    filter_upwards [hd, hne l, hne r] with s hs hsl hsr hmem
    have hn : Icc l r ∈ 𝓝 s :=
      Icc_mem_nhds (lt_of_le_of_ne hmem.1 hsl.symm)
        (lt_of_le_of_ne hmem.2 hsr)
    have hlocal : F =ᶠ[𝓝 s] (fun t => P t + F l) := by
      filter_upwards [hn] with t ht
      exact (heq ht).symm
    exact ((hs hmem).add_const (F l)).congr_of_eventuallyEq hlocal

theorem closed_derivative {l r B : ℝ} (hl : l ≤ r)
    {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ}
    (hf : ∀ᶠ n in atTop, AbsolutelyContinuousOnInterval (f n) l r ∧
      ∀ᵐ s : ℝ, s ∈ Icc l r → HasDerivAt (f n) (g n s) s)
    (hc : ∀ s ∈ Icc l r, Tendsto (fun n => f n s) atTop (𝓝 (F s)))
    (hg : ∀ᵐ s : ℝ, s ∈ Icc l r → Tendsto (fun n => g n s) atTop (𝓝 (G s)))
    (hb : ∀ᶠ n in atTop, ∀ᵐ s : ℝ, s ∈ Icc l r → |g n s| ≤ B) :
    AbsolutelyContinuousOnInterval F l r ∧
      ∀ᵐ s : ℝ, s ∈ Icc l r → HasDerivAt F (G s) s := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.and hb)
  have htail (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hn.trans (Nat.le_add_right _ _)
  have hstep (t : ℝ) (ht : t ∈ Icc l r) :
      IntervalIntegrable G volume l t ∧
        (∫ s in l..t, G s) = F t - F l := by
    have hdata (n : ℕ) :=
      ac_increment hl ht (htail n).1.1 (htail n).1.2
    have hm : ∀ n : ℕ,
        AEStronglyMeasurable (g (n + N)) (volume.restrict (Ioc l t)) :=
      fun n => (hdata n).1
    have hbound : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioc l t),
        ‖g (n + N) s‖ ≤ B := by
      intro n
      refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
      filter_upwards [(htail n).2] with s hs hst
      rw [Real.norm_eq_abs]
      exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
    have hconv : ∀ᵐ s ∂volume.restrict (Ioc l t),
        Tendsto (fun n : ℕ => g (n + N) s) atTop (𝓝 (G s)) := by
      refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
      filter_upwards [hg] with s hs hst
      exact (hs ⟨hst.1.le, hst.2.trans ht.2⟩).comp hshift
    obtain ⟨hint, hlim⟩ := dominated_increment
      (g := fun n => g (n + N)) (G := G) hm hbound hconv
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 hint, ?_⟩
    have hinc : Tendsto (fun n : ℕ => f (n + N) t - f (n + N) l)
        atTop (𝓝 (∫ s in Ioc l t, G s)) :=
      hlim.congr' (Eventually.of_forall fun n => (hdata n).2)
    have hval : Tendsto (fun n : ℕ => f (n + N) t - f (n + N) l)
        atTop (𝓝 (F t - F l)) :=
      ((hc t ht).sub (hc l ⟨le_rfl, hl⟩)).comp hshift
    rw [intervalIntegral.integral_of_le ht.1]
    exact tendsto_nhds_unique hinc hval
  exact primitive_on_closed_interval hl
    (fun t ht => (hstep t ht).1)
    (fun t ht => (hstep t ht).2)

end
end Column.Ancient
