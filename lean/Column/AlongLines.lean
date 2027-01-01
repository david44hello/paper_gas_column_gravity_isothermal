-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Transport
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
namespace Column.Falling
open MeasureTheory Filter Set Real
open scoped ENNReal Topology ContDiff
noncomputable section

private lemma along_shear_eq (η : Event → ℝ) (q : Label) (t : ℝ) :
    along η (shear (t,q)) = deriv (fun s : ℝ => η (shear (s,q))) t := by
  have heq :
      (fun s : ℝ => η (s, q.1 + t * q.2 0 + (s-t) * q.2 0, q.2)) =
      (fun s : ℝ => η (s, q.1 + s * q.2 0, q.2)) := by
    funext s
    rw [show q.1 + t * q.2 0 + (s-t) * q.2 0 = q.1 + s * q.2 0 by ring]
  exact congrArg (fun g : ℝ → ℝ => deriv g t) heq

private lemma shear_line_smooth (q : Label) :
    ContDiff ℝ ∞ (fun s : ℝ => shear (s,q)) := by
  change ContDiff ℝ ∞ (fun s : ℝ => (s, q.1 + s * q.2 0, q.2))
  fun_prop

private lemma shear_test_zero {η : Event → ℝ} (hs : tsupport η ⊆ region)
    (q : Label) (t : ℝ) (ht : ¬ active t q) :
    η (shear (t,q)) = 0 ∧ deriv (fun s : ℝ => η (shear (s,q))) t = 0 := by
  have hnt : shear (t,q) ∉ tsupport η := fun hp => ht (hs hp)
  have hclosed : IsClosed (tsupport η) := isClosed_closure
  have hn : (fun s : ℝ => shear (s,q)) ⁻¹' (tsupport η)ᶜ ∈ 𝓝 t :=
    (hclosed.isOpen_compl.preimage (shear_line_smooth q).continuous).mem_nhds hnt
  have hz : (fun s : ℝ => η (shear (s,q))) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [hn] with s hmem
    change shear (s,q) ∉ tsupport η at hmem
    by_contra hne
    exact hmem (subset_closure (show shear (s,q) ∈ Function.support η from hne))
  refine ⟨hz.eq_of_nhds, ?_⟩
  rw [hz.deriv_eq]
  simp

private lemma integral_deriv_unit_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hout : ∀ t : ℝ, t ∉ Ioo (0:ℝ) 1 → φ t = 0 ∧ deriv φ t = 0) :
    (∫ t : ℝ, deriv φ t) = 0 := by
  have hzero : φ 0 = 0 := (hout 0 (by simp)).1
  have hone : φ 1 = 0 := (hout 1 (by simp)).1
  have hind : (Ioc (0:ℝ) 1).indicator (deriv φ) = deriv φ := by
    funext t
    by_cases ht : t ∈ Ioc (0:ℝ) 1
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht]
      exact (hout t (fun h => ht ⟨h.1, h.2.le⟩)).2.symm
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hφ₁
  calc
    (∫ t : ℝ, deriv φ t) = ∫ t in Ioc (0:ℝ) 1, deriv φ t := by
      rw [← integral_indicator measurableSet_Ioc, hind]
    _ = ∫ t in (0:ℝ)..1, deriv φ t := by
      rw [intervalIntegral.integral_of_le zero_le_one]
    _ = φ 1 - φ 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t _
        exact (hd t).hasDerivAt
      · exact hc.intervalIntegrable _ _
    _ = 0 := by rw [hone, hzero, sub_zero]

private lemma integral_along_shear_zero {f : Gas} {η : Event → ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ region)
    (q : Label) (C : ℝ)
    (hC : ∀ t : ℝ, active t q → sample f (shear (t,q)) = C) :
    (∫ t : ℝ, along η (shear (t,q)) * sample f (shear (t,q))) = 0 := by
  let φ : ℝ → ℝ := fun s => η (shear (s,q))
  have hφ : ContDiff ℝ ∞ φ := hη.comp (shear_line_smooth q)
  have hout : ∀ t : ℝ, ¬ active t q → φ t = 0 ∧ deriv φ t = 0 := by
    intro t ht
    exact shear_test_zero hs q t ht
  have hD : (∫ t : ℝ, deriv φ t) = 0 := by
    apply integral_deriv_unit_zero hφ
    intro t ht
    exact hout t (fun ha => ht ha.1)
  calc
    (∫ t : ℝ, along η (shear (t,q)) * sample f (shear (t,q))) =
        ∫ t : ℝ, deriv φ t * C := by
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      change along η (shear (t,q)) * sample f (shear (t,q)) = deriv φ t * C
      rw [along_shear_eq η q t]
      change deriv φ t * sample f (shear (t,q)) = deriv φ t * C
      by_cases ht : active t q
      · rw [hC t ht]
      · simp [(hout t ht).2]
    _ = 0 := by rw [integral_mul_const, hD, zero_mul]

/-- A smooth compactly supported test has a bounded transport derivative,
even though the transport velocity itself is unbounded. -/
theorem along_integrable {η : Event → ℝ} (hη : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) {B : Event → ℝ} (hi : Integrable B) :
    Integrable (fun p : Event => along η p * B p) := by
  have hform (p : Event) : along η p = fderiv ℝ η p (1,p.2.2 0,0) := by
    let line (s : ℝ) : Event := (s,p.2.1+(s-p.1)*p.2.2 0,p.2.2)
    have hx : HasDerivAt (fun s => p.2.1+(s-p.1)*p.2.2 0) (p.2.2 0) p.1 := by
      simpa using (((hasDerivAt_id' p.1).sub_const p.1).mul_const (p.2.2 0)).const_add p.2.1
    have hd : HasDerivAt line (1,p.2.2 0,0) p.1 :=
      HasDerivAt.prodMk (hasDerivAt_id' p.1)
        (HasDerivAt.prodMk hx (hasDerivAt_const p.1 p.2.2))
    have he : p = line p.1 := by simp [line]
    exact (((hη.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt_of_eq
      p.1 hd he).deriv
  have hc : Continuous (along η) := by
    rw [funext hform]
    exact (hη.continuous_fderiv_apply (by simp)).comp
      (show Continuous (fun p : Event => (p,((1,p.2.2 0,0) : Event))) by fun_prop)
  have hs : HasCompactSupport (along η) := by
    apply (hk.fderiv ℝ).mono'
    intro p hp
    by_contra hn
    have hz : fderiv ℝ η p = 0 := not_ne_iff.mp (fun h => hn (subset_tsupport _ h))
    exact hp (by rw [hform,hz]; rfl)
  obtain ⟨C,hC⟩ := bounded_smooth hc hs
  exact hi.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hC)

theorem zero_distribution_of_constant {f : Gas} (hi : Integrable (sample f))
    (hp : MeasurePreserving shear volume volume) (he : MeasurableEmbedding shear)
    (h : ∀ q : Label, ∃ C : ℝ, ∀ t : ℝ, active t q → sample f (shear (t,q)) = C) :
    distributional f := by
  intro η hη hk hs
  let F : Event → ℝ := fun p => along η p * sample f p
  let G : Event → ℝ := fun p => F (shear p)
  change (∫ p : Event, F p) = 0
  calc
    (∫ p : Event, F p) = ∫ p : Event, G p :=
      (hp.integral_comp he F).symm
    _ = 0 := by
      have hprod : Integrable G ((volume : Measure ℝ).prod (volume : Measure Label)) :=
        hp.integrable_comp_of_integrable (along_integrable hη hk hi)
      refine (integral_prod_symm G hprod).trans ?_
      apply integral_eq_zero_of_ae
      refine Eventually.of_forall fun q => ?_
      obtain ⟨C, hC⟩ := h q
      exact integral_along_shear_zero hη hs q C hC

end
end Column.Falling
