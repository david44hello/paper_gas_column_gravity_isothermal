-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Rigidity
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open scoped ContDiff

def smoothTest (a b : ℝ) (g : ℝ → ℝ) :=
  ContDiff ℝ ∞ g ∧ Function.support g ⊆ Ioo a b ∧ (∫ t, g t) = 0

variable {a b : ℝ} {g : ℝ → ℝ}

theorem smoothTest.compact (hg : smoothTest a b g) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hg.2.1.trans Ioo_subset_Icc_self)

theorem smoothTest.primitive (hg : smoothTest a b g) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Icc a b ∧ deriv φ = g := by
  let φ (t : ℝ) := ∫ x in a..t, g x
  have hc := hg.1.continuous
  have hd (t : ℝ) : HasDerivAt φ (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hder : deriv φ = g := funext fun t => (hd t).deriv
  refine ⟨φ,contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,hder.symm ▸ hg.1⟩,
    ?_,hder⟩
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  change φ t ≠ 0 at ht
  constructor
  · by_contra! hn
    apply ht
    unfold φ
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hn.le,neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact not_ne_iff.mp (fun h => (not_lt.mpr hx.2) (hg.2.1 h).1)
  · by_contra! hn
    apply ht
    exact (intervalIntegral.integral_eq_integral_of_support_subset
      (show Function.support g ⊆ Ioc a t from fun _ hx =>
        ⟨(hg.2.1 hx).1, (lt_trans (hg.2.1 hx).2 hn).le⟩)).trans hg.2.2

theorem bounded_smooth {X : Type*} [NormedAddCommGroup X] {u : X → ℝ}
    (hc : Continuous u) (hk : HasCompactSupport u) :
    ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C := by
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 K,fun x => ?_⟩
  by_cases h : u x = 0
  · rw [h,norm_zero]
    exact le_max_left _ _
  exact (hK x (subset_tsupport u h)).trans (le_max_right _ _)

theorem test_integrable {F : ℝ → ℝ} (hF : Integrable F) (hc : Continuous g)
    (hg : HasCompactSupport g) : Integrable (fun t => g t * F t) := by
  obtain ⟨C,h⟩ := bounded_smooth hc hg
  exact hF.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall h)

theorem constant_on {F : ℝ → ℝ} (hF : Integrable F) (hab : a < b)
    (h : ∀ g : ℝ → ℝ, smoothTest a b g → (∫ t, g t * F t) = 0) :
    ∃ C : ℝ, ∀ᵐ t : ℝ, t ∈ Ioo a b → F t = C := by
  obtain ⟨u,hu,hu'⟩ := exists_between hab
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  obtain ⟨χ,hχ,hk,hs,_,_,hi⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo hu hv.le hv'
  have hpos : 0 < ∫ t, χ t := lt_of_lt_of_le (sub_pos.mpr hv) hi.1
  let C := (∫ t, χ t * F t) / ∫ t, χ t
  have hloc : LocallyIntegrable (fun t => F t-C) volume :=
    hF.locallyIntegrable.sub (locallyIntegrable_const _)
  refine ⟨C,?_⟩
  have hzero : ∀ᵐ t : ℝ, t ∈ Ioo a b → F t-C=0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hloc.locallyIntegrableOn _)
    intro φ hφ hkφ hsφ
    let r := (∫ t, φ t)/(∫ t, χ t)
    have h₁ := hφ.continuous.integrable_of_hasCompactSupport hkφ (μ := volume)
    have h₂ := hχ.continuous.integrable_of_hasCompactSupport hk (μ := volume)
    have hφF := test_integrable hF hφ.continuous hkφ
    have hχF := test_integrable hF hχ.continuous hk
    have htest : smoothTest a b (fun t => φ t-r*χ t) := by
      refine ⟨by fun_prop,?_,?_⟩
      · intro t ht
        by_contra hn
        have h₃ : φ t=0 := not_ne_iff.mp (fun h' => hn (hsφ (subset_tsupport φ h')))
        have h₄ : χ t=0 := not_ne_iff.mp (fun h' => hn (hs (subset_tsupport χ h')))
        exact ht (by simp [h₃,h₄])
      · rw [integral_sub h₁ (h₂.const_mul r),integral_const_mul,div_mul_cancel₀ _ hpos.ne',
          sub_self]
    have he := h _ htest
    simp only [sub_mul,mul_assoc] at he
    rw [integral_sub hφF (hχF.const_mul r),integral_const_mul] at he
    simp only [smul_eq_mul,mul_sub]
    rw [integral_sub hφF (h₁.mul_const C),integral_mul_const,sub_eq_zero]
    rw [sub_eq_zero.mp he]
    unfold r C
    ring
  filter_upwards [hzero] with t ht ht'
  exact sub_eq_zero.mp (ht ht')

end
end Column.Falling
