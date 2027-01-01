-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Model
public import Column.WeakRigidity
public import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section

/-- Separate the factors of a transported test. The product is integrable
because its two smooth factors are bounded and the gas has finite mass. -/
theorem pair_integral {B : Event → ℝ} (hi : Integrable B)
    {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ Icc a b)
    {ψ : Label → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    (∫ q : Label, ψ q * ∫ t : ℝ, deriv φ t * B (t,q)) =
      ∫ p : Event, (deriv φ p.1 * ψ p.2) * B p := by
  have hφk : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport φ).trans ht)
  have hc := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  obtain ⟨C,hC⟩ := bounded_smooth hc hφk.deriv
  obtain ⟨D,hD⟩ := bounded_smooth hψ.continuous hk
  have he : Integrable (fun p : Event => deriv φ p.1 * ψ p.2 * B p)
      ((volume : Measure ℝ).prod (volume : Measure Label)) := by
    refine hi.bdd_mul (hc.comp continuous_fst |>.mul
      (hψ.continuous.comp continuous_snd)).aestronglyMeasurable
        (c := C*D) (Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC p.1))
  refine Eq.trans ?_ (integral_prod_symm _ he).symm
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  ring

theorem gas_to_rays {f : Gas} {F : ℝ → ℝ → Cell} (hmeas : AEMeasurable (sample f) volume)
    (hF : frameMeas F) (h : agrees f F)
    (hp : MeasurePreserving shear volume volume) :
    (fun p => sample f (shear p)) =ᵐ[volume] raysValue F :=
  hp.quasiMeasurePreserving.ae (agrees_sample hmeas hF h)

theorem weak_test {f : Gas} {F : ℝ → ℝ → Cell} (hmeas : AEMeasurable (sample f) volume)
    (hF : frameMeas F) (h : agrees f F) (hd : distributional f)
    (hi : Integrable (raysValue F))
    (hp : MeasurePreserving shear volume volume) (he : MeasurableEmbedding shear)
    {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ Icc a b)
    {ψ : Label → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hη : ContDiff ℝ ∞ (pathTest φ ψ) ∧ HasCompactSupport (pathTest φ ψ) ∧
      tsupport (pathTest φ ψ) ⊆ region ∧
      ∀ p : Event, along (pathTest φ ψ) (shear p) = deriv φ p.1 * ψ p.2) :
    (∫ q : Label, ψ q * ∫ t : ℝ, deriv φ t * raysValue F (t,q)) = 0 := by
  rw [pair_integral hi hφ ht hψ hk]
  have hz := hd _ hη.1 hη.2.1 hη.2.2.1
  rw [← hp.integral_comp he] at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [gas_to_rays hmeas hF h hp] with p hgas
  simp only [hη.2.2.2 p,hgas]

end
end Column.Falling
