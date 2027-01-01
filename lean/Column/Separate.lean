-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Weak

@[expose] public section
namespace Column.Falling
open MeasureTheory Filter Set Real
open scoped ENNReal Topology ContDiff
noncomputable section

theorem separate_tests {B : ℝ × Label → ℝ} (hi : Integrable B) (h : weak B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (g : ℝ → ℝ) (hg : smoothTest a b g) :
    ∀ᵐ q : Label, q ∈ corridor a b → (∫ t : ℝ, g t * B (t,q)) = 0 := by
  obtain ⟨φ, hφ, hφs, hφd⟩ := hg.primitive
  have hopen (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      IsOpen {q : Label | active t q} := by
    simp only [active, ht, true_and]
    exact isOpen_lt continuous_const (by fun_prop)
  have hc : IsOpen (corridor a b) :=
    (hopen a ⟨ha, hab.trans hb⟩).inter (hopen b ⟨ha.trans hab, hb⟩)
  obtain ⟨C, hC⟩ := bounded_smooth hg.1.continuous hg.compact
  have hm : AEStronglyMeasurable (fun z : ℝ × Label => g z.1) volume :=
    (hg.1.continuous.comp continuous_fst).aestronglyMeasurable
  have hp : Integrable (fun z : ℝ × Label => g z.1 * B z)
      ((volume : Measure ℝ).prod (volume : Measure Label)) := by
    exact hi.bdd_mul hm (ae_of_all _ fun z => hC z.1)
  have hq : Integrable (fun q : Label => ∫ t : ℝ, g t * B (t,q)) :=
    hp.integral_prod_right
  apply hc.ae_eq_zero_of_integral_contDiff_smul_eq_zero
  · apply hq.locallyIntegrable.locallyIntegrableOn
  · intro ψ hψ hψc hψs
    simpa only [smul_eq_mul, hφd] using
      h a b ha hab hb φ hφ hφs ψ hψ hψc hψs

end
end Column.Falling
