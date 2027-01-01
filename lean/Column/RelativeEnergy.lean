-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Column.EnergyTails

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {m M H : ℝ} {w : V}

theorem gas_slice (h : MirrorBounds f m M H w) (t : ℝ) : Measurable (val f t) :=
  h.gas.gas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem MirrorBounds.relative_le (h : MirrorBounds f m M H w) (hm : 0 < m) (hnn : 0 ≤ M)
    (t : ℝ) (ht : 0 ≤ t) (a : V) (ha : a 0 = 0) :
    relative (val f t) a ≤ ENNReal.ofReal (M+m*(‖w-a‖^2/2)) := by
  let u := val f t
  have hu : Measurable u := gas_slice h t
  have hn : 0 ≤ᵐ[space] u := Eventually.of_forall (fun z => h.gas.nonneg _ _ _)
  have hi : Integrable u space :=
    ⟨hu.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_of_eq_of_lt (h.mass_eq t ht) ENNReal.ofReal_lt_top)⟩
  have he : 0 ≤ᵐ[space] (fun z => E 1 z * u z) :=
    ((positive one_pos).and hn).mono (fun _ hz => mul_nonneg hz.1 hz.2)
  have hi' : Integrable (fun z => E 1 z * u z) space :=
    ⟨((E_meas 1).mul hu).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal he).mpr
      ((h.energy_le t ht).trans_lt ENNReal.ofReal_lt_top)⟩
  have hmass : (∫ z, u z ∂space) = m := by
    rw [integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable]
    exact (congrArg ENNReal.toReal (h.mass_eq t ht)).trans (ENNReal.toReal_ofReal hm.le)
  obtain ⟨hi'',hp⟩ := h.momentum t ht a ha
  change Integrable (fun z => inner ℝ z.2 a * u z) space at hi''
  change (∫ z, inner ℝ z.2 a * u z ∂space) = _ at hp
  have hi₄ : Integrable (fun z => E 1 z*u z - inner ℝ z.2 a*u z) space := hi'.sub hi''
  have hlin : (fun z : Point => energy 1 z.1 (z.2-a)*u z) =
      (fun z => E 1 z*u z - inner ℝ z.2 a * u z + (‖a‖^2/2)*u z) := by
    funext z
    simp only [E,energy,norm_sub_sq_real]
    ring
  have hi₃ : Integrable (fun z => energy 1 z.1 (z.2-a)*u z) space := by
    rw [hlin]
    exact (hi'.sub hi'').add (hi.const_mul _)
  have hn₃ : 0 ≤ᵐ[space] (fun z => energy 1 z.1 (z.2-a)*u z) := by
    have hq : ∀ᵐ z ∂space, 0 < z.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hq,hn] with z hz hv
    exact mul_nonneg (by unfold energy; positivity) hv
  have hupp : (∫ z, E 1 z*u z ∂space) ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae he hi'.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal hnn,amount,u] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.energy_le t ht)
  change (∫⁻ z, ENNReal.ofReal (energy 1 z.1 (z.2-a)*u z) ∂space) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi₃ hn₃]
  rw [hlin, integral_add hi₄ (hi.const_mul _),integral_sub hi' hi'',
      integral_const_mul,hmass,hp,norm_sub_sq_real]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hupp,mul_nonneg hm.le (sq_nonneg ‖w‖)]

end
end Column.Isolated
