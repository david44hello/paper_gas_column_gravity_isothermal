-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.GasMass

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Versions Column.Units ReturnUnits
variable {f : Gas} {g θ α p P T : ℝ}

/-- The mass as an integral on phase space is conserved on every
finite interval. The local weighted bound can depend on the interval. -/
theorem local_unit (hf : Local T α p P f) (hp : 6 < p) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) T) :
    mass (val f t) = mass (val f 0) := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
  obtain ⟨F,hF,he⟩ := hf.borel (h.trans_le ht.2)
  have hF' := hF.shorten ht.2 (le_max_left P 0)
  have hP := le_max_right P 0
  have heq (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      mass (val f s) = ENNReal.ofReal (∫ z, val F s z ∂space) := by
    have hi := (first_moment_control hF' hs hp hP).1
    have h₀ : 0 ≤ᵐ[space] val F s := Eventually.of_forall (fun z => hF.nonneg _ _ _)
    rw [ofReal_integral_eq_lintegral_ofReal hi h₀]
    have hs' : s ∈ Icc (0:ℝ) T := ⟨hs.1,hs.2.trans ht.2⟩
    exact lintegral_congr_ae ((he s hs').symm.mono fun _ hv => congrArg ENNReal.ofReal hv)
  rw [heq t ⟨h.le,le_rfl⟩,heq 0 ⟨le_rfl,h.le⟩,interval_conservation hF' h hp hP]

theorem local_mass (_hT : 0 < T) (hg : 0 < g) (hθ : 0 < θ) (hf : PhysicalLocal T g θ α p P f)
    (hp : 6 < p) : ∀ t ∈ Icc (0:ℝ) T, mass (val f t) = mass (val f 0) := by
  intro t ht
  let b := sqrt θ
  have hb : 0 < b := Real.sqrt_pos.mpr hθ
  have hsq : b^2 = θ := Real.sq_sqrt hθ.le
  have hu := convert_local hg hb (show PhysicalLocal T g (b^2) α p P f by rwa [hsq])
  have hh : g*t/b ∈ Icc 0 (g*T/b) := ⟨div_nonneg (mul_nonneg hg.le ht.1) hb.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hg.le) hb.le⟩
  have he := local_unit hu hp _ hh
  have hv (s : ℝ) : val (convertGas g b f) s = expand g b (val f (b/g*s)) := rfl
  rwa [hv,hv,time_eq hg hb,mul_zero,expand_mass hg hb,expand_mass hg hb] at he

end
end Column.Ancient
