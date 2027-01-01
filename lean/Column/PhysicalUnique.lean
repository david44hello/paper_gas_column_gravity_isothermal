-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Versions
public import Column.ChangeUnits

@[expose] public section
namespace Column.Units
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Versions Stability

variable {T g θ α p P : ℝ} {f F : Gas}

/-- The uniqueness assertion of Theorem 1.1 in physical units, on any
common finite interval, without the global estimate or an entropy bound. -/
theorem physical_uniqueness {B : ℝ} (hg : 0 < g) (hθ : 0 < θ)
    (hf : PhysicalLocal T g θ α p P f) (hF : PhysicalLocal T g θ α p B F)
    (hp : 6 < p) (hα : α ∈ Icc (0:ℝ) 1) (hi : val f 0 =ᵐ[space] val F 0) :
    ∀ t ∈ Icc (0:ℝ) T, val f t =ᵐ[space] val F t := by
  let b := sqrt θ
  have hb : 0 < b := Real.sqrt_pos.mpr hθ
  have he : b^2 = θ := Real.sq_sqrt hθ.le
  have hf' := convert_local hg hb (show PhysicalLocal T g (b^2) α p P f by rwa [he])
  have hF' := convert_local hg hb (show PhysicalLocal T g (b^2) α p B F by rwa [he])
  have he₀ := (convert_eq hg hb (mul_zero (b/g))).mpr hi
  have hu := unique_local hf' hF' hp hα he₀
  intro t ht
  apply (convert_eq hg hb (time_eq hg hb t)).mp
  exact hu _ ⟨div_nonneg (mul_nonneg hg.le ht.1) hb.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hg.le) hb.le⟩

end
end Column.Units
