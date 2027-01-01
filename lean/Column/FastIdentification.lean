-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FarCone

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma fast_remainder {m α q σ : ℝ} {D P Z : State}
    (hD : normalized m α q P Z D) (hz : fastError q σ Z) :
    ∃ A : ℝ, ∀ᵐ z ∂space,
      |D z - P z| ≤ A * radius z ^ (-σ) * radius z ^ (-q) := by
  obtain ⟨C, hC, hbound⟩ := hD.2
  obtain ⟨K, _, hfast⟩ := hz
  refine ⟨C * K, ?_⟩
  filter_upwards [hbound, hfast] with z hd hf
  calc
    |D z - P z| ≤ C * Z z := hd
    _ ≤ C * (K * radius z ^ (-q) * radius z ^ (-σ)) :=
      mul_le_mul_of_nonneg_left hf hC
    _ = C * K * radius z ^ (-σ) * radius z ^ (-q) := by ring

theorem exponent_fixed {m α q σ τ : ℝ} {D E P Z W F : State}
    {k b : ℝ} (hD : normalized m α q P Z D) (hE : normalized m α q P W E)
    (hs : 0 < σ) (ht : 0 < τ) (hz : fastError q σ Z) (hw : fastError q τ W)
    (hl : falling q F) (hF : F =ᵐ[space] b • D) (he : E =ᵐ[space] k • D) :
    k = 1 := by
  obtain ⟨A, hA⟩ := fast_remainder hD hz
  obtain ⟨B, hB⟩ := fast_remainder hE hw
  obtain ⟨c, L, hc, hfall⟩ := hl
  have hupper : ∀ᵐ z ∂space,
      |k - 1| * |F z| ≤
        |b| * (B * radius z ^ (-τ) + A * radius z ^ (-σ)) *
          radius z ^ (-q) := by
    filter_upwards [hA, hB, hF, he] with z hd hw' hf he'
    change F z = b * D z at hf
    change E z = k * D z at he'
    have hid : (k - 1) * F z = b * (E z - D z) := by
      rw [hf, he']
      ring
    rw [← abs_mul, hid, abs_mul, mul_assoc |b|, add_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg b)
    refine (abs_sub_le (E z) (P z) (D z)).trans (add_le_add hw' ?_)
    rw [abs_sub_comm]
    exact hd
  by_contra hne
  have hpos : 0 < |k - 1| * c :=
    mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hc
  have hlim : Tendsto (fun r : ℝ =>
      |b| * (B * r ^ (-τ) + A * r ^ (-σ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((tendsto_rpow_neg_atTop ht).const_mul B).add
        ((tendsto_rpow_neg_atTop hs).const_mul A)).const_mul |b|
  have hsmall : ∀ᶠ r : ℝ in atTop,
      |b| * (B * r ^ (-τ) + A * r ^ (-σ)) < |k - 1| * c :=
    hlim.eventually (gt_mem_nhds hpos)
  obtain ⟨R, hR⟩ := eventually_atTop.1 hsmall
  obtain ⟨z, ⟨hlo, hup⟩, hv, hcone, hlarge, hr⟩ :=
    far (hfall.and hupper) (max L R)
  obtain ⟨hL, hRz⟩ := max_le_iff.mp hlarge
  have hlower : |k - 1| * c * radius z ^ (-q) ≤ |k - 1| * |F z| := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hlo hv hcone hL).trans (le_abs_self (F z))) (abs_nonneg _)
  exact (not_lt_of_ge (hlower.trans hup))
    (mul_lt_mul_of_pos_right (hR (radius z) hRz) (Real.rpow_pos_of_pos hr _))

end
end Column.Ancient
