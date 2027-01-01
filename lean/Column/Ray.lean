-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Shear

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def entering (_T _L : ℝ) (F : ℝ → ℝ → ℝ) (d : ℝ) :=
  F (d + max 0 (-d)) (max 0 (-d))
def leaving (T L : ℝ) (F : ℝ → ℝ → ℝ) (d : ℝ) :=
  F (d + min L (T-d)) (min L (T-d))

variable {T L : ℝ} {F R : ℝ → ℝ → ℝ}

theorem incoming (ht : 0 ≤ T) (hl : 0 < L)
    (h₀ : IntervalIntegrable (F 0) volume 0 L)
    (hw : IntervalIntegrable (fun t => F t 0) volume 0 T) :
    IntervalIntegrable (entering T L F) volume (-L) T ∧
    (∫ d in (-L)..T, entering T L F d) =
      (∫ u in (0:ℝ)..L, F 0 u) + ∫ t in (0:ℝ)..T, F t 0 := by
  have h₁ : EqOn (entering T L F) (fun d => F 0 (0-d)) (uIcc (-L) 0) := by
    rw [uIcc_of_le (by linarith)]
    intro d hd
    simp [entering,max_eq_right (neg_nonneg.mpr hd.2)]
  have h₂ : EqOn (entering T L F) (fun t => F t 0) (uIcc 0 T) := by
    rw [uIcc_of_le ht]
    intro d hd
    simp [entering,max_eq_left (neg_nonpos.mpr hd.1)]
  have h₃ : IntervalIntegrable (fun d => F 0 (0-d)) volume (-L) 0 := by
    simpa only [sub_zero,zero_sub] using (h₀.comp_sub_left 0).symm
  have h₄ := h₃.congr (h₁.symm.mono uIoc_subset_uIcc)
  have h₅ := hw.congr (h₂.symm.mono uIoc_subset_uIcc)
  refine ⟨h₄.trans h₅,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h₄ h₅,
    intervalIntegral.integral_congr h₁, intervalIntegral.integral_congr h₂,
    intervalIntegral.integral_comp_sub_left (F 0)]
  simp

theorem outgoingRay (ht : 0 ≤ T) (hl : 0 < L)
    (hT : IntervalIntegrable (F T) volume 0 L)
    (hw : IntervalIntegrable (fun t => F t L) volume 0 T) :
    IntervalIntegrable (leaving T L F) volume (-L) T ∧
    (∫ d in (-L)..T, leaving T L F d) =
      (∫ t in (0:ℝ)..T, F t L) + ∫ u in (0:ℝ)..L, F T u := by
  have h₁ : EqOn (leaving T L F) (fun d => F (d+L) L) (uIcc (-L) (T-L)) := by
    rw [uIcc_of_le (by linarith)]
    intro d hd
    simp only [leaving,min_eq_left (show L ≤ T-d by linarith [hd.2])]
  have h₂ : EqOn (leaving T L F) (fun d => F T (T-d)) (uIcc (T-L) T) := by
    rw [uIcc_of_le (by linarith)]
    intro d hd
    simp only [leaving,min_eq_right (show T-d ≤ L by linarith [hd.1]),add_sub_cancel]
  have h₃ : IntervalIntegrable (fun d => F (d+L) L) volume (-L) (T-L) := by
    simpa only [zero_sub] using hw.comp_add_right L
  have h₄ : IntervalIntegrable (fun d => F T (T-d)) volume (T-L) T := by
    simpa only [sub_zero] using (hT.comp_sub_left T).symm
  have ha := h₃.congr (h₁.symm.mono uIoc_subset_uIcc)
  have hb := h₄.congr (h₂.symm.mono uIoc_subset_uIcc)
  refine ⟨ha.trans hb,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb,
    intervalIntegral.integral_congr h₁,intervalIntegral.integral_congr h₂,
    intervalIntegral.integral_comp_add_right (fun t => F t L),
    intervalIntegral.integral_comp_sub_left (F T)]
  simp

/-- Green's formula at one fixed wall speed and horizontal velocity.
The entrance terms come from the initial density and particles leaving
the wall. The exit terms are the final density and particles hitting it. -/
theorem ray_formula (ht : 0 ≤ T) (hl : 0 < L)
    (h₀ : IntervalIntegrable (F 0) volume 0 L)
    (hT : IntervalIntegrable (F T) volume 0 L)
    (h₁ : IntervalIntegrable (fun t => F t 0) volume 0 T)
    (h₂ : IntervalIntegrable (fun t => F t L) volume 0 T)
    (hR : Integrable (Function.uncurry R)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 L))))
    (h : ∀ᵐ d : ℝ, ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ L → 0 ≤ d+l → d+r ≤ T →
       F (d+r) r - F (d+l) l = ∫ u in l..r, R (d+u) u) :
    (∫ u in Ioc 0 L, F T u) - (∫ u in Ioc 0 L, F 0 u) =
      ((∫ t in Ioc 0 T, F t 0) - ∫ t in Ioc 0 T, F t L) +
        ∫ t in Ioc 0 T, ∫ u in Ioc 0 L, R t u := by
  obtain ⟨ha,he⟩ := incoming ht hl h₀ h₁
  obtain ⟨hb,hf⟩ := outgoingRay ht hl hT h₂
  have hh : (∫ d in (-L)..T, leaving T L F d - entering T L F d) =
      ∫ d in Ioc (-L) T, swept T L R d := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioc] with d hd hi
    have hle : max 0 (-d) ≤ min L (T-d) :=
      max_le (le_min hl.le (by linarith [hi.2])) (le_min (by linarith [hi.1]) (by linarith))
    rw [leaving,entering,swept,← intervalIntegral.integral_of_le hle]
    exact hd _ _ (le_max_left _ _) hle (min_le_left _ _)
      (by linarith [le_max_right (0:ℝ) (-d)]) (by linarith [min_le_right L (T-d)])
  rw [intervalIntegral.integral_sub hb ha,hf,he,(sweep_eq hR).2,
    intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hl.le,
    intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le ht] at hh
  linarith

end
end Column.Stability
