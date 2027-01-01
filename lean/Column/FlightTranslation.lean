-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightWeight
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private lemma flight_integral_split {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {d : ℝ}
    (hd : 0 ≤ d) (hf : IntegrableOn f (Ioi 0)) :
    (∫ s in Ioi (0:ℝ), f s) =
      (∫ s in Ioc (0:ℝ) d, f s) + ∫ s in Ioi d, f s := by
  have h₁ : Ioc (0:ℝ) d ⊆ Ioi 0 := fun _ hs => hs.1
  have h₂ : Ioi d ⊆ Ioi (0:ℝ) := fun _ hs => lt_of_le_of_lt hd hs
  have hu : Ioc (0:ℝ) d ∪ Ioi d = Ioi 0 := by
    refine Set.Subset.antisymm (union_subset h₁ h₂) ?_
    intro s hs
    rcases le_or_gt s d with h | h
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr h
  have hdisj : Disjoint (Ioc (0:ℝ) d) (Ioi d) := by
    exact Set.disjoint_left.mpr fun _ hs ht => (not_lt_of_ge hs.2) ht
  rw [← setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set h₁) (hf.mono_set h₂), hu]

private lemma flight_translate_tail (f : ℝ → ℂ) (d : ℝ) :
    (∫ s in Ioi d, f s) = ∫ s in Ioi (0:ℝ), f (s+d) := by
  have hi : (fun s : ℝ => (Ioi d).indicator f (s+d)) =
      (Ioi (0:ℝ)).indicator (fun s => f (s+d)) := by
    funext s
    have h : d < s+d ↔ 0 < s := by
      constructor <;> intro hs <;> linarith
    simp only [Set.indicator, mem_Ioi, h]
  calc
    _ = ∫ s : ℝ, (Ioi d).indicator f (s+d) := by
      rw [integral_add_right_eq_self, integral_indicator measurableSet_Ioi]
    _ = _ := by
      rw [hi, integral_indicator measurableSet_Ioi]

private lemma flight_integral_bound {f : ℝ → ℂ} {m C : ℝ}
    (hm : 0 < m) (hf : IntegrableOn f (Ioi 0))
    (bf : ∀ s : ℝ, 0 < s → ‖f s‖ ≤ exp (-m*s)*C)
    {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Ioi (0:ℝ)) :
    ‖∫ s in S, f s‖ ≤ (∫ s in S, exp (-m*s))*C := by
  have hfi : Integrable f (volume.restrict S) := hf.mono_set hsub
  have hei : Integrable (fun s : ℝ => exp (-m*s)) (volume.restrict S) :=
    (flight_int hm).mono_set hsub
  calc
    ‖∫ s in S, f s‖ ≤ ∫ s in S, ‖f s‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s in S, exp (-m*s)*C := by
      refine integral_mono_ae hfi.norm (hei.mul_const C) ?_
      filter_upwards [ae_restrict_mem hS] with s hs
      exact bf s (hsub hs)
    _ = _ := by rw [integral_mul_const]

private lemma flight_norm_sub (a b : ℂ) (r : ℝ) (hr : 0 ≤ 1-r) :
    ‖a + (r : ℂ)*b - b‖ ≤ ‖a‖ + (1-r)*‖b‖ := by
  have he : a + (r : ℂ)*b - b = a - ((1-r : ℝ) : ℂ)*b := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he]
  calc
    _ ≤ ‖a‖ + ‖((1-r : ℝ) : ℂ)*b‖ := norm_sub_le _ _
    _ = _ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

theorem translated_flight {f g : ℝ → ℂ} {d m C : ℝ} (hd : 0 ≤ d)
    (hm : 0 < m) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (bf : ∀ s : ℝ, 0 < s → ‖f s‖ ≤ exp (-m*s)*C)
    (bg : ∀ s : ℝ, 0 < s → ‖g s‖ ≤ exp (-m*s)*C)
    (he : ∀ s : ℝ, 0 < s → f (s+d) = (exp (-m*d) : ℂ) * g s) :
    ‖(∫ s in Ioi (0:ℝ), f s) - ∫ s in Ioi (0:ℝ), g s‖ ≤
      (1-exp (-m*d))*(2*C/m) := by
  have ht : (∫ s in Ioi d, f s) =
      (exp (-m*d) : ℂ) * ∫ s in Ioi (0:ℝ), g s := by
    rw [flight_translate_tail, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun s hs => he s hs
  have hdec : 0 ≤ 1-exp (-m*d) := by
    rw [sub_nonneg, Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hm.le hd)
  have hinit : (∫ s in Ioc (0:ℝ) d, exp (-m*s)) =
      (1-exp (-m*d))/m := by
    have h := flight_integral_split hd (flight_int hm)
    rw [flight_tail hm 0, flight_tail hm d, mul_zero, Real.exp_zero] at h
    rw [sub_div]
    exact eq_sub_of_add_eq h.symm
  have h₁ := flight_integral_bound hm hf bf
    (S := Ioc 0 d) measurableSet_Ioc (fun _ hs => hs.1)
  rw [hinit] at h₁
  have h₂ := flight_integral_bound hm hg bg
    (S := Ioi 0) measurableSet_Ioi (fun _ hs => hs)
  rw [flight_tail hm 0, mul_zero, Real.exp_zero] at h₂
  rw [flight_integral_split hd hf, ht]
  refine (flight_norm_sub _ _ _ hdec).trans ?_
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hdec)).trans ?_
  exact le_of_eq (by ring)

end
end Column.Slab
