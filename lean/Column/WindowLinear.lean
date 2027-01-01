-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Windows

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {u v : History} {D : State}

theorem regular_zero : Regular 0 :=
  regular_fixed (D := 0) (integrable_zero _ _ _)

theorem observe_zero : observe 0 = 0 := by
  funext x
  simp [observe,spatial]

theorem spatial_add (hu : Regular u) (hv : Regular v) (x : Window) :
    spatial (u+v) x =ᵐ[clock x.width] spatial u x + spatial v x := by
  filter_upwards [clock_past x] with s hs
  exact integral_add' (hu.slice _ hs).integrableOn (hv.slice _ hs).integrableOn

theorem Regular.add (hu : Regular u) (hv : Regular v) : Regular (u+v) := by
  refine ⟨fun t ht => (hu.slice t ht).add (hv.slice t ht),fun x => ?_⟩
  exact ((hu.window x).add (hv.window x)).congr (spatial_add hu hv x).symm

theorem observe_add (hu : Regular u) (hv : Regular v) :
    observe (u+v) = observe u + observe v := by
  funext x
  exact (integral_congr_ae (spatial_add hu hv x)).trans
    (integral_add' (hu.window x) (hv.window x))

theorem spatial_scale (u : History) (k : ℝ) (x : Window) :
    spatial (k • u) x = k • spatial u x := by
  funext s
  simp only [spatial,Pi.smul_apply,smul_eq_mul,integral_const_mul]

theorem Regular.scale (hu : Regular u) (k : ℝ) : Regular (k • u) := by
  refine ⟨fun t ht => (hu.slice t ht).smul k,fun x => ?_⟩
  rw [spatial_scale]
  exact (hu.window x).smul k

theorem observe_scale (u : History) (k : ℝ) :
    observe (k • u) = k • observe u := by
  funext x
  simp only [observe,spatial_scale,Pi.smul_apply,smul_eq_mul,integral_const_mul]

theorem Regular.sub (hu : Regular u) (hv : Regular v) : Regular (u-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hu.add (hv.scale (-1))

theorem observe_sub (hu : Regular u) (hv : Regular v) :
    observe (u-v) = observe u - observe v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v,observe_add hu (hv.scale _),observe_scale,
    neg_one_smul,sub_eq_add_neg]

theorem observe_nonneg (hu : Regular u) :
    0 ≤ observe u ↔ ∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space, 0 ≤ u t z := by
  rw [← observe_zero, observe_le regular_zero hu]
  rfl

theorem observe_abs (hu : Regular u) (hv : Regular v) :
    (∀ x, |observe u x| ≤ observe v x) ↔
      (∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space, |u t z| ≤ v t z) := by
  have neg : Regular (-v) := by simpa only [neg_one_smul] using hv.scale (-1)
  have obs : observe (-v) = -observe v := by
    simpa only [neg_one_smul] using observe_scale v (-1)
  have hpair : (∀ x, |observe u x| ≤ observe v x) ↔
      observe (-v) ≤ observe u ∧ observe u ≤ observe v := by
    rw [obs]
    exact ⟨fun h => ⟨fun x => (abs_le.mp (h x)).1,fun x => (abs_le.mp (h x)).2⟩,
      fun h x => abs_le.mpr ⟨h.1 x,h.2 x⟩⟩
  rw [hpair,observe_le neg hu,observe_le hu hv]
  constructor
  · intro h t ht
    filter_upwards [h.1 t ht,h.2 t ht] with z h₁ h₂
    exact abs_le.mpr ⟨h₁,h₂⟩
  intro h
  exact ⟨fun t ht => (h t ht).mono fun _ hz => (abs_le.mp hz).1,
    fun t ht => (h t ht).mono fun _ hz => (abs_le.mp hz).2⟩

theorem observe_fixed_of_shifts (hu : Regular u)
    (h : ∀ s : Past, observe u ∘ back s = observe u) :
    pastEq u (fixed (u 0)) := by
  intro t ht
  let s : Past := ⟨t,ht⟩
  have he := (observe_eq (hu.earlier s) hu).mp ((observe_earlier s u).trans (h s))
  simpa only [earlier,s,zero_add,fixed] using he 0 le_rfl

end
end Column.Ancient
