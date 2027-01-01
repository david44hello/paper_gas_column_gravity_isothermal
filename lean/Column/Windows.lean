-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CascadeUnique
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

structure Regular (u : History) : Prop where
  slice : ∀ t : ℝ, t ≤ 0 → Integrable (u t) space
  window : ∀ x, Integrable (spatial u x) (clock x.width)

def pastLe (u v : History) : Prop :=
  ∀ t : ℝ, t ≤ 0 → u t ≤ᵐ[space] v t

def earlier (s : Past) (u : History) : History := fun t => u (t + s.val)

def back (s : Past) (x : Window) : Window :=
  { x with stop := ⟨x.stop.val + s.val,add_nonpos x.stop.property s.property⟩ }

def instant (t : Past) (A : Set Point) (hA : MeasurableSet A) : Window :=
  ⟨t,0,A,hA⟩

variable {u v : History} {D : State}

theorem instant_value (u : History) (t : Past) (A : Set Point) (hA : MeasurableSet A) :
    observe u (instant t A hA) = ∫ z in A, u t.val z ∂space := by
  simp [observe,instant,clock,spatial]

theorem spatial_earlier (s : Past) (u : History) (x : Window) :
    spatial (earlier s u) x = spatial u (back s x) := by
  funext t
  simp only [spatial,earlier,back,add_assoc]

theorem observe_earlier (s : Past) (u : History) :
    observe (earlier s u) = observe u ∘ back s := by
  funext x
  simp only [observe,spatial_earlier,Function.comp_apply,back]

theorem observe_fixed (s : Past) (D : State) (x : Window) :
    observe (fixed D) (back s x) = observe (fixed D) x := rfl

theorem clock_past (x : Window) : ∀ᵐ s ∂clock x.width, s+x.stop.val ≤ 0 := by
  unfold clock
  split
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact add_nonpos hs.2 x.stop.property
  · simp [show x.stop.val ≤ 0 from x.stop.property]

theorem Regular.earlier (hu : Regular u) (s : Past) : Regular (earlier s u) := by
  refine ⟨fun _ ht => hu.slice _ (add_nonpos ht s.property),fun x => ?_⟩
  rw [spatial_earlier]
  exact hu.window (back s x)

theorem regular_fixed (hd : Integrable D space) : Regular (fixed D) := by
  refine ⟨fun _ _ => hd,fun x => ?_⟩
  have : IsFiniteMeasure (clock x.width) := by unfold clock; split <;> infer_instance
  exact integrable_const (μ := clock x.width) (∫ z in x.area, D z ∂space)

theorem observe_le (hu : Regular u) (hv : Regular v) :
    observe u ≤ observe v ↔ pastLe u v := by
  constructor
  · intro h t ht
    apply ae_le_of_forall_setIntegral_le (hu.slice t ht) (hv.slice t ht)
    intro A hA _
    simpa only [instant_value] using h (instant ⟨t,ht⟩ A hA)
  intro h x
  apply integral_mono_ae (hu.window x) (hv.window x)
  filter_upwards [clock_past x] with s hs
  exact setIntegral_mono_ae (hu.slice _ hs).integrableOn (hv.slice _ hs).integrableOn (h _ hs)

theorem observe_eq (hu : Regular u) (hv : Regular v) :
    observe u = observe v ↔ pastEq u v := by
  rw [le_antisymm_iff,observe_le hu hv,observe_le hv hu]
  constructor
  · intro h t ht
    exact (h.1 t ht).antisymm (h.2 t ht)
  intro h
  exact ⟨fun t ht => (h t ht).le,fun t ht => (h t ht).symm.le⟩

end
end Column.Ancient
