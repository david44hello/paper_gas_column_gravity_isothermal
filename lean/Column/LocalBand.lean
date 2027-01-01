-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandEstimate
public import Column.BandChange
public import Column.GeneralBounds

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Versions
variable {T A H K α p P l m W : ℝ} {b : ℝ → ℝ} {f : Gas}

theorem band_transport (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (hP : 0 ≤ P) (hA : 1 ≤ A) (hwidth : H ∈ Ioc (0:ℝ) A) (hK : 0 ≤ K)
    (hl : 0 < l) (hb : ∀ e, 0 < b e) (hmeas : Measurable b)
    (hbl : ∀ e ∈ shellBand A, l ≤ b e) :
    Transport (bandField A H K b f) (bandSource A H K b f) T := by
  obtain ⟨hF,hR⟩ := band_meas (H := H) (A := A) (K := K) hf hmeas
  have hi := band_field_int hf hb hK hF (band_volume hA hwidth).1
  have hg := (band_gate hA hwidth).1
  exact ⟨hT,hF,hR,hi 0,hi T,band_edge_int hf hb hK hF hg measurable_const,
    band_edge_int hf hb hK hF hg (by unfold duration; fun_prop),
    band_force_int hf hp hP hb hK hmeas hl hbl,band_increment hf hb hK⟩

def lossBudget (f : Gas) (m W : ℝ) := 18*W+24*|momentBudget f m|

theorem lossBudget_nn (f : Gas) (m : ℝ) (hw : 0 ≤ W) : 0 ≤ lossBudget f m W := by
  unfold lossBudget
  positivity

theorem band_local (hf : ∀ S : ℝ, 0 < S → ∃ P, Local S α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hA : 1 ≤ A) (hwidth : H ∈ Ioc (0:ℝ) A) (hK : 3 ≤ K) (hl : 0 < l) (hb : ∀ e, 0 < b e) (hmeas : Measurable b)
    (hw : W = K ∨ (α < 1 ∧ W = -log (1-α)))
    (hbl : ∀ e ∈ shellBand A, l ≤ b e) (hbar : ∀ e ∈ shellBand A, barometric m 1 1 e ≤ b e)
    (ht : T*lossBudget f m W ≤ (K-3)*A)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, horizontal H v → energy 1 x v ∈ shellBand A →
      exp K * b (energy 1 x v) ≤ f 0 x v) :
    l*(A^3*H^2) ≤ bandNorm A H f m T ∧ bandNorm A H f m T ≤ comparison f 1 1 m T := by
  have hs := zero_lt_one.trans_le (le_max_left (1:ℝ) T)
  obtain ⟨P,hP'⟩ := hf (max 1 T) hs
  obtain ⟨F,hF,he⟩ := hP'.borel hs
  have he₀ := he 0 ⟨le_rfl,hs.le⟩
  have hH' : entropy F m 0 ≠ ⊤ := (entropy_congr he₀).symm ▸ hH
  have ht' : T*(18*W+24*momentBudget F m) ≤ (K-3)*A := by
    rw [budget_congr he₀]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))) hT) ht
  have hF' := hF.shorten (le_max_right _ _) (le_max_left P 0)
  have hP := le_max_right P 0
  have h := band_transport hF' hT hp hP hA hwidth (by linarith : 0 ≤ K) hl hb hmeas hbl
  have heT := he T ⟨hT,le_max_right _ _⟩
  rw [← comparison_eq heT,← norm_congr (H := H) heT]
  refine ⟨?_,band_norm_le hF' hT hp hP A H m⟩
  exact band_distance hF' hT hp hP ha hm hH' hA hwidth hK hl hb hw hbl hbar
    (initial (A := fun x v z => horizontal H v → energy 1 x v ∈ shellBand A →
      exp K*b (energy 1 x v) ≤ z) he₀ h₀) ht' h

end
end Column.HTheorem
