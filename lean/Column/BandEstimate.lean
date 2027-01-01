-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandLoss
public import Column.BandGate
public import Column.BandEndpoint
public import Column.BandWall

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {T A H K α p P l m W : ℝ} {b : ℝ → ℝ} {f : Gas}

theorem wall_total (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (ha : α ∈ Ioc (0:ℝ) 1) (hb : ∀ e, 0 < b e) (hK : 0 ≤ K)
    (hw : W = K ∨ (α < 1 ∧ W = -log (1-α))) (hA : 1 ≤ A) (hwidth : H ∈ Ioc (0:ℝ) A)
    (h : Transport (bandField A H K b f) (bandSource A H K b f) T) :
    (∫ t, ∫ q, edge (bandField A H K b f) duration (t,q) ∂rays ∂times T) -
      (∫ t, ∫ q, edge (bandField A H K b f) (fun _ => 0) (t,q) ∂rays ∂times T) ≤
        T*(W*(18*A^2*H^2)) := by
  obtain ⟨hi,hb'⟩ := band_gate hA hwidth
  have hW : 0 ≤ W := by
    rcases hw with rfl|⟨hα,rfl⟩
    · exact hK
    exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hα.le) (sub_le_self _ ha.1.le))
  rw [← integral_sub h.hits.integral_prod_left h.emits.integral_prod_left]
  apply integrate_time hT (h.hits.integral_prod_left.sub h.emits.integral_prod_left)
  filter_upwards [h.hits.prod_right_ae,h.emits.prod_right_ae,
    band_wall (H := H) (A := A) hf ha hb hK hw] with t h₁ h₂ ht
  rw [Pi.sub_apply,← integral_sub h₁ h₂]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb' hW)
  rw [← integral_const_mul]
  exact integral_mono_ae (h₁.sub h₂) (hi.const_mul _) (ht.mono fun q hq => by
    exact sub_le_iff_le_add'.mpr hq)

theorem band_arithmetic {B L R U X Y J : ℝ}
    (hK : 3 ≤ K) (hl : 0 < l)
    (hv : A^3*H^2 ≤ B) (h₀ : (K-1)*B ≤ L) (h₁ : R ≤ B + U/l)
    (he : R-L = X+Y) (hx : -X ≤ T*(W*(18*A^2*H^2)))
    (hy : -Y ≤ T*(24*A^2*H^2*J)) (ht : T*(18*W+24*J) ≤ (K-3)*A) :
    l*(A^3*H^2) ≤ U := by
  have h := mul_le_mul_of_nonneg_right ht
    (mul_nonneg (sq_nonneg A) (sq_nonneg H))
  have hd := mul_le_mul_of_nonneg_left hv (show 0 ≤ K-2 by linarith)
  rw [mul_comm l,← le_div_iff₀ hl]
  linarith only [h,hd,h₀,h₁,he,hx,hy]

theorem band_distance (hf : OnInterval T α p P f) (hT : 0 ≤ T)
    (hp : 6 < p) (hP : 0 ≤ P) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hA : 1 ≤ A) (hwidth : H ∈ Ioc (0:ℝ) A) (hK : 3 ≤ K) (hl : 0 < l) (hb : ∀ e, 0 < b e)
    (hw : W = K ∨ (α < 1 ∧ W = -log (1-α)))
    (hbl : ∀ e ∈ shellBand A, l ≤ b e) (hbar : ∀ e ∈ shellBand A, barometric m 1 1 e ≤ b e)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, horizontal H v → energy 1 x v ∈ shellBand A →
      exp K * b (energy 1 x v) ≤ f 0 x v)
    (ht : T*(18*W+24*momentBudget f m) ≤ (K-3)*A)
    (h : Transport (bandField A H K b f) (bandSource A H K b f) T) :
    l*(A^3*H^2) ≤ bandNorm A H f m T := by
  have hk : 0 ≤ K := by linarith
  obtain ⟨hi,hvol,-⟩ := band_volume hA hwidth
  have h₁ := band_initial hb hi h.initial h₀ h.field
  have h₂ := band_final hf hT hp hP hb hk hl hi h.final hbl hbar
  have h₃ := wall_total hf hT ha hb hk hw hA hwidth h
  have h₄ := band_loss hf hT hp hP ha hm hH hA hwidth hb hk h.forcing
  rw [← neg_sub] at h₃
  exact band_arithmetic hK hl hvol h₁ h₂ h.green h₃ h₄ ht

end
end Column.HTheorem
