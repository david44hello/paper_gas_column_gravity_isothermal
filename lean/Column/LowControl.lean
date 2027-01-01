-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions

@[expose] public section
namespace Column.Weights
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {m q R D T t B : ℝ} {W : Weight}

/-- A single scale H at the end of the time window bounds the weight
on bounded energies and gives a lower bound throughout the window. -/
def slow (W : Weight) (q : ℝ) :=
  ∀ R : ℝ, 1 ≤ R → ∃ D : ℝ, 1 ≤ D ∧ ∀ T : ℝ, 1 ≤ T →
    ∀ᶠ t : ℝ in atTop, ∃ H : ℝ, 0 < H ∧
      (∀ r ∈ Icc (1:ℝ) R, W t r ≤ D*H) ∧
      ∀ s ∈ Icc (t-T) t, ∀ r : ℝ, 1 ≤ r → H * r^q ≤ D * W s r

theorem radius_ge : ∀ᵐ z ∂space, 1 ≤ radius z := by
  have hx : ∀ᵐ z ∂space, 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hx] with z hz
  have he : 0 ≤ energy 1 z.1 z.2 := by unfold energy; positivity
  unfold radius
  exact Real.one_le_sqrt.mpr (by linarith)

theorem contract_low (hl : low f m q) (hs : slow W q) (hR : 1 ≤ R) :
    ∀ᶠ t : ℝ in atTop, ∀ B : ℝ, 0 < B → controls f m W t B →
      ∀ᵐ z ∂space, radius z ≤ R → W t (radius z)*error f m t z ≤ (1/2:ℝ)*B := by
  obtain ⟨D,hD,hscale⟩ := hs R hR
  have hD' : 0 < D := by linarith
  have hε : 1/(2*D^2) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith)⟩
  obtain ⟨T,a,hT,ha,h⟩ := hl R hR _ hε
  filter_upwards [hscale T hT,eventually_ge_atTop (a+T)] with t ht ht' B hB hc
  obtain ⟨H,hH,hhi,hlo⟩ := ht
  have hw : ∀ s ∈ Icc (t-T) t, ∀ᵐ z ∂space, radius z^q*error f m s z ≤ D*B/H := by
    intro s hst
    filter_upwards [radius_ge,hc s ⟨by linarith [hst.1],hst.2⟩] with z hz hh
    rw [le_div_iff₀ hH,mul_comm _ H,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hlo s hst _ hz) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh hD'.le
  filter_upwards [radius_ge,h t ht' (D*B/H) (by positivity) hw] with z hz hh hr
  refine (mul_le_mul (hhi _ ⟨hz,hr⟩) (hh hr) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

end
end Column.Weights
