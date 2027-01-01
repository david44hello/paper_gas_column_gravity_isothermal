-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

/-- The barometric density at unit gravity and temperature. -/
private theorem hot_density (m E : ℝ) :
    barometric m 1 1 E = factor m * exp (-E) := by
  simp only [barometric, factor, mul_one, div_one]

/-- A multiple of the squared scale pays for the exponent. -/
private theorem hot_length {β D : ℝ} (hβ : β < 1) :
    ∃ L : ℝ, 1 ≤ L ∧ D+4 ≤ (1-β)*L^2 := by
  have hb : 0 < 1-β := by linarith
  refine ⟨max 1 ((D+4)/(1-β)), le_max_left _ _, ?_⟩
  set L := max 1 ((D+4)/(1-β))
  have h1 : 1 ≤ L := le_max_left _ _
  have h2 : (D+4)/(1-β) ≤ L := le_max_right _ _
  have h3 : D+4 ≤ L*(1-β) := (div_le_iff₀ hb).1 h2
  have h4 : L ≤ L^2 := by nlinarith
  have h5 : (1-β)*L ≤ (1-β)*L^2 := mul_le_mul_of_nonneg_left h4 hb.le
  linarith

/-- The time scales are powers of the cube root. -/
private theorem hot_scales {t : ℝ} (ht : 1 ≤ t) :
    ∃ R : ℝ, 1 ≤ R ∧ t^((2:ℝ)/3) = R^2 ∧ t = R^3 := by
  have h0 : 0 ≤ t := by linarith
  refine ⟨t^((1:ℝ)/3), one_le_rpow ht (by norm_num), ?_, ?_⟩
  · rw [← rpow_natCast, ← rpow_mul h0]
    norm_num
  · rw [← rpow_natCast, ← rpow_mul h0]
    norm_num

/-- The exponential of the time scale is eventually small. -/
private theorem hot_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, exp (-t^((2:ℝ)/3)) ≤ δ := by
  have h : Tendsto (fun t : ℝ => t^((2:ℝ)/3)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  exact (tendsto_exp_neg_atTop_nhds_zero.comp h).eventually (Iic_mem_nhds hδ)

/-- The flight length is covered by the slope. -/
private theorem hot_time {D L R : ℝ} (hD : 0 ≤ D) (hL : 1 ≤ L) (hR : 1 ≤ R) :
    R^3*D ≤ ((D+3)*R^2-3)*(L*R) := by
  have hR0 : 0 ≤ R := by linarith
  have h1 : 1 ≤ R^2 := one_le_pow₀ hR
  have h2 : D*R^2 ≤ (D+3)*R^2-3 := by linarith
  have h3 : R ≤ L*R := le_mul_of_one_le_left hR0 hL
  calc R^3*D = (D*R^2)*R := by ring
    _ ≤ ((D+3)*R^2-3)*(L*R) :=
      mul_le_mul h2 h3 hR0 ((mul_nonneg hD (sq_nonneg R)).trans h2)

/-- The lowest density in the strip pays for the lower bound. -/
private theorem hot_mass {F v L R : ℝ} (hF : 0 < F) (hv : 0 < v)
    (hA : 1 ≤ L*R) (hs : exp (-R^2) ≤ F*v) :
    exp (-(4*L^2+1)*R^2) ≤ F*exp (-(4*(L*R)^2))*(v*(L*R)^3) := by
  have h1 : 1 ≤ (L*R)^3 := one_le_pow₀ hA
  have he : 0 < exp (-(4*(L*R)^2)) := exp_pos _
  have h2 : 0 ≤ exp (-(4*(L*R)^2))*(F*v) := by positivity
  calc exp (-(4*L^2+1)*R^2) = exp (-(4*(L*R)^2))*exp (-R^2) := by
        rw [← exp_add]
        congr 1
        ring
    _ ≤ exp (-(4*(L*R)^2))*(F*v) := mul_le_mul_of_nonneg_left hs he.le
    _ ≤ exp (-(4*(L*R)^2))*(F*v)*(L*R)^3 := le_mul_of_one_le_right h2 h1
    _ = F*exp (-(4*(L*R)^2))*(v*(L*R)^3) := by ring

/-- The initial Gaussian dominates the raised equilibrium. -/
private theorem hot_upper {β c D F L R E : ℝ} (hβ : β < 1) (hF : 0 < F)
    (hL : D+4 ≤ (1-β)*L^2) (hs : exp (-R^2) ≤ c/F) (hE : (L*R)^2 ≤ E) :
    exp ((D+3)*R^2)*(F*exp (-E)) ≤ c*exp (-β*E) := by
  have h1 : (D+4)*R^2 ≤ ((1-β)*L^2)*R^2 :=
    mul_le_mul_of_nonneg_right hL (sq_nonneg R)
  have h2 : (1-β)*(L*R)^2 ≤ (1-β)*E :=
    mul_le_mul_of_nonneg_left hE (by linarith)
  have h3 : (D+3)*R^2 + -E ≤ -R^2 + -β*E := by nlinarith
  have h4 : exp (-R^2)*F ≤ c := (le_div_iff₀ hF).1 hs
  calc exp ((D+3)*R^2)*(F*exp (-E)) = F*exp ((D+3)*R^2 + -E) := by
        rw [exp_add]
        ring
    _ ≤ F*exp (-R^2 + -β*E) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.2 h3) hF.le
    _ = (exp (-R^2)*F)*exp (-β*E) := by
        rw [exp_add]
        ring
    _ ≤ c*exp (-β*E) := mul_le_mul_of_nonneg_right h4 (exp_pos _).le

theorem tune_hot {β c m D : ℝ} (hβ : β < 1) (hc : 0 < c) (hm : 0 < m)
    (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∃ A K l : ℝ,
      1 ≤ A ∧ 3 ≤ K ∧ 0 < l ∧ t*D ≤ (K-3)*A ∧
        exp (-C*t^((2:ℝ)/3)) ≤ l*(A^3*(1:ℝ)^2) ∧
        ∀ E ∈ shellBand A, l ≤ barometric m 1 1 E ∧
          exp K*barometric m 1 1 E ≤ c*exp (-β*E) := by
  obtain ⟨L, hL, hLD⟩ := hot_length (D := D) hβ
  have hF : 0 < factor m := factor_pos hm
  have hv : (0:ℝ) < 1 := zero_lt_one
  refine ⟨4*L^2+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), hot_small (mul_pos hF hv),
    hot_small (div_pos hc hF)] with t ht hs hs'
  obtain ⟨R, hR, hU, hT⟩ := hot_scales ht
  rw [hU] at hs hs' ⊢
  have hA : 1 ≤ L*R := one_le_mul_of_one_le_of_one_le hL hR
  have hR2 : 1 ≤ R^2 := one_le_pow₀ hR
  refine ⟨L*R, (D+3)*R^2, factor m*exp (-(4*(L*R)^2)), hA, ?_,
    mul_pos hF (exp_pos _), ?_, by simpa only [one_pow,mul_one,one_mul] using hot_mass hF hv hA hs, ?_⟩
  · have h := mul_nonneg hD (sq_nonneg R)
    linarith
  · rw [hT]
    exact hot_time hD hL hR
  · intro E hE
    have hE' : (L*R)^2 ≤ E ∧ E ≤ 4*(L*R)^2 := hE
    rw [hot_density]
    refine ⟨?_, hot_upper hβ hF hLD hs' hE'.1⟩
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg hE'.2)) hF.le

end
end Column.HTheorem
