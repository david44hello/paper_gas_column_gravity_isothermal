-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient Column.Units Versions ReturnUnits

/-- The relative density is homogeneous of degree one. -/
private lemma relative_homogeneous {A : ℝ} (hA : 0 < A) (y z : ℝ) :
    relativeDensity (A*y) (A*z) = A * relativeDensity y z := by
  unfold relativeDensity
  rw [mul_div_mul_left y z hA.ne']
  ring

/-- Dilation of the velocity, for arbitrary nonnegative functions. -/
private lemma velocity_change {b : ℝ} (hb : 0 < b) (F : V → ℝ≥0∞) :
    (∫⁻ v : V, F (b • v)) = ENNReal.ofReal (b^3)⁻¹ * ∫⁻ v : V, F v := by
  have he : MeasurableEmbedding (fun v : V => b • v) :=
    measurableEmbedding_const_smul₀ hb.ne'
  have hd : Module.finrank ℝ V = 3 := finrank_euclideanSpace_fin
  have hm : Measure.map (fun v : V => b • v) (volume : Measure V) =
      ENNReal.ofReal (b^3)⁻¹ • (volume : Measure V) := by
    have h := Measure.map_addHaar_smul (volume : Measure V) hb.ne'
    rw [hd, abs_of_pos (inv_pos.mpr (pow_pos hb 3))] at h
    exact h
  calc (∫⁻ v : V, F (b • v))
      = ∫⁻ v : V, F v ∂(Measure.map (fun v : V => b • v) (volume : Measure V)) :=
        (he.lintegral_map F).symm
    _ = ENNReal.ofReal (b^3)⁻¹ * ∫⁻ v : V, F v := by
        rw [hm, lintegral_smul_measure, smul_eq_mul]

/-- Dilation of the height, for arbitrary nonnegative functions. -/
private lemma height_change {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (0:ℝ), F (a*x)) =
      ENNReal.ofReal a⁻¹ * ∫⁻ x in Ioi (0:ℝ), F x := by
  have he : MeasurableEmbedding (fun x : ℝ => a • x) :=
    measurableEmbedding_const_smul₀ ha.ne'
  calc (∫⁻ x in Ioi (0:ℝ), F (a*x))
      = ∫⁻ x in Ioi (0:ℝ), F (a • x) :=
        lintegral_congr fun x => by rw [smul_eq_mul]
    _ = ∫⁻ x, F x ∂(Measure.map (fun x : ℝ => a • x)
          (volume.restrict (Ioi (0:ℝ)))) := (he.lintegral_map F).symm
    _ = ENNReal.ofReal a⁻¹ * ∫⁻ x in Ioi (0:ℝ), F x := by
        rw [height_measure ha, lintegral_smul_measure, smul_eq_mul]

/-- The factor of the density cancels the Jacobian of both dilations. -/
private lemma nested_change {g b : ℝ} (hg : 0 < g) (hb : 0 < b) (H : ℝ → V → ℝ≥0∞) :
    (∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V,
      ENNReal.ofReal (b^5/g) * H (b^2/g*x) (b • v)) =
      ∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, H x v := by
  have hA : 0 < b^5/g := div_pos (pow_pos hb 5) hg
  have ha : 0 < b^2/g := div_pos (pow_pos hb 2) hg
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, velocity_change hb]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    height_change ha (fun x => ∫⁻ v : V, H x v),← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul hA.le,← ENNReal.ofReal_mul (by positivity),
    show b^5/g * (b^3)⁻¹ * (b^2/g)⁻¹ = 1 by field_simp,ENNReal.ofReal_one,one_mul]

theorem scale_moment {g b : ℝ} (hg : 0 < g) (hb : 0 < b) (f : Gas) (m t : ℝ)
    (W : ℝ → ℝ) :
    moment (convertGas g b f) 1 1 m (g*t/b) W =
      moment f g (b^2) m t (fun E => W (E/b^2)) := by
  have hA : 0 < b^5/g := by positivity
  let H := fun x v => ENNReal.ofReal (W (energy g x v/b^2) *
    |f t x v - barometric m g (b^2) (energy g x v)|)
  refine Eq.trans ?_ (nested_change hg hb H)
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro v
  unfold H convertGas velocity
  rw [time_eq hg hb,energy_scale hg hb,← target_scale hg hb,← mul_sub,
    abs_mul,abs_of_pos hA,mul_left_comm,ENNReal.ofReal_mul hA.le]

private lemma entropy_point {g b : ℝ} (hg : 0 < g) (hb : 0 < b) (f : Gas) (m : ℝ)
    (z : Point) :
    relativeDensity (val (convertGas g b f) 0 z)
        (barometric m 1 1 (energy 1 z.1 z.2)) =
      expand g b (fun w : Point => relativeDensity (val f 0 w)
        (barometric m g (b^2) (energy g w.1 w.2))) z := by
  have hA : 0 < b^5/g := div_pos (pow_pos hb 5) hg
  have hv : val (convertGas g b f) 0 z = b^5/g * f 0 (b^2/g*z.1) (b • z.2) := by
    change b^5/g * f ((b/g)*0) (b^2/g*z.1) (b • z.2) =
      b^5/g * f 0 (b^2/g*z.1) (b • z.2)
    rw [mul_zero]
  change relativeDensity (val (convertGas g b f) 0 z)
      (barometric m 1 1 (energy 1 z.1 z.2)) =
    b^5/g * relativeDensity (f 0 (b^2/g*z.1) (b • z.2))
      (barometric m g (b^2) (energy g (b^2/g*z.1) (b • z.2)))
  rw [hv, ← target_scale hg hb m z.1 z.2, relative_homogeneous hA]

theorem scale_entropy {g b : ℝ} (hg : 0 < g) (hb : 0 < b) (f : Gas) (m : ℝ) :
    entropy (convertGas g b f) m 0 =
      (∫⁻ z : Point, ENNReal.ofReal (relativeDensity (val f 0 z)
        (barometric m g (b^2) (energy g z.1 z.2))) ∂space) := by
  have h : (∫⁻ z : Point, ENNReal.ofReal (relativeDensity (val (convertGas g b f) 0 z)
        (barometric m 1 1 (energy 1 z.1 z.2))) ∂space) =
      ∫⁻ z : Point, ENNReal.ofReal (expand g b (fun w : Point =>
        relativeDensity (val f 0 w)
          (barometric m g (b^2) (energy g w.1 w.2))) z) ∂space :=
    lintegral_congr fun z => congrArg ENNReal.ofReal (entropy_point hg hb f m z)
  exact h.trans (expand_mass hg hb (fun w : Point =>
    relativeDensity (val f 0 w) (barometric m g (b^2) (energy g w.1 w.2))))

theorem scale_comparison {g b : ℝ} (hg : 0 < g) (hb : 0 < b) (f : Gas) (m t : ℝ) :
    comparison (convertGas g b f) 1 1 m (g*t/b) = comparison f g (b^2) m t := by
  have h := scale_moment hg hb f m t (fun _ => 1)
  simpa only [comparison,physicalDistance,moment,one_mul] using congrArg ENNReal.toReal h

end
end Column.HTheorem
