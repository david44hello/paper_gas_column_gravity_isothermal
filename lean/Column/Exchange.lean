-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.Tactic
@[expose] public section

/-!
# Change of variables at a hard-sphere collision
Adapted from Geometry/Exchange.lean of *Between Walls of Any Two Temperatures*
and the velocity part of its Definitions.lean.
-/
namespace Column.Stability
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Unit sphere `𝕊² ⊂ ℝ³`. -/
noncomputable abbrev Sphere2 := Metric.sphere (0 : Vec3) 1

/-- Standard surface area measure on `𝕊²` (total mass `4π`, via `Measure.toSphere`). -/
noncomputable def sphereArea : Measure Sphere2 :=
  (volume : Measure Vec3).toSphere

/-- Uniform probability measure `dσ` on `𝕊²` (total mass `1`). -/
noncomputable def sphereProb : Measure Sphere2 :=
  (sphereArea Set.univ)⁻¹ • sphereArea

/-- Scalar Japanese bracket `⟨r⟩ = (1 + r²)^{1/2}`. -/
noncomputable def angR (r : ℝ) : ℝ :=
  Real.sqrt (1 + r ^ 2)

/-- Velocity Japanese bracket `⟨v⟩ = (1 + |v|²)^{1/2}`. -/
noncomputable def ang (v : Vec3) : ℝ :=
  angR ‖v‖

/-- Standard basis vector `e_i ∈ ℝ³`. -/
noncomputable def stdBasis (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Post-collisional velocity `v' = (v + w)/2 + (|v - w|/2) σ`. -/
noncomputable def vPost (v w σ : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • σ

/-- Post-collisional partner velocity `w' = (v + w)/2 - (|v - w|/2) σ`. -/
noncomputable def wPost (v w σ : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • σ

/-- Hard-sphere gain operator `Q⁺(g, h)(v) = ∫_{ℝ³ × 𝕊²} |v - w| g(v') h(w') dw dσ`. -/
noncomputable def Qplus (g h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ∫ σ : Sphere2,
    ‖v - w‖ * (g (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb

/-- Collision frequency `ν_g(v) = ∫_{ℝ³} |v - w| g(w) dw`. -/
noncomputable def nu (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ‖v - w‖ * g w

/-- Extended-real collision frequency `ν_g(v) ∈ [0, ∞]`. -/
noncomputable def nuENN (g : Vec3 → ℝ) (v : Vec3) : ℝ≥0∞ :=
  ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * g w)

/-- Hard-sphere collision operator `Q(g, g) = Q⁺(g, g) - g ν_g`. -/
noncomputable def Q (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  Qplus g g v - g v * nu g v

lemma vPost_add_wPost (v w σ : Vec3) :
    vPost v w σ + wPost v w σ = v + w := by
  unfold vPost wPost
  rw [add_add_sub_cancel, ← two_smul ℝ ((1 / 2 : ℝ) • (v + w)), smul_smul]
  norm_num

lemma norm_sq_vPost_add_wPost (v w : Vec3) (σ : Sphere2) :
    ‖vPost v w σ.1‖ ^ 2 + ‖wPost v w σ.1‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have hσ : ‖σ.1‖ = 1 := by
    simp [Sphere2]
  unfold vPost wPost
  rw [norm_add_sq_real, norm_sub_sq_real]
  have h1 : ‖(1 / 2 : ℝ) • (v + w)‖ ^ 2 = (1 / 4 : ℝ) * ‖v + w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  have h2 : ‖(‖v - w‖ / 2) • σ.1‖ ^ 2 = (1 / 4 : ℝ) * ‖v - w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hσ, mul_one]
    ring
  have hpar := parallelogram_law_with_norm ℝ v w
  linarith

lemma sphereArea_univ_ne_zero : sphereArea Set.univ ≠ 0 := by
  unfold sphereArea
  rw [Measure.toSphere_apply_univ]
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Vec3) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  exact mul_ne_zero (by simp) (ne_of_gt hpos)

lemma sphereArea_univ_ne_top : sphereArea Set.univ ≠ ⊤ := by
  unfold sphereArea
  exact measure_ne_top _ _

instance instIsProbabilityMeasureSphereProb : IsProbabilityMeasure sphereProb where
  measure_univ := by
    unfold sphereProb
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel sphereArea_univ_ne_zero
      sphereArea_univ_ne_top]

lemma ang_pos (v : Vec3) : 0 < ang v := by
  unfold ang angR
  positivity

lemma one_le_ang (v : Vec3) : 1 ≤ ang v := by
  unfold ang angR
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖v‖])

lemma norm_le_ang (v : Vec3) : ‖v‖ ≤ ang v := by
  unfold ang angR
  have h1 : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 := by linarith
  calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt h1

instance : IsFiniteMeasure sphereArea := by unfold sphereArea; infer_instance

/-- Center-of-mass + spherical-coordinate velocity-exchange symmetry for the hard-sphere collision
measure: `(v, w, σ) ↦ (v', w', σ')` preserves `|v - w| dv dw dσ`. -/
theorem collision_exchange_lintegral
    (F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞)
    (hF : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2)) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb) := by
  -- Express any integral of this form in center-of-mass `(c, r, ω, σ)` coordinates:
  -- `v = c + (r/2) ω`, `w = c - (r/2) ω`, `v' = c + (r/2) σ`, `w' = c - (r/2) σ`.
  have hrewrite : ∀ (G : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞),
      Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => G p.1.1 p.1.2 p.2.1 p.2.2) →
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
      (sphereArea Set.univ)⁻¹ *
        ∫⁻ c : Vec3, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) *
          (∫⁻ ω : Sphere2, ∫⁻ σ : Sphere2,
            G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
              (c + (r / 2) • σ.1) (c - (r / 2) • σ.1)
            ∂sphereArea ∂sphereArea) := by
    intro G hG
    have hG_meas : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal ‖p.1.1 - p.1.2‖ *
          G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) := by
      have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖p.1.1 - p.1.2‖) := by
        fun_prop
      have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG.comp h2)
    -- Step 1: For fixed `v`, substitute `u = v - w` (`w = v - u`)
    have hstep1 : ∀ v : Vec3,
        (∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
        ∫⁻ u : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb := by
      intro v
      rw [← lintegral_sub_left_eq_self (fun w : Vec3 => ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) v]
      congr 1; ext u; simp
    simp_rw [hstep1]
    -- Step 2: Swap `v` and `u`
    have hmeas_vu : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖p.2‖ *
          G p.1 (p.1 - p.2) (vPost p.1 (p.1 - p.2) σ.1) (wPost p.1 (p.1 - p.2) σ.1) ∂sphereProb) := by
      have hm : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖p.1.2‖ *
            G p.1.1 (p.1.1 - p.1.2)
              (vPost p.1.1 (p.1.1 - p.1.2) p.2.1)
              (wPost p.1.1 (p.1.1 - p.1.2) p.2.1)) := by
        have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖p.1.2‖) := by fun_prop
        have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
            ((p.1.1, p.1.1 - p.1.2),
              (vPost p.1.1 (p.1.1 - p.1.2) p.2.1, wPost p.1.1 (p.1.1 - p.1.2) p.2.1))) := by
          unfold vPost wPost; fun_prop
        exact h1.mul (hG.comp h2)
      exact hm.lintegral_prod_right'
    rw [lintegral_lintegral_swap hmeas_vu.aemeasurable]
    -- Step 3: For fixed `u`, substitute `v = c + (1/2) • u`
    have hstep3 : ∀ u : Vec3,
        (∫⁻ v : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb) =
        ∫⁻ c : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb := by
      intro u
      rw [← lintegral_add_right_eq_self (fun v : Vec3 => ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb)
          ((1 / 2 : ℝ) • u)]
      congr 1; ext c
      have h1 : c + (1 / 2 : ℝ) • u - u = c - (1 / 2 : ℝ) • u := by ext i; simp; ring
      have hsum : (1 / 2 : ℝ) • (c + (1 / 2 : ℝ) • u + (c - (1 / 2 : ℝ) • u)) = c := by
        ext i; simp; ring
      have hdiff : c + (1 / 2 : ℝ) • u - (c - (1 / 2 : ℝ) • u) = u := by ext i; simp; ring
      have h2 : vPost (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) =
          fun σ => c + (‖u‖ / 2) • σ := by
        funext σ; unfold vPost; rw [hsum, hdiff]
      have h3 : wPost (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) =
          fun σ => c - (‖u‖ / 2) • σ := by
        funext σ; unfold wPost; rw [hsum, hdiff]
      simp only [h1, h2, h3]
    simp_rw [hstep3]
    -- Step 4: Swap `u` and `c`, then convert `u` to spherical coordinates `(ω, r)`
    have hmeas_uc : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖p.1‖ *
          G (p.2 + (1 / 2 : ℝ) • p.1) (p.2 - (1 / 2 : ℝ) • p.1)
            (p.2 + (‖p.1‖ / 2) • σ.1) (p.2 - (‖p.1‖ / 2) • σ.1) ∂sphereProb) := by
      have hm : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖p.1.1‖ *
            G (p.1.2 + (1 / 2 : ℝ) • p.1.1) (p.1.2 - (1 / 2 : ℝ) • p.1.1)
              (p.1.2 + (‖p.1.1‖ / 2) • p.2.1) (p.1.2 - (‖p.1.1‖ / 2) • p.2.1)) := by
        have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖p.1.1‖) := by fun_prop
        have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
            ((p.1.2 + (1 / 2 : ℝ) • p.1.1, p.1.2 - (1 / 2 : ℝ) • p.1.1),
              (p.1.2 + (‖p.1.1‖ / 2) • p.2.1, p.1.2 - (‖p.1.1‖ / 2) • p.2.1))) := by fun_prop
        exact h1.mul (hG.comp h2)
      exact hm.lintegral_prod_right'
    rw [lintegral_lintegral_swap hmeas_uc.aemeasurable]
    have hsph : ∀ c : Vec3,
        (∫⁻ u : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb) =
        (sphereArea Set.univ)⁻¹ *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) *
            (∫⁻ ω : Sphere2, ∫⁻ σ : Sphere2,
              G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
                (c + (r / 2) • σ.1) (c - (r / 2) • σ.1)
              ∂sphereArea ∂sphereArea) := by
      intro c
      have hzero : (volume : Measure Vec3) ({0} : Set Vec3) = 0 := measure_singleton 0
      let Φ : Vec3 → ℝ≥0∞ := fun u =>
        ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb
      have hcompl : (∫⁻ u : Vec3, Φ u) =
          ∫⁻ u : ({(0 : Vec3)}ᶜ : Set Vec3), Φ u.1
            ∂((volume : Measure Vec3).comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton 0).compl Φ]
        rw [← lintegral_add_compl _ (measurableSet_singleton (0 : Vec3))]
        simp [hzero]
      rw [hcompl]
      have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Vec3)
      have hdim : Module.finrank ℝ Vec3 - 1 = 2 := by simp [Vec3]
      rw [hdim] at hmp
      let e := homeomorphUnitSphereProd Vec3
      have heq :
          (∫⁻ u : ({(0 : Vec3)}ᶜ : Set Vec3), Φ u.1
            ∂((volume : Measure Vec3).comap Subtype.val)) =
          ∫⁻ p : Sphere2 × Ioi (0 : ℝ), Φ (p.2.1 • p.1.1)
            ∂(sphereArea.prod (Measure.volumeIoiPow 2)) := by
        unfold sphereArea
        rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
        congr 1; ext u
        have hsmul : (e u).2.1 • (e u).1.1 = u.1 := congrArg Subtype.val (e.symm_apply_apply u)
        rw [hsmul]
      rw [heq]
      have hΦ_meas : Measurable Φ := by
        have hm : Measurable (fun p : Vec3 × Sphere2 =>
            ENNReal.ofReal ‖p.1‖ *
              G (c + (1 / 2 : ℝ) • p.1) (c - (1 / 2 : ℝ) • p.1)
                (c + (‖p.1‖ / 2) • p.2.1) (c - (‖p.1‖ / 2) • p.2.1)) := by
          have h1 : Measurable (fun p : Vec3 × Sphere2 => ENNReal.ofReal ‖p.1‖) := by fun_prop
          have h2 : Measurable (fun p : Vec3 × Sphere2 =>
              ((c + (1 / 2 : ℝ) • p.1, c - (1 / 2 : ℝ) • p.1),
                (c + (‖p.1‖ / 2) • p.2.1, c - (‖p.1‖ / 2) • p.2.1))) := by fun_prop
          exact h1.mul (hG.comp h2)
        exact hm.lintegral_prod_right'
      have hcomp_meas : Measurable (fun p : Sphere2 × Ioi (0 : ℝ) => Φ (p.2.1 • p.1.1)) :=
        hΦ_meas.comp (measurable_snd.subtypeVal.smul measurable_fst.subtypeVal)
      rw [lintegral_prod_symm (fun p : Sphere2 × Ioi (0 : ℝ) => Φ (p.2.1 • p.1.1)) hcomp_meas.aemeasurable]
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
      · simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ 2) * ∫⁻ ω : Sphere2, Φ (r • ω.1) ∂sphereArea)]
        rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr0 : 0 < r := hr
        have hinner : ∀ ω : Sphere2,
            Φ (r • ω.1) = (sphereArea Set.univ)⁻¹ * (ENNReal.ofReal r *
              ∫⁻ σ : Sphere2,
                G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
                  (c + (r / 2) • σ.1) (c - (r / 2) • σ.1) ∂sphereArea) := by
          intro ω
          have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
          have hnorm : ‖r • ω.1‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr0), hω, mul_one]
          have hsmul : (1 / 2 : ℝ) • (r • ω.1) = (r / 2) • ω.1 := by
            rw [smul_smul]; congr 1; ring
          dsimp only [Φ]
          unfold sphereProb
          rw [lintegral_smul_measure]
          simp only [hnorm, hsmul, smul_eq_mul]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hr3 : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal r = ENNReal.ofReal (r ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← pow_succ]
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ 2)) (sphereArea Set.univ)⁻¹,
          mul_assoc (sphereArea Set.univ)⁻¹, ← mul_assoc (ENNReal.ofReal (r ^ 2)), hr3]
      · fun_prop
      · exact hcomp_meas.lintegral_prod_left'
    simp_rw [hsph]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero)]
  -- Apply `hrewrite` to both `F` and `F_swap`, then swap `ω` and `σ`!
  let Fswap : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun v w v' w' => F v' w' v w
  have hFswap : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => Fswap p.1.1 p.1.2 p.2.1 p.2.2) :=
    hF.comp (measurable_snd.prodMk measurable_fst)
  rw [hrewrite F hF, hrewrite Fswap hFswap]
  congr 1; congr 1; ext c; congr 1; ext r; congr 1
  have hm : Measurable (fun p : Sphere2 × Sphere2 =>
      F (c + (r / 2) • p.1.1) (c - (r / 2) • p.1.1)
        (c + (r / 2) • p.2.1) (c - (r / 2) • p.2.1)) := by
    have h1 : Measurable (fun p : Sphere2 × Sphere2 =>
        ((c + (r / 2) • p.1.1, c - (r / 2) • p.1.1),
          (c + (r / 2) • p.2.1, c - (r / 2) • p.2.1))) := by fun_prop
    exact hF.comp h1
  exact lintegral_lintegral_swap hm.aemeasurable

end Column.Stability
