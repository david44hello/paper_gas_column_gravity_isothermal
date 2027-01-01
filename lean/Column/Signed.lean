-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Exchange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
@[expose] public section

/-!
# Stability in velocity
The signed collision integral calculation of Walls/Unique.lean in
*Between Walls of Any Two Temperatures*, adapted to a smooth, decreasing
velocity weight at a single wall.
-/
namespace Column.Stability
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

abbrev Phase := ℝ × Vec3

noncomputable def uqA (v : Vec3) : ℝ := 1 + ‖v‖ ^ 2

lemma uq_ang (v : Vec3) : ang v = Real.sqrt (1 + ‖v‖ ^ 2) := by
  rfl

lemma uq_ang_sq (v : Vec3) : ang v ^ 2 = uqA v := by
  rw [uq_ang, Real.sq_sqrt (by positivity)]
  rfl

lemma uq_ang_pos (v : Vec3) : 0 < ang v := by
  rw [uq_ang]
  positivity

lemma uq_one (v : Vec3) : 1 ≤ uqA v := by
  unfold uqA
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma uq_pos (v : Vec3) : 0 < uqA v :=
  lt_of_lt_of_le zero_lt_one (uq_one v)

lemma uq_A_le (v : Vec3) : uqA v ≤ (1 + ‖v‖) ^ 2 := by
  unfold uqA
  nlinarith [norm_nonneg v]

lemma uq_norm_le (v : Vec3) : ‖v‖ ≤ uqA v := by
  unfold uqA
  nlinarith [sq_nonneg (‖v‖ - 1)]

lemma uq_first (v : Vec3) : |v 0| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 3)

lemma uq_A_three (v : Vec3) : uqA v ≤ (1 + ‖v‖) ^ 3 := by
  calc
    uqA v ≤ (1 + ‖v‖) ^ 2 := uq_A_le v
    _ ≤ (1 + ‖v‖) ^ 3 := by
      exact pow_le_pow_right₀ (by linarith [norm_nonneg v]) (by decide)

lemma uq_A_meas : Measurable uqA := by
  unfold uqA
  fun_prop

lemma uq_coord : Measurable (fun v : Vec3 => v 0) := by
  fun_prop

lemma uq_moment {p : ℝ} (hp : 6 < p) :
    Integrable (fun v : Vec3 => (1 + ‖v‖) ^ 3 * ang v ^ (-p)) := by
  have h1 : Integrable (fun v : Vec3 => (1 + ‖v‖) ^ (-(p - 3))) :=
    integrable_one_add_norm (by
      rw [finrank_euclideanSpace, Fintype.card_fin]
      push_cast
      linarith)
  have hm : Measurable (fun v : Vec3 => (1 + ‖v‖) ^ 3 * ang v ^ (-p)) := by
    simp only [uq_ang]
    fun_prop
  refine (h1.const_mul (2 ^ p)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  have ha := one_le_ang v
  have hb := norm_le_ang v
  have hn := norm_nonneg v
  have ha0 := ang_pos v
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 : (1 + ‖v‖) / 2 ≤ ang v := by linarith
  have h3 : ang v ^ (-p) ≤ ((1 + ‖v‖) / 2) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
  have h4 : ((1 + ‖v‖) / 2) ^ (-p) = 2 ^ p * (1 + ‖v‖) ^ (-p) := by
    rw [Real.div_rpow (by positivity) (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  calc
    (1 + ‖v‖) ^ 3 * ang v ^ (-p) ≤
        (1 + ‖v‖) ^ 3 * (2 ^ p * (1 + ‖v‖) ^ (-p)) := by
      rw [← h4]
      gcongr
    _ = 2 ^ p * (1 + ‖v‖) ^ (-(p - 3)) := by
      have h5 : (1 + ‖v‖) ^ (-(p - 3)) =
          (1 + ‖v‖) ^ (3 : ℝ) * (1 + ‖v‖) ^ (-p) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
      rw [h5]
      norm_cast
      ring

lemma uq_decay {p P y : ℝ} {v : Vec3} (h : ang v ^ p * y ≤ P) :
    y ≤ |P| * ang v ^ (-p) := by
  have ha := uq_ang_pos v
  have hb : 0 < ang v ^ p := Real.rpow_pos_of_pos ha _
  rw [Real.rpow_neg ha.le, ← div_eq_mul_inv, le_div_iff₀ hb, mul_comm]
  exact h.trans (le_abs_self P)

noncomputable def uqM (p P : ℝ) : ℝ :=
  |P| * |∫ v : Vec3, (1 + ‖v‖) ^ 3 * ang v ^ (-p)|

lemma uqM_nonneg (p P : ℝ) : 0 ≤ uqM p P := by
  unfold uqM
  positivity

lemma uq_three {p P : ℝ} (hp : 6 < p) {f : Vec3 → ℝ}
    (hf : Measurable f) (hf0 : ∀ v, 0 ≤ f v)
    (hb : ∀ᵐ v : Vec3, ang v ^ p * f v ≤ P) :
    Integrable (fun v : Vec3 => (1 + ‖v‖) ^ 3 * f v) ∧
    (∫ v : Vec3, (1 + ‖v‖) ^ 3 * f v) ≤ uqM p P := by
  have hi := (uq_moment hp).const_mul |P|
  have hle : ∀ᵐ v : Vec3, (1 + ‖v‖) ^ 3 * f v ≤
      |P| * ((1 + ‖v‖) ^ 3 * ang v ^ (-p)) := by
    filter_upwards [hb] with v hv
    calc
      _ ≤ (1 + ‖v‖) ^ 3 * (|P| * ang v ^ (-p)) :=
        mul_le_mul_of_nonneg_left (uq_decay hv) (by positivity)
      _ = _ := by ring
  have hf' : Integrable (fun v : Vec3 => (1 + ‖v‖) ^ 3 * f v) := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards [hle] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (by positivity) (hf0 v))]
    exact hv
  refine ⟨hf', (integral_mono_ae hf' hi hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)

noncomputable def uqSign (y : ℝ) : ℝ :=
  if y < 0 then -1 else 1

lemma uqSign_meas : Measurable uqSign := by
  unfold uqSign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

lemma uqSign_abs (y : ℝ) : |uqSign y| = 1 := by
  unfold uqSign
  split <;> norm_num

lemma uqSign_mul (y : ℝ) : uqSign y * y = |y| := by
  unfold uqSign
  split
  · next h => rw [abs_of_neg h]; ring
  · next h => rw [abs_of_nonneg (le_of_not_gt h), one_mul]
noncomputable def wallBias (s : ℝ) := (1 + Real.exp s)⁻¹
noncomputable def uqH (z : Phase) := wallBias (z.2 0)

lemma uqH_meas : Measurable uqH := by unfold uqH wallBias; fun_prop

lemma uqH_range {z : Phase} (_hz : z.1 ∈ Icc (0 : ℝ) 1) :
    0 ≤ uqH z ∧ uqH z ≤ 1 := by
  unfold uqH wallBias
  exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (z.2 0)])⟩
noncomputable def uqPhi (E : ℝ) (z : Phase) : ℝ :=
  uqA z.2 + E * uqH z

lemma uqPhi_meas (E : ℝ) : Measurable (uqPhi E) := by
  exact (uq_A_meas.comp measurable_snd).add (measurable_const.mul uqH_meas)

lemma uqPhi_range {E : ℝ} (hE : 0 ≤ E) {z : Phase}
    (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    uqA z.2 ≤ uqPhi E z ∧ uqPhi E z ≤ uqA z.2 + E := by
  obtain ⟨h0, h1⟩ := uqH_range hz
  unfold uqPhi
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hE h0)
  · exact add_le_add_right (by simpa using mul_le_mul_of_nonneg_left h1 hE) _

lemma uqPhi_pos {E : ℝ} (hE : 0 ≤ E) {z : Phase}
    (hz : z.1 ∈ Icc (0 : ℝ) 1) : 0 < uqPhi E z :=
  (uq_pos z.2).trans_le (uqPhi_range hE hz).1

lemma uqPhi_bound {E : ℝ} (hE : 0 ≤ E) {z : Phase}
    (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    |uqPhi E z| ≤ (1 + E) * uqA z.2 := by
  rw [abs_of_pos (uqPhi_pos hE hz)]
  have h := mul_le_mul_of_nonneg_left (uq_one z.2) hE
  linarith [(uqPhi_range hE hz).2]

noncomputable def uqTest (E x : ℝ) (f g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  uqPhi E (x, v) * uqSign (f v - g v)

lemma uqTest_meas {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (E x : ℝ) : Measurable (uqTest E x f g) := by
  exact ((uqPhi_meas E).comp (measurable_const.prodMk measurable_id)).mul
    (uqSign_meas.comp (hf.sub hg))

lemma uqTest_bound {E x : ℝ} (hE : 0 ≤ E) (hx : x ∈ Icc (0 : ℝ) 1)
    (f g : Vec3 → ℝ) (v : Vec3) :
    |uqTest E x f g v| ≤ (1 + E) * (1 + ‖v‖) ^ 2 := by
  unfold uqTest
  rw [abs_mul, uqSign_abs, mul_one]
  exact (uqPhi_bound (z := (x, v)) hE hx).trans
    (mul_le_mul_of_nonneg_left (uq_A_le v) (by positivity))

lemma uq_energy (v w : Vec3) (σ : Sphere2) :
    uqA (vPost v w σ.1) + uqA (wPost v w σ.1) = uqA v + uqA w := by
  have hσ : ‖σ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using
        (show σ.1 ∈ Metric.sphere (0 : Vec3) 1 from σ.2)
  simp only [uqA, vPost, wPost, norm_smul, Real.norm_eq_abs, mul_pow,
    div_pow, sq_abs, norm_add_sq_real, norm_sub_sq_real, hσ]
  ring

lemma uq_test_pair {E x : ℝ} (hE : 0 ≤ E) (hx : x ∈ Icc (0 : ℝ) 1)
    (f g : Vec3 → ℝ) (v w : Vec3) (σ : Sphere2) :
    (uqTest E x f g (vPost v w σ.1) + uqTest E x f g (wPost v w σ.1) -
      uqTest E x f g v - uqTest E x f g w) * (f v - g v) ≤
      (2 + 3 * E) * uqA w * |f v - g v| := by
  let d := f v - g v
  let a := uqTest E x f g
  have hb (y : Vec3) : |a y * d| ≤ (uqA y + E) * |d| := by
    dsimp [a, uqTest]
    rw [abs_mul, abs_mul, uqSign_abs, mul_one,
      abs_of_pos (uqPhi_pos (z := (x, y)) hE hx)]
    exact mul_le_mul_of_nonneg_right (uqPhi_range (z := (x, y)) hE hx).2
      (abs_nonneg _)
  have hp (y : Vec3) : a y * d ≤ (uqA y + E) * |d| :=
    (le_abs_self _).trans (hb y)
  have hn (y : Vec3) : -(a y * d) ≤ (uqA y + E) * |d| :=
    (neg_le_abs _).trans (hb y)
  have hv : uqA v * |d| ≤ a v * d := by
    change uqA v * |d| ≤ uqPhi E (x, v) * uqSign d * d
    rw [mul_assoc, uqSign_mul]
    exact mul_le_mul_of_nonneg_right (uqPhi_range (z := (x, v)) hE hx).1
      (abs_nonneg _)
  have he := congrArg (fun y : ℝ => y * |d|) (uq_energy v w σ)
  have hw := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (uq_one w) hE) (abs_nonneg d)
  change (a (vPost v w σ.1) + a (wPost v w σ.1) - a v - a w) * d ≤
    (2 + 3 * E) * uqA w * |d|
  change (uqA (vPost v w σ.1) + uqA (wPost v w σ.1)) * |d| =
    (uqA v + uqA w) * |d| at he
  linarith only [hp (vPost v w σ.1), hp (wPost v w σ.1), hn w, hv, he, hw]

lemma uq_speed (v w : Vec3) :
    ‖v - w‖ ≤ 2 * uqA v * (1 + ‖w‖) := by
  have h1 := uq_norm_le v
  have h2 := mul_le_mul_of_nonneg_right (uq_one v) (norm_nonneg w)
  have h3 := uq_pos v
  linarith [norm_sub_le v w, norm_nonneg w]

lemma uq_collision_point {E x : ℝ} (hE : 0 ≤ E)
    (hx : x ∈ Icc (0 : ℝ) 1) {f g : Vec3 → ℝ}
    (hf0 : ∀ v, 0 ≤ f v) (hg0 : ∀ v, 0 ≤ g v) (v w : Vec3) (σ : Sphere2) :
    ‖v - w‖ * ((uqTest E x f g (vPost v w σ.1) +
      uqTest E x f g (wPost v w σ.1) - uqTest E x f g v - uqTest E x f g w) *
        (f v - g v) * (f w + g w)) / 2 ≤
      ((2 + 3 * E) * (uqA v * |f v - g v|)) *
        ((1 + ‖w‖) ^ 3 * (f w + g w)) := by
  have hw := add_nonneg (hf0 w) (hg0 w)
  have hv := uq_pos v
  have hw' := uq_pos w
  calc
    _ ≤ ‖v - w‖ * ((2 + 3 * E) * uqA w * |f v - g v| * (f w + g w)) / 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (uq_test_pair hE hx f g v w σ) hw)
          (norm_nonneg _)) (by norm_num)
    _ ≤ (2 * uqA v * (1 + ‖w‖)) *
        ((2 + 3 * E) * (1 + ‖w‖) ^ 2 * |f v - g v| * (f w + g w)) / 2 := by
      have hs := uq_speed v w
      have ha := uq_A_le w
      gcongr
    _ = _ := by ring

noncomputable def uqMeasure : Measure ((Vec3 × Vec3) × Sphere2) :=
  ((volume : Measure Vec3).prod volume).prod sphereProb

noncomputable def uqPair (a f : Vec3 → ℝ)
    (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  ‖q.1.1 - q.1.2‖ *
    ((a (vPost q.1.1 q.1.2 q.2.1) + a (wPost q.1.1 q.1.2 q.2.1) -
      a q.1.1 - a q.1.2) * (f q.1.1 * f q.1.2)) / 2

abbrev UqConfig := (Vec3 × Vec3) × Sphere2

noncomputable def uqGain (b : Vec3 → Vec3 → ℝ) (f : Vec3 → ℝ)
    (q : UqConfig) : ℝ :=
  ‖q.1.1 - q.1.2‖ * (b q.1.1 q.1.2 *
    (f (vPost q.1.1 q.1.2 q.2.1) * f (wPost q.1.1 q.1.2 q.2.1)))

noncomputable def uqPost (b : Vec3 → Vec3 → ℝ) (f : Vec3 → ℝ)
    (q : UqConfig) : ℝ :=
  ‖q.1.1 - q.1.2‖ *
    (b (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) *
      (f q.1.1 * f q.1.2))

noncomputable def uqLoss (b : Vec3 → Vec3 → ℝ) (f : Vec3 → ℝ)
    (q : UqConfig) : ℝ :=
  ‖q.1.1 - q.1.2‖ * (b q.1.1 q.1.2 * (f q.1.1 * f q.1.2))

lemma uq_v_meas :
    Measurable (fun q : UqConfig => vPost q.1.1 q.1.2 q.2.1) := by
  unfold vPost
  fun_prop

lemma uq_w_meas :
    Measurable (fun q : UqConfig => wPost q.1.1 q.1.2 q.2.1) := by
  unfold wPost
  fun_prop

lemma uq_tonelli {F : UqConfig → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ q, F q ∂uqMeasure) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F ((v, w), σ) ∂sphereProb := by
  unfold uqMeasure
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_prod _ ?_
  exact (Measurable.lintegral_prod_right' hm).aemeasurable

lemma uq_iterated {F : UqConfig → ℝ} (hi : Integrable F uqMeasure) :
    Integrable (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2, F ((v, w), σ) ∂sphereProb) ∧
    (∫ q, F q ∂uqMeasure) =
      (∫ v : Vec3, ∫ w : Vec3, ∫ σ : Sphere2, F ((v, w), σ) ∂sphereProb) ∧
    (∫ q, F q ∂uqMeasure) =
      (∫ w : Vec3, ∫ v : Vec3, ∫ σ : Sphere2, F ((v, w), σ) ∂sphereProb) := by
  let J := fun p : Vec3 × Vec3 => ∫ σ : Sphere2, F (p, σ) ∂sphereProb
  unfold uqMeasure at hi ⊢
  have hj : Integrable J ((volume : Measure Vec3).prod volume) := by
    exact hi.integral_prod_left
  have hj' : Integrable (fun v : Vec3 => ∫ w : Vec3, J (v, w)) := by
    exact hj.integral_prod_left
  refine ⟨hj', ?_⟩
  rw [integral_prod _ hi]
  constructor
  · exact integral_prod J hj
  · exact integral_prod_symm J hj

lemma uq_swap {F G : UqConfig → ℝ}
    (hi : Integrable F uqMeasure) (hj : Integrable G uqMeasure)
    (he : ∀ (v w : Vec3) (σ : Sphere2), F ((v, w), σ) = G ((w, v), σ)) :
    (∫ q, F q ∂uqMeasure) = ∫ q, G q ∂uqMeasure := by
  rw [(uq_iterated hi).2.1, (uq_iterated hj).2.2]
  simp_rw [he]

lemma uq_exchange {b : Vec3 → Vec3 → ℝ} {f : Vec3 → ℝ}
    (hb : Measurable (Function.uncurry b)) (hf : Measurable f)
    (hi : Integrable (uqPost b f) uqMeasure) :
    Integrable (uqGain b f) uqMeasure ∧
    (∫ q, uqGain b f q ∂uqMeasure) = ∫ q, uqPost b f q ∂uqMeasure := by
  have hG : Measurable (uqGain b f) := by
    exact (measurable_fst.fst.sub measurable_fst.snd).norm.mul
      ((hb.comp measurable_fst).mul ((hf.comp uq_v_meas).mul (hf.comp uq_w_meas)))
  have hP : Measurable (uqPost b f) := by
    exact (measurable_fst.fst.sub measurable_fst.snd).norm.mul
      ((hb.comp (uq_v_meas.prodMk uq_w_meas)).mul
        ((hf.comp measurable_fst.fst).mul (hf.comp measurable_fst.snd)))
  have hlin (c : ℝ → ℝ≥0∞) (hc : Measurable c)
      (hmul : ∀ r y : ℝ, 0 ≤ r → c (r * y) = ENNReal.ofReal r * c y) :
      (∫⁻ q, c (uqGain b f q) ∂uqMeasure) =
        ∫⁻ q, c (uqPost b f q) ∂uqMeasure := by
    have hgm : Measurable (fun q => c (uqGain b f q)) := hc.comp hG
    have hpm : Measurable (fun q => c (uqPost b f q)) := hc.comp hP
    have hs (v w : Vec3) (y : ℝ) :
        c (‖v - w‖ * y) = ENNReal.ofReal ‖v - w‖ * c y :=
      hmul _ _ (norm_nonneg _)
    rw [uq_tonelli hgm, uq_tonelli hpm]
    simp only [uqGain, uqPost, hs]
    refine collision_exchange_lintegral
      (fun v w x y => c (b v w * (f x * f y))) ?_
    exact hc.comp ((hb.comp measurable_fst).mul
      ((hf.comp measurable_snd.fst).mul (hf.comp measurable_snd.snd)))
  have hgi : Integrable (uqGain b f) uqMeasure := by
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    have he := hlin (fun y => ENNReal.ofReal ‖y‖) (by fun_prop) (by
      intro r y hr
      rw [norm_mul, Real.norm_of_nonneg hr, ENNReal.ofReal_mul hr])
    have hfin := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hfin ⊢
    rw [he]
    exact hfin
  have hp := hlin ENNReal.ofReal (by fun_prop) (by
    intro r y hr
    exact ENNReal.ofReal_mul hr)
  have hn := hlin (fun y => ENNReal.ofReal (-y)) (by fun_prop) (by
    intro r y hr
    rw [← mul_neg, ENNReal.ofReal_mul hr])
  refine ⟨hgi, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hgi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, hp, hn]

lemma uq_pair_product {R S : Vec3 → ℝ}
    (hR : Integrable R) (hS : Integrable S) :
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 => R q.1.1 * S q.1.2) uqMeasure ∧
    (∫ q : (Vec3 × Vec3) × Sphere2, R q.1.1 * S q.1.2 ∂uqMeasure) =
      (∫ v, R v) * ∫ w, S w := by
  have hi : Integrable (fun q : Vec3 × Vec3 => R q.1 * S q.2)
      ((volume : Measure Vec3).prod volume) := hR.mul_prod hS
  have hc : Integrable (fun _ : Sphere2 => (1 : ℝ)) sphereProb :=
    integrable_const _
  have hj : Integrable (fun q : (Vec3 × Vec3) × Sphere2 => R q.1.1 * S q.1.2)
      uqMeasure := by
    unfold uqMeasure
    simpa only [mul_one] using hi.mul_prod hc
  refine ⟨hj, ?_⟩
  have he : (∫ q : Vec3 × Vec3, R q.1 * S q.2
      ∂((volume : Measure Vec3).prod volume)) = (∫ v, R v) * ∫ w, S w := by
    rw [integral_prod _ hi]
    simp only [integral_const_mul, integral_mul_const]
  unfold uqMeasure at hj ⊢
  rw [integral_prod _ hj]
  simpa [integral_const, Measure.real] using he

lemma uq_part_int {f a : Vec3 → ℝ} {B : ℝ}
    (hf : Measurable f) (hf0 : ∀ v, 0 ≤ f v)
    (hi : Integrable (fun v : Vec3 => (1 + ‖v‖) ^ 3 * f v))
    (ha : Measurable a) (hB : 0 ≤ B)
    (hab : ∀ v : Vec3, |a v| ≤ B * (1 + ‖v‖) ^ 2)
    {u : UqConfig → Vec3} (hu : Measurable u)
    (hub : ∀ (v w : Vec3) (σ : Sphere2),
      ‖u ((v, w), σ)‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2) :
    Integrable (fun q : UqConfig =>
      ‖q.1.1 - q.1.2‖ * (a (u q) * (f q.1.1 * f q.1.2))) uqMeasure := by
  have hpair := (uq_pair_product hi hi).1
  refine (hpair.const_mul (2 * B)).mono' ?_ ?_
  · exact ((measurable_fst.fst.sub measurable_fst.snd).norm.mul
      ((ha.comp hu).mul
        ((hf.comp measurable_fst.fst).mul (hf.comp measurable_fst.snd)))).aestronglyMeasurable
  · refine Eventually.of_forall ?_
    rintro ⟨⟨v, w⟩, σ⟩
    let y := u ((v, w), σ)
    have hy : ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := hub v w σ
    have hy' : uqA y ≤ uqA v * uqA w := by
      unfold uqA
      nlinarith [mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]
    have hsq : (1 + ‖y‖) ^ 2 ≤
        2 * ((1 + ‖v‖) ^ 2 * (1 + ‖w‖) ^ 2) := by
      calc
        _ ≤ 2 * uqA y := by
          unfold uqA
          nlinarith [sq_nonneg (‖y‖ - 1)]
        _ ≤ 2 * (uqA v * uqA w) :=
          mul_le_mul_of_nonneg_left hy' (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul (uq_A_le v) (uq_A_le w) (uq_pos w).le (by positivity))
          (by norm_num)
    have hspeed : ‖v - w‖ ≤ (1 + ‖v‖) * (1 + ‖w‖) := by
      nlinarith [norm_sub_le v w, mul_nonneg (norm_nonneg v) (norm_nonneg w)]
    have hay := (hab y).trans (mul_le_mul_of_nonneg_left hsq hB)
    have hfw := mul_nonneg (hf0 v) (hf0 w)
    change ‖‖v - w‖ * (a y * (f v * f w))‖ ≤
      2 * B * (((1 + ‖v‖) ^ 3 * f v) * ((1 + ‖w‖) ^ 3 * f w))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
      abs_mul, abs_of_nonneg hfw]
    calc
      _ ≤ ((1 + ‖v‖) * (1 + ‖w‖)) *
          ((B * (2 * ((1 + ‖v‖) ^ 2 * (1 + ‖w‖) ^ 2))) * (f v * f w)) :=
        mul_le_mul hspeed (mul_le_mul_of_nonneg_right hay hfw)
          (mul_nonneg (abs_nonneg _) hfw) (by positivity)
      _ = _ := by ring

lemma uq_weak_single {f a : Vec3 → ℝ} {B : ℝ}
    (hf : Measurable f) (hf0 : ∀ v, 0 ≤ f v)
    (hi : Integrable (fun v : Vec3 => (1 + ‖v‖) ^ 3 * f v))
    (ha : Measurable a) (hB : 0 ≤ B)
    (hab : ∀ v : Vec3, |a v| ≤ B * (1 + ‖v‖) ^ 2) :
    Integrable (fun v => a v * Q f v) ∧
    Integrable (uqPair a f) uqMeasure ∧
    (∫ v, a v * Q f v) = ∫ q, uqPair a f q ∂uqMeasure := by
  let b : Vec3 → Vec3 → ℝ := fun v _ => a v
  let c : Vec3 → Vec3 → ℝ := fun _ w => a w
  have hb : Measurable (Function.uncurry b) := ha.comp measurable_fst
  have hc : Measurable (Function.uncurry c) := ha.comp measurable_snd
  have ip₁ : Integrable (uqPost b f) uqMeasure := by
    refine uq_part_int hf hf0 hi ha hB hab uq_v_meas ?_
    intro v w σ
    dsimp only
    linarith [norm_sq_vPost_add_wPost v w σ, sq_nonneg ‖wPost v w σ.1‖]
  have ip₂ : Integrable (uqPost c f) uqMeasure := by
    refine uq_part_int hf hf0 hi ha hB hab uq_w_meas ?_
    intro v w σ
    dsimp only
    linarith [norm_sq_vPost_add_wPost v w σ, sq_nonneg ‖vPost v w σ.1‖]
  have il₁ : Integrable (uqLoss b f) uqMeasure := by
    refine uq_part_int hf hf0 hi ha hB hab
      (u := fun q => q.1.1) measurable_fst.fst ?_
    intro v w σ
    exact le_add_of_nonneg_right (sq_nonneg _)
  have il₂ : Integrable (uqLoss c f) uqMeasure := by
    refine uq_part_int hf hf0 hi ha hB hab
      (u := fun q => q.1.2) measurable_fst.snd ?_
    intro v w σ
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨ig₁, eg₁⟩ := uq_exchange hb hf ip₁
  obtain ⟨ig₂, eg₂⟩ := uq_exchange hc hf ip₂
  have hgs : (∫ q, uqGain b f q ∂uqMeasure) =
      ∫ q, uqGain c f q ∂uqMeasure := by
    refine uq_swap ig₁ ig₂ ?_
    intro v w σ
    dsimp only [uqGain, b, c, vPost, wPost]
    rw [add_comm w v, norm_sub_rev w v]
  have hls : (∫ q, uqLoss b f q ∂uqMeasure) =
      ∫ q, uqLoss c f q ∂uqMeasure := by
    refine uq_swap il₁ il₂ ?_
    intro v w σ
    dsimp only [uqLoss, b, c]
    rw [norm_sub_rev w v, mul_comm (f w) (f v)]
  have hgain (v : Vec3) :
      (∫ w : Vec3, ∫ σ : Sphere2, uqGain b f ((v, w), σ) ∂sphereProb) =
        a v * Qplus f f v := by
    unfold Qplus
    simp only [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    apply integral_congr_ae
    filter_upwards with σ
    dsimp only [uqGain, b]
    ring
  have hloss (v : Vec3) :
      (∫ w : Vec3, ∫ σ : Sphere2, uqLoss b f ((v, w), σ) ∂sphereProb) =
        a v * (f v * nu f v) := by
    unfold nu
    simp only [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    simp [uqLoss, b, integral_const, Measure.real]; ring
  have hQ : (fun v => a v * Q f v) =
      fun v : Vec3 =>
        (∫ w : Vec3, ∫ σ : Sphere2, uqGain b f ((v, w), σ) ∂sphereProb) -
        (∫ w : Vec3, ∫ σ : Sphere2, uqLoss b f ((v, w), σ) ∂sphereProb) := by
    funext v
    rw [hgain, hloss]
    unfold Q
    ring
  have hpair : uqPair a f = fun q =>
      (1 / 2 : ℝ) * ((uqPost b f q + uqPost c f q) -
        (uqLoss b f q + uqLoss c f q)) := by
    funext q
    dsimp only [uqPair, uqPost, uqLoss, b, c]
    ring
  obtain ⟨ig, eg, _⟩ := uq_iterated ig₁
  obtain ⟨il, el, _⟩ := uq_iterated il₁
  have ip : Integrable (fun q => uqPost b f q + uqPost c f q) uqMeasure :=
    ip₁.add ip₂
  have il' : Integrable (fun q => uqLoss b f q + uqLoss c f q) uqMeasure :=
    il₁.add il₂
  rw [hQ, hpair]
  refine ⟨ig.sub il, (ip.sub il').const_mul _, ?_⟩
  rw [integral_sub ig il, ← eg, ← el, integral_const_mul,
    integral_sub ip il', integral_add ip₁ ip₂, integral_add il₁ il₂,
    ← eg₁, ← eg₂, ← hgs, ← hls]
  ring

lemma uq_weak_difference {f g a R S : Vec3 → ℝ} {B : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ v, 0 ≤ f v) (hg0 : ∀ v, 0 ≤ g v)
    (hif : Integrable (fun v : Vec3 => (1 + ‖v‖) ^ 3 * f v))
    (hig : Integrable (fun v : Vec3 => (1 + ‖v‖) ^ 3 * g v))
    (ha : Measurable a) (hB : 0 ≤ B)
    (hab : ∀ v : Vec3, |a v| ≤ B * (1 + ‖v‖) ^ 2)
    (hR : Integrable R) (hS : Integrable S)
    (hle : ∀ (v w : Vec3) (σ : Sphere2),
      ‖v - w‖ * ((a (vPost v w σ.1) + a (wPost v w σ.1) - a v - a w) *
        (f v - g v) * (f w + g w)) / 2 ≤ R v * S w) :
    (∫ v : Vec3, a v * (Q f v - Q g v)) ≤ (∫ v, R v) * ∫ w, S w := by
  obtain ⟨hfa, hpf, hef⟩ := uq_weak_single hf hf0 hif ha hB hab
  obtain ⟨hga, hpg, heg⟩ := uq_weak_single hg hg0 hig ha hB hab
  obtain ⟨hrs, ers⟩ := uq_pair_product hR hS
  obtain ⟨hsr, esr⟩ := uq_pair_product hS hR
  have hineq :
      2 * (∫ q, uqPair a f q - uqPair a g q ∂uqMeasure) ≤
        (∫ q : (Vec3 × Vec3) × Sphere2, R q.1.1 * S q.1.2 ∂uqMeasure) +
        (∫ q : (Vec3 × Vec3) × Sphere2, S q.1.1 * R q.1.2 ∂uqMeasure) := by
    rw [← integral_const_mul, ← integral_add hrs hsr]
    refine integral_mono ((hpf.sub hpg).const_mul _) (hrs.add hsr) ?_
    rintro ⟨⟨v, w⟩, σ⟩
    have hv := hle v w σ
    have hw := hle w v σ
    have hp : vPost w v σ.1 = vPost v w σ.1 := by
      unfold vPost
      rw [add_comm w v, norm_sub_rev w v]
    have hm : wPost w v σ.1 = wPost v w σ.1 := by
      unfold wPost
      rw [add_comm w v, norm_sub_rev w v]
    rw [norm_sub_rev w v, hp, hm] at hw
    simp only [uqPair]
    linarith only [hv, hw]
  rw [ers, esr, integral_sub hpf hpg] at hineq
  simp only [mul_sub]
  rw [integral_sub hfa hga, hef, heg]
  linarith

noncomputable def uqK (E p P : ℝ) : ℝ :=
  (2 + 3 * E) * (2 * uqM p P)

lemma uqK_nonneg {E : ℝ} (hE : 0 ≤ E) (p P : ℝ) :
    0 ≤ uqK E p P := by
  have hm := uqM_nonneg p P
  unfold uqK
  positivity

lemma uq_collision {E x p P : ℝ} (hp : 6 < p) (hE : 0 ≤ E)
    (hx : x ∈ Icc (0 : ℝ) 1) {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ v, 0 ≤ f v) (hg0 : ∀ v, 0 ≤ g v)
    (hbf : ∀ᵐ v : Vec3, ang v ^ p * f v ≤ P)
    (hbg : ∀ᵐ v : Vec3, ang v ^ p * g v ≤ P)
    (hi : Integrable (fun v : Vec3 => uqA v * |f v - g v|)) :
    (∫ v : Vec3, uqPhi E (x, v) *
      (uqSign (f v - g v) * (Q f v - Q g v))) ≤
        uqK E p P * ∫ v : Vec3, uqA v * |f v - g v| := by
  obtain ⟨hif, hmf⟩ := uq_three hp hf hf0 hbf
  obtain ⟨hig, hmg⟩ := uq_three hp hg hg0 hbg
  have hS : Integrable (fun w : Vec3 => (1 + ‖w‖) ^ 3 * (f w + g w)) := by
    simp only [mul_add]
    exact hif.add hig
  have hSm : (∫ w : Vec3, (1 + ‖w‖) ^ 3 * (f w + g w)) ≤
      2 * uqM p P := by
    simp only [mul_add]
    rw [integral_add hif hig]
    linarith
  have h := uq_weak_difference hf hg hf0 hg0 hif hig
    (uqTest_meas hf hg E x) (show 0 ≤ 1 + E by positivity)
    (uqTest_bound hE hx f g) (hi.const_mul (2 + 3 * E)) hS
    (uq_collision_point hE hx hf0 hg0)
  have hn : 0 ≤ ∫ v : Vec3, uqA v * |f v - g v| :=
    integral_nonneg (fun v => mul_nonneg (uq_pos v).le (abs_nonneg _))
  calc
    _ = ∫ v : Vec3, uqTest E x f g v * (Q f v - Q g v) := by
      apply integral_congr_ae
      filter_upwards with v
      unfold uqTest
      ring
    _ ≤ _ := h
    _ ≤ uqK E p P * ∫ v : Vec3, uqA v * |f v - g v| := by
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hSm
        (mul_nonneg (by positivity) hn)).trans ?_
      unfold uqK
      exact le_of_eq (by ring)


end Column.Stability
