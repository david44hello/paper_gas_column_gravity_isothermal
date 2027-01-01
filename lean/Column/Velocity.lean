-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Signed

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-!
# A signed estimate and a bound for the absolute value of the collision term
All moments here are per unit height.
-/

theorem Q_eq (k : V → ℝ) (v : V) :
    Q k v = gain k v - frequency k v * k v := by
  rw [Q, mul_comm (frequency k v)]
  congr 1
  unfold gain Qplus vPost wPost
  simp only [mul_assoc]
  rfl

theorem production_meas {X : Type*} [MeasurableSpace X] {k : X → V → ℝ}
    (hk : Measurable (Function.uncurry k)) {v : X → V} (hv : Measurable v) :
    Measurable (fun x => Q (k x) (v x)) := by
  have hn : Measurable (fun x => nu (k x) (v x)) := by
    have hw : Measurable (fun p : X × V => ‖v p.1-p.2‖ * k p.1 p.2) :=
      ((hv.comp measurable_fst).sub measurable_snd).norm.mul hk
    exact (hw.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hp : Measurable (fun x => Qplus (k x) (k x) (v x)) := by
    let p₁ (q : (X × V) × Sphere2) := vPost (v q.1.1) q.1.2 q.2.1
    let p₂ (q : (X × V) × Sphere2) := wPost (v q.1.1) q.1.2 q.2.1
    have hm : Measurable (fun q : (X × V) × Sphere2 =>
        ‖v q.1.1 - q.1.2‖ * (k q.1.1 (p₁ q) * k q.1.1 (p₂ q))) := by
      apply Measurable.mul (by fun_prop)
      exact (hk.comp (measurable_fst.fst.prodMk (show Measurable p₁ by unfold p₁ vPost; fun_prop))).mul
        (hk.comp (measurable_fst.fst.prodMk (show Measurable p₂ by unfold p₂ wPost; fun_prop)))
    exact ((hm.stronglyMeasurable.integral_prod_right' (ν := sphereProb)).integral_prod_right'
      (ν := volume)).measurable
  exact hp.sub ((hk.comp (measurable_id.prodMk hv)).mul hn)

variable {p P : ℝ} {f : V → ℝ}

theorem energy_weak (hf : Measurable f) (hf0 : ∀ v, 0 ≤ f v)
    (hi : Integrable (fun v : V => (1+‖v‖)^3*f v)) :
    Integrable (fun v => uqA v * Q f v) ∧ (∫ v, uqA v * Q f v) = 0 := by
  obtain ⟨hi',_,he⟩ := uq_weak_single hf hf0 hi uq_A_meas zero_le_one (by
    intro v
    rw [abs_of_pos (uq_pos v),one_mul]
    exact uq_A_le _)
  refine ⟨hi',he.trans ?_⟩
  have hzero : uqPair uqA f = 0 := by
    funext q
    rcases q with ⟨⟨v,w⟩,σ⟩
    simp only [uqPair,uq_energy,Pi.zero_apply]
    ring
  simp [hzero]

theorem frequency_control (hp : 6 < p) (hf : Measurable f) (hf0 : ∀ v, 0 ≤ f v)
    (hb : ∀ᵐ v : V, ang v ^ p * f v ≤ P) (v : V) :
    nu f v ≤ (1+‖v‖)*uqM p P := by
  obtain ⟨hi,hm⟩ := uq_three hp hf hf0 hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1+‖v‖))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg
    (Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (hf0 w)) (hi.const_mul _)
  refine Eventually.of_forall fun w => ?_
  dsimp only
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf0 w)
  have hw : (1+‖w‖) ≤ (1+‖w‖)^3 := le_self_pow₀ (by simp) (by decide)
  refine (norm_sub_le _ _).trans ?_
  nlinarith [norm_nonneg v,norm_nonneg w,
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1+‖v‖)]

theorem abs_production (hp : 6 < p) (hf : Measurable f) (hf0 : ∀ v, 0 ≤ f v)
    (hb : ∀ᵐ v : V, ang v ^ p * f v ≤ P) :
    Integrable (fun v => uqA v * |Q f v|) ∧
      (∫ v, uqA v * |Q f v|) ≤ 2 * uqM p P ^ 2 := by
  obtain ⟨hi,hm⟩ := uq_three hp hf hf0 hb
  obtain ⟨hQ,hzero⟩ := energy_weak hf hf0 hi
  have hM := uqM_nonneg p P
  have hmajor := hQ.add (hi.const_mul (2*uqM p P))
  have hle (v : V) : uqA v * |Q f v| ≤
      uqA v * Q f v + 2*uqM p P*((1+‖v‖)^3 * f v) := by
    have hpos : 0 ≤ Qplus f f v :=
      integral_nonneg fun w => integral_nonneg fun _ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hf0 _) (hf0 _))
    have hnon : 0 ≤ nu f v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf0 w)
    have he : |Q f v| ≤ Q f v+2*(f v*((1+‖v‖)*uqM p P)) := by
      have hh := mul_le_mul_of_nonneg_left (frequency_control hp hf hf0 hb v) (hf0 v)
      unfold Q
      exact abs_le.mpr ⟨by nlinarith, by nlinarith [hf0 v]⟩
    refine (mul_le_mul_of_nonneg_left he (uq_pos v).le).trans ?_
    rw [mul_add]
    apply add_le_add le_rfl
    refine (mul_le_mul_of_nonneg_right (uq_A_le v)
      (by have := hf0 v; positivity : 0 ≤ 2 * (f v*((1+‖v‖)*uqM p P)))).trans ?_
    exact le_of_eq (by ring)
  have hq : Integrable (fun v => uqA v * |Q f v|) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (uq_pos _)] using hQ.norm
  refine ⟨hq,(integral_mono hq hmajor hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hQ (hi.const_mul _),hzero,zero_add,integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left hm hM]

end
end Column.Stability
