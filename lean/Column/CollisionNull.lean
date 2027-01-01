-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Version

@[expose] public section
namespace Column.Versions
open MeasureTheory Filter Set Real Column.Stability
open scoped ENNReal Topology
noncomputable section

private lemma velocity_lintegral_zero {f : V → ℝ≥0∞}
    (hf : ∀ᵐ v : V, f v = 0) :
    (∫⁻ v : V, f v) = 0 := by
  calc
    _ = ∫⁻ _v : V, (0 : ℝ≥0∞) := lintegral_congr_ae hf
    _ = 0 := by simp

theorem collision_null {K : Set V} (hm : MeasurableSet K)
    (h : ∀ᵐ v : V, v ∈ K) :
    ∀ᵐ v : V, ∀ᵐ w : V, ∀ᵐ σ ∂angular,
      vPost v w σ.val ∈ K ∧ wPost v w σ.val ∈ K := by
  classical
  let bad : V × V → ℝ≥0∞ := fun p =>
    if p.1 ∈ K ∧ p.2 ∈ K then 0 else 1
  have hb : Measurable bad := by
    have hs : MeasurableSet {p : V × V | p.1 ∈ K ∧ p.2 ∈ K} :=
      (hm.preimage measurable_fst).inter (hm.preimage measurable_snd)
    exact Measurable.ite hs measurable_const measurable_const
  let G : (V × V) × Sphere2 → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ‖p.1.1 - p.1.2‖ *
      bad (vPost p.1.1 p.1.2 p.2.val, wPost p.1.1 p.1.2 p.2.val)
  have hG : Measurable G := by
    have hp : Measurable (fun p : (V × V) × Sphere2 =>
        (vPost p.1.1 p.1.2 p.2.val, wPost p.1.1 p.1.2 p.2.val)) := by
      unfold vPost wPost
      fun_prop
    have hn : Measurable (fun p : (V × V) × Sphere2 =>
        ENNReal.ofReal ‖p.1.1 - p.1.2‖) := by
      fun_prop
    exact hn.mul (hb.comp hp)
  let J : V × V → ℝ≥0∞ := fun p =>
    ∫⁻ σ : Sphere2, G (p, σ) ∂sphereProb
  have hJ : Measurable J := hG.lintegral_prod_right'
  have hI : Measurable (fun v : V => ∫⁻ w : V, J (v, w)) :=
    hJ.lintegral_prod_right'
  have hz : (∫⁻ v : V, ∫⁻ w : V, J (v, w)) = 0 := by
    have hF : Measurable (fun p : (V × V) × (V × V) =>
        bad (p.2.1, p.2.2)) :=
      hb.comp measurable_snd
    calc
      _ = ∫⁻ v : V, ∫⁻ w : V, ∫⁻ _σ : Sphere2,
          ENNReal.ofReal ‖v - w‖ * bad (v, w) ∂sphereProb :=
        collision_exchange_lintegral (fun _ _ x y => bad (x, y)) hF
      _ = 0 := by
        apply velocity_lintegral_zero
        filter_upwards [h] with v hv
        apply velocity_lintegral_zero
        filter_upwards [h] with w hw
        simp [bad, hv, hw]
  have hvzero : ∀ᵐ v : V, (∫⁻ w : V, J (v, w)) = 0 :=
    (lintegral_eq_zero_iff hI).mp hz
  change ∀ᵐ v : V, ∀ᵐ w : V, ∀ᵐ σ : Sphere2 ∂sphereProb,
    vPost v w σ.val ∈ K ∧ wPost v w σ.val ∈ K
  filter_upwards [hvzero] with v hv
  have hJv : Measurable (fun w : V => J (v, w)) :=
    hJ.comp (show Measurable (fun w : V => (v, w)) by fun_prop)
  have hwzero : ∀ᵐ w : V, J (v, w) = 0 :=
    (lintegral_eq_zero_iff hJv).mp hv
  have hne : ∀ᵐ w : V, w ≠ v := by
    rw [ae_iff]
    simp
  filter_upwards [hwzero, hne] with w hw hwv
  have hGvw : Measurable (fun σ : Sphere2 => G ((v, w), σ)) :=
    hG.comp (show Measurable (fun σ : Sphere2 => ((v, w), σ)) by fun_prop)
  have hs : ∀ᵐ σ : Sphere2 ∂sphereProb, G ((v, w), σ) = 0 :=
    (lintegral_eq_zero_iff hGvw).mp hw
  filter_upwards [hs] with σ hσ
  have hpos : 0 < ENNReal.ofReal ‖v - w‖ :=
    ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hwv.symm))
  by_contra hbad
  change ENNReal.ofReal ‖v - w‖ *
    (if vPost v w σ.val ∈ K ∧ wPost v w σ.val ∈ K
      then (0 : ℝ≥0∞) else 1) = 0 at hσ
  rw [ite_eq_right hbad, mul_one] at hσ
  exact hpos.ne' hσ

end
end Column.Versions
