-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

private lemma moment_of_domination {f g : V → ℝ} {B : ℝ}
    (hm : Measurable f)
    (hg : Integrable g ∧ (∫ v, g v) ≤ B)
    (h : ∀ᵐ v : V, 0 ≤ f v ∧ f v ≤ g v) :
    Integrable f ∧ (∫ v, f v) ≤ B := by
  have hi : Integrable f := by
    refine hg.1.mono' hm.aestronglyMeasurable ?_
    filter_upwards [h] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2
  refine ⟨hi, (integral_mono_ae hi hg.1 ?_).trans hg.2⟩
  filter_upwards [h] with v hv
  exact hv.2

theorem first_int {k : V → ℝ} {p P x : ℝ} (hk : Fiber k p P x) (hp : 6 < p) (hx : 0 < x) :
    Integrable (first k) ∧ (∫ v, first k v) ≤ uqM p P := by
  have hc := hk.cubic hp hx
  have hm : Measurable (first k) := by
    unfold first
    exact (measurable_const.add measurable_id.norm).mul hk.meas
  refine moment_of_domination (g := cube k) hm ⟨hc.1, hc.2.1⟩ ?_
  refine Eventually.of_forall ?_
  intro v
  have hpow : 1+‖v‖ ≤ (1+‖v‖)^3 := by
    calc
      1 + ‖v‖ = 1 * (1 + ‖v‖) := (one_mul _).symm
      _ ≤ (1 + ‖v‖)^2 * (1 + ‖v‖) :=
        mul_le_mul_of_nonneg_right ((uq_one v).trans (uq_A_le v)) (by positivity)
      _ = (1 + ‖v‖)^3 := by ring
  unfold first cube
  exact ⟨mul_nonneg (by positivity) (hk.pos v),
    mul_le_mul_of_nonneg_right hpow (hk.pos v)⟩

private lemma weighted_pointwise {x p P y : ℝ} (v : V)
    (hp : 6 < p) (hx : 0 < x) (hy : 0 ≤ y)
    (hb : (1+2*x+‖v‖^2)^(p/2) * y ≤ P) :
    pointWeight x v * ((1+‖v‖)*y) ≤
      |P| * ((1+‖v‖)^3 * ang v^(-p)) := by
  let R : ℝ := 1+2*x+‖v‖^2
  let A : ℝ := 1+‖v‖^2
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hAR : A ≤ R := by
    dsimp [A, R]
    linarith
  have hw : pointWeight x v ≤ R := by
    dsimp [pointWeight, R]
    linarith
  have hdecay : y ≤ |P| * R^(-(p/2)) := by
    rw [Real.rpow_neg hR.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hR _), mul_comm]
    exact hb.trans (le_abs_self P)
  have hsplit (r : ℝ) (hr : 0 < r) :
      r * r^(-(p/2)) = r^(-(p/2-1)) := by
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  have hpower : R * R^(-(p/2)) ≤ A * A^(-(p/2)) := by
    rw [hsplit R hR, hsplit A hA, Real.rpow_neg hR.le, Real.rpow_neg hA.le]
    have hle : A^(p/2-1) ≤ R^(p/2-1) :=
      Real.rpow_le_rpow hA.le hAR (by linarith)
    simpa only [one_div] using
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hA (p/2-1)) hle
  have hang : A^(-(p/2)) = ang v^(-p) := by
    have he : ang v = Real.sqrt A := by rfl
    rw [he, Real.sqrt_eq_rpow, ← Real.rpow_mul hA.le]
    congr 1
    ring
  have hpoly : (1+‖v‖)*A ≤ (1+‖v‖)^3 := by
    have hs : A ≤ (1+‖v‖)^2 := by
      dsimp [A]
      nlinarith [norm_nonneg v]
    calc
      _ ≤ (1+‖v‖)*(1+‖v‖)^2 :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  calc
    pointWeight x v * ((1+‖v‖)*y)
        ≤ R * ((1+‖v‖) * (|P| * R^(-(p/2)))) :=
      mul_le_mul hw (mul_le_mul_of_nonneg_left hdecay (by positivity))
        (mul_nonneg (by positivity) hy) hR.le
    _ = |P| * ((1+‖v‖) * (R * R^(-(p/2)))) := by ring
    _ ≤ |P| * ((1+‖v‖) * (A * A^(-(p/2)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpower (by positivity)) (abs_nonneg P)
    _ = |P| * (((1+‖v‖)*A) * A^(-(p/2))) := by ring
    _ ≤ |P| * ((1+‖v‖)^3 * A^(-(p/2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg hA.le _))
        (abs_nonneg P)
    _ = |P| * ((1+‖v‖)^3 * ang v^(-p)) := by rw [hang]

private lemma cubic_majorant {p : ℝ} (hp : 6 < p) (P : ℝ) :
    Integrable (fun v : V => |P| * ((1+‖v‖)^3 * ang v^(-p))) ∧
      (∫ v : V, |P| * ((1+‖v‖)^3 * ang v^(-p))) ≤ uqM p P := by
  have hi : Integrable (fun v : V => (1+‖v‖)^3 * ang v^(-p)) :=
    uq_moment hp
  refine ⟨hi.const_mul |P|, ?_⟩
  rw [integral_const_mul, uqM]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg P)

theorem first_weighted {k : V → ℝ} {p P x : ℝ} (hk : Fiber k p P x)
    (hp : 6 < p) (hx : 0 < x) :
    Integrable (fun v => pointWeight x v * first k v) ∧
      (∫ v, pointWeight x v * first k v) ≤ uqM p P * 2 := by
  have hb := hk.bound
  have hmajor := cubic_majorant hp P
  rcases hk with ⟨hm, hn, hbound⟩
  have hn' : ∀ᵐ v : V, 0 ≤ k v := Eventually.of_forall hn
  have h : Integrable (fun v => pointWeight x v * first k v) ∧
      (∫ v, pointWeight x v * first k v) ≤ uqM p P := by
    refine moment_of_domination (by unfold pointWeight first; fun_prop) hmajor ?_
    filter_upwards [hn', hb] with v hv hvb
    constructor
    · unfold pointWeight first
      positivity
    · exact weighted_pointwise v hp hx hv hvb
  have hnonneg : 0 ≤ ∫ v, pointWeight x v * first k v := by
    apply integral_nonneg_of_ae
    filter_upwards [hn'] with v hv
    unfold pointWeight first
    positivity
  exact ⟨h.1, by linarith [h.2]⟩

end
end Column.HTheorem
