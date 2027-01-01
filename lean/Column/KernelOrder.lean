-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabFlight

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

theorem scattering_nonneg (q : ℝ) (v w : Direction) : 0 ≤ scattering q v w := by
  unfold scattering
  dsimp only
  split
  · positivity
  · exact le_rfl

theorem scattering_anti {q r : ℝ} (h : q ≤ r) (v w : Direction) :
    scattering r v w ≤ scattering q v w := by
  have hs : inner ℝ v.val w.val ≤ 1 := by
    simpa using real_inner_le_norm v.val w.val
  simp only [scattering]
  split
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (by assumption) hs (sub_le_sub_right h 3)) (by norm_num)
  · exact le_rfl

theorem density_nonneg {α : ℝ} (ha : α ≤ 1) (m q : ℝ) (x : Site) (y : Draw) :
    0 ≤ density α m q x y :=
  mul_nonneg (mul_nonneg (scattering_nonneg _ _ _) (pow_nonneg (sub_nonneg.mpr ha) _))
    (Real.exp_pos _).le

theorem density_anti {α β q r : ℝ} (h : α ≤ β) (hb : β ≤ 1) (hqr : q ≤ r)
    (m : ℝ) (x : Site) (y : Draw) : density β m r x y ≤ density α m q x y :=
  mul_le_mul_of_nonneg_right (mul_le_mul (scattering_anti hqr _ _)
    (pow_le_pow_left₀ (sub_nonneg.mpr hb) (sub_le_sub_left h 1) _)
    (pow_nonneg (sub_nonneg.mpr hb) _) (scattering_nonneg _ _ _)) (Real.exp_pos _).le

private theorem geom_mul {c u v a b : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 < a) (_hb : 0 < b) (hab : a+b = 1) :
    (c*u)^a * (c*v)^b = c * (u^a * v^b) := by
  rw [Real.mul_rpow hc hu,Real.mul_rpow hc hv,mul_mul_mul_comm]
  rcases hc.eq_or_lt with rfl|hc
  · rw [Real.zero_rpow ha.ne',zero_mul]
  · rw [← Real.rpow_add hc,hab,Real.rpow_one]

theorem density_geom_q {α a b : ℝ} (h : α ≤ 1) (m u v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) (x : Site) (y : Draw) :
    density α m (a*u+b*v) x y = (density α m u x y)^a * (density α m v x y)^b := by
  let t := inner ℝ x.2.val y.1.val
  by_cases ht : 0 < t
  · let c := 8 * (1-α)^contacts x y * exp (-m*y.2)
    have hc : 0 ≤ c := by
      have := sub_nonneg.mpr h
      unfold c
      positivity
    have eq (q : ℝ) : density α m q x y = c * t^(q-3) := by
      simp only [density,scattering,ite_eq_left (show 0 < inner ℝ x.2.val y.1.val from ht),c,t]
      ring
    rw [eq,eq,eq,geom_mul hc (by positivity) (by positivity) ha hb hab,
      ← Real.rpow_mul ht.le,← Real.rpow_mul ht.le,← Real.rpow_add ht]
    congr 2
    linear_combination 3*hab
  · simp [density,scattering,show ¬0 < inner ℝ x.2.val y.1.val from ht,Real.zero_rpow ha.ne']

theorem density_geom_m {α a b : ℝ} (h : α ≤ 1) (q u v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) (x : Site) (y : Draw) :
    density α (a*u+b*v) q x y = (density α u q x y)^a * (density α v q x y)^b := by
  have hc := mul_nonneg (scattering_nonneg q x.2 y.1)
    (pow_nonneg (sub_nonneg.mpr h) (contacts x y))
  unfold density
  rw [geom_mul hc (exp_pos _).le (exp_pos _).le ha hb hab,
    ← Real.exp_mul,← Real.exp_mul,← Real.exp_add]
  congr 2
  ring

scoped instance : Nonempty Direction :=
  ⟨⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp [EuclideanSpace.single]⟩⟩

theorem realizes.order {B : Operators} (h : realizes B) {m q : ℝ} (hm : 0 < m) (hq : 2 < q) :
    AntitoneOn (fun α => physicalRadius B α m q) (Ioc 0 1) := by
  intro α ha β hb hab
  dsimp only
  rw [physicalRadius_eq _ _ _ hm,physicalRadius_eq _ _ _ hm]
  exact mul_le_mul_of_nonneg_left ((h β hb m hm q hq).rad_mono (h α ha m hm q hq)
    fun x => Eventually.of_forall (density_anti hab hb.2 le_rfl m x)) hm.le

theorem realizes.decreasing {B : Operators} (h : realizes B) {α m : ℝ}
    (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) :
    AntitoneOn (physicalRadius B α m) (Ioi 2) := by
  intro q hq r hr hqr
  rw [physicalRadius_eq _ _ _ hm,physicalRadius_eq _ _ _ hm]
  exact mul_le_mul_of_nonneg_left ((h α ha m hm r hr).rad_mono (h α ha m hm q hq)
    fun x => Eventually.of_forall (density_anti le_rfl ha.2 hqr m x)) hm.le

end
end Column.Slab
