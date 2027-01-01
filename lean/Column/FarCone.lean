-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.AncientClass
public import Column.ConeGeometry
public import Column.Loss

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

/-- A lower bound on incoming particles of arbitrarily high energy.
This region need not contain the velocity balls used to compare means. -/
def falling (q : ℝ) (D : State) :=
  ∃ c A : ℝ, 0 < c ∧ ∀ᵐ z ∂space,
    z.2 0 < 0 → 1 + 2*energy 1 z.1 z.2 ≤ 4*((z.2 0)^2 + 2*z.1) →
    A ≤ radius z → c*(radius z)^(-q) ≤ D z

theorem far {P : Point → Prop} (h : ∀ᵐ z ∂space, P z) (A : ℝ) :
    ∃ z, P z ∧ z.2 0 < 0 ∧
      1 + 2*energy 1 z.1 z.2 ≤ 4*((z.2 0)^2 + 2*z.1) ∧
      A ≤ radius z ∧ 0 < radius z := by
  have hh : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ v : V, P (x,v) :=
    Measure.ae_ae_of_ae_prod h
  rw [ae_restrict_iff' measurableSet_Ioi] at hh
  obtain ⟨x,hx,hpx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((isOpen_Ioi (a := 1+A^2)).measure_pos volume nonempty_Ioi).ne'
    (ae_restrict_of_ae hh)
  change 1 + A^2 < x at hx
  have hx₀ : 0 < x := by linarith [sq_nonneg A]
  let S := {v : V | v 0 < 0 ∧ ‖v‖^2 < 3}
  have hS : IsOpen S := (isOpen_lt (show Continuous (fun v : V => v 0) by fun_prop)
    (continuous_const (y := (0:ℝ)))).inter
    (isOpen_lt (show Continuous (fun v : V => ‖v‖^2) by fun_prop)
      (continuous_const (y := (3:ℝ))))
  have hs' : S.Nonempty := by
    refine ⟨vel (-1) 0 0 0,?_,?_⟩
    · norm_num [vel]
    · rw [vel_sq]
      norm_num
  obtain ⟨v,⟨hv,hv'⟩,hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hS.measure_pos volume hs').ne' (ae_restrict_of_ae (hpx hx₀))
  obtain ⟨hcone,_,hlo,_⟩ := ConeRate.geometry (v := v) zero_lt_one zero_lt_one
    (show 1 ≤ 1*x by linarith [sq_nonneg A]) (by linarith [sq_nonneg A])
  simp only [ConeRate.innerScale,div_one,Real.sqrt_one,one_mul] at hlo
  exact ⟨(x,v),hz,hv,by simpa only [mul_one] using hcone,
    (Real.le_sqrt_of_sq_le (by linarith : A^2 ≤ x)).trans hlo,
    (Real.sqrt_pos.mpr hx₀).trans_le hlo⟩

variable {m α q σ : ℝ} {D E P Z : State}

theorem falling.not_zero (hd : falling q D) : ¬ D =ᵐ[space] 0 := by
  rintro hz
  obtain ⟨c,A,hc,hh⟩ := hd
  obtain ⟨z,⟨h,z₀⟩,hv,he,ha,hr⟩ := far (hh.and hz) A
  have hl := h hv he ha
  rw [z₀,Pi.zero_apply] at hl
  exact (not_le_of_gt (by positivity : 0 < c * radius z ^ (-q))) hl

theorem falling.positive (hd : falling q E) (hD : normalized m α q P Z D)
    (hp : ∀ᵐ z ∂space, 0 ≤ P z) (hs : 0 < σ) (hz : fastError q σ Z)
    {k : ℝ} (hk : E =ᵐ[space] k • D) : 0 < k := by
  by_contra! hneg
  obtain ⟨c,A,hc,hl⟩ := hd
  obtain ⟨C,hC,hu⟩ := hD.2
  obtain ⟨B,hB,hZ⟩ := hz
  have ht : Tendsto (fun R : ℝ => (-k)*C*B * R ^ (-σ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hs).const_mul ((-k)*C*B)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  obtain ⟨z,⟨hl',hu',hp',hZ',he⟩,hv,he',ha,hr⟩ :=
    far (hl.and (hu.and (hp.and (hZ.and hk)))) (max A R)
  have hlow := hl' hv he' ((le_max_left _ _).trans ha)
  have hsmall := hR (radius z) ((le_max_right _ _).trans ha)
  have hge : -D z ≤ C * Z z := by linarith [(abs_le.mp hu').1]
  have h₁ := mul_le_mul_of_nonneg_left
    (hge.trans (mul_le_mul_of_nonneg_left hZ' hC)) (neg_nonneg.mpr hneg)
  have h₂ := mul_lt_mul_of_pos_right hsmall (by positivity : 0 < radius z ^ (-q))
  rw [he,Pi.smul_apply,smul_eq_mul] at hlow
  linarith only [h₁,h₂,hlow]

end
end Column.Ancient
