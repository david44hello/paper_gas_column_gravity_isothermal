-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SurvivalExact
public import Column.TentLimits

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {B : Operators} {α m q : ℝ}

theorem realizes.bracket (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hq : 2 < q) :
    ∃ x y : Site,
      (∫ w, scattering q x.2 w * survival α m x w ∂angular) ≤ physicalRadius B α m q ∧
      physicalRadius B α m q ≤ ∫ w, scattering q y.2 w * survival α m y w ∂angular := by
  have hB := h α ha m hm q hq
  have hcont : Continuous (row (B α m q) 1) :=
    Complex.continuous_re.comp (map_continuous _)
  obtain ⟨x,_,hl⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  obtain ⟨y,_,hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  have he (z : Site) : row (B α m q) 1 z = ∫ t, density α m q z t ∂drawMeasure := by
    rw [hB.row_next]
    simp only [row_zero,mul_one]
  refine ⟨x,y,?_⟩
  rw [← row_mass ha hm hq,← row_mass ha hm hq,← he,← he,physicalRadius_eq _ _ _ hm]
  constructor
  · refine mul_le_mul_of_nonneg_left (hB.rad_ge (hB.row_nonneg _ _) ?_) hm.le
    intro z
    rw [← he]
    exact hl (mem_univ z)
  · refine mul_le_mul_of_nonneg_left (hB.rad_le (hB.row_nonneg _ _) ?_) hm.le
    intro z
    rw [← he]
    exact hu (mem_univ z)

theorem realizes.strict_upper (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hq : 2 < q) (hs : ∀ x, ∀ᵐ w ∂angular, survival α m x w < 1) :
    physicalRadius B α m q < 4/(q-2) := by
  obtain ⟨_,y,_,hu⟩ := h.bracket ha hm hq
  have hi := weighted_scattering (v := y.2) hq (survival_meas α m y) (survival_bounds ha hm y)
  obtain ⟨hk,he⟩ := scattering_integral hq y.2
  have hle : (fun w => scattering q y.2 w * survival α m y w) ≤ᵐ[angular] scattering q y.2 :=
    Eventually.of_forall fun w =>
      mul_le_of_le_one_right (scattering_nonneg _ _ _) (survival_bounds ha hm _ w).2
  refine hu.trans_lt ?_
  rw [← he]
  apply (integral_mono_ae hi hk hle).lt_of_ne
  intro heq
  have hzero : scattering q y.2 =ᵐ[angular] 0 := by
    filter_upwards [(integral_eq_iff_of_ae_le hi hk hle).mp heq,hs y] with w hw hw'
    exact le_antisymm (le_of_not_gt fun hp => (mul_lt_of_lt_one_right hp hw').ne hw)
      (scattering_nonneg _ _ _)
  rw [integral_congr_ae hzero] at he
  simp only [Pi.zero_apply,integral_zero] at he
  exact (div_pos (by norm_num : (0:ℝ) < 4) (sub_pos.mpr hq)).ne he

theorem realizes.row_lower (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hq : 2 < q) {c : ℝ} (hc : ∀ x, ∀ᵐ w ∂angular, c ≤ survival α m x w) :
    4/(q-2)*c ≤ physicalRadius B α m q := by
  obtain ⟨x,_,hl,_⟩ := h.bracket ha hm hq
  obtain ⟨hk,he⟩ := scattering_integral hq x.2
  rw [← he,← integral_mul_const]
  refine le_trans ?_ hl
  apply integral_mono_ae (hk.mul_const c)
    (weighted_scattering hq (survival_meas _ _ _) (survival_bounds ha hm _))
  filter_upwards [hc x] with w hw
  exact mul_le_mul_of_nonneg_left hw (scattering_nonneg _ _ _)

theorem realizes.row_upper (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hq : 2 < q) {c : ℝ} (hs : ∀ x, ∀ᵐ w ∂angular,
        survival α m x w ≤ grazingBound (2*m/α) (w.val 0))
    (hc : ∀ v, (∫ w, scattering q v w * grazingBound (2*m/α) (w.val 0) ∂angular) ≤ c) :
    physicalRadius B α m q ≤ c := by
  obtain ⟨_,y,_,hu⟩ := h.bracket ha hm hq
  have ha' := ha.1
  refine hu.trans (le_trans ?_ (hc y.2))
  apply integral_mono_ae (weighted_scattering hq (survival_meas _ _ _) (survival_bounds ha hm _))
    (weighted_scattering hq ((grazing_meas _).comp (show Measurable (fun w : Direction => w.val 0)
      by fun_prop)) (fun w => grazing_bounds (by positivity) _))
  filter_upwards [hs y] with w hw
  exact mul_le_mul_of_nonneg_left hw (scattering_nonneg _ _ _)

end
end Column.Slab
