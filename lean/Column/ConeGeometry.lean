-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions
public import Column.Coordinates
public import Column.RateKernel

@[expose] public section
namespace Column.ConeRate
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {g θ x r : ℝ}

def innerScale (g θ : ℝ) := sqrt (g/θ)
def outerScale (g θ : ℝ) := sqrt (6*g/θ)

theorem geometry (hg : 0 < g) (hθ : 0 < θ) (h : θ ≤ g*x)
    {v : V} (hhi : ‖v‖^2 ≤ 3*(g*x)) :
    θ+2*energy g x v ≤ 4*((v 0)^2+2*g*x) ∧
      g*x ≤ 1+2*energy g x v ∧
      innerScale g θ*sqrt x ≤ speed g θ x v ∧ speed g θ x v ≤ outerScale g θ*sqrt x := by
  have he : 2*g*x ≤ 2*energy g x v := by unfold energy; nlinarith
  have he' : θ+2*energy g x v ≤ 6*g*x := by unfold energy; linarith
  refine ⟨by nlinarith [sq_nonneg (v 0)],by linarith,?_,?_⟩
  · unfold innerScale speed
    rw [← Real.sqrt_mul (by positivity),div_mul_eq_mul_div]
    apply Real.sqrt_le_sqrt
    exact (div_le_div_of_nonneg_right (by linarith) hθ.le).trans
      (le_add_of_nonneg_left one_pos.le)
  unfold outerScale speed
  rw [← Real.sqrt_mul (by positivity),div_mul_eq_mul_div]
  apply Real.sqrt_le_sqrt
  rw [show (1:ℝ) = θ/θ from (div_self hθ.ne').symm,← add_div]
  exact div_le_div_of_nonneg_right he' hθ.le

theorem cube_integral (hr : 0 < r) {B : ℝ} (hb : 0 ≤ B)
    {G : V → ℝ≥0∞} (hm : Measurable G)
    (h : ∀ᵐ v : V, v 0 < 0 → ‖v‖^2 ≤ 3*r^2 → ENNReal.ofReal B ≤ G v) :
    ENNReal.ofReal (B*r^3) ≤ ∫⁻ v : V, G v := by
  let S := Ioo (-r) 0 ×ˢ Ioo (0:ℝ) r ×ˢ Ioo (0:ℝ) r
  have hv : volume S = ENNReal.ofReal (r^3) := by
    simp only [S,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,zero_sub,
      neg_neg,sub_zero,pow_succ,pow_zero,one_mul,ENNReal.ofReal_mul hr.le,
      mul_assoc]
  rw [ENNReal.ofReal_mul hb,← hv,← setLIntegral_const,← velocity_map.lintegral_comp hm]
  refine le_trans ?_ (setLIntegral_le_lintegral S _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet S from
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)),
    ae_restrict_of_ae (velocity_map.quasiMeasurePreserving.ae h)] with p hp hh
  obtain ⟨⟨ha,ha'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩⟩ := hp
  refine hh ha' ?_
  have hn : ‖(!₂[p.1,p.2.1,p.2.2] : V)‖^2 = p.1^2+p.2.1^2+p.2.2^2 := by
    simpa only [vel,sub_zero] using vel_sq p.1 p.2.1 p.2.2 0
  rw [hn]
  nlinarith [show (-p.1)^2 ≤ r^2 by gcongr <;> linarith,
    show p.2.1^2 ≤ r^2 by gcongr,show p.2.2^2 ≤ r^2 by gcongr]

theorem cube_any (hr : 0 < r) {B : ℝ} (hb : 0 ≤ B)
    {G : V → ℝ≥0∞}
    (h : ∀ᵐ v : V, v 0 < 0 → ‖v‖^2 ≤ 3*r^2 → ENNReal.ofReal B ≤ G v) :
    ENNReal.ofReal (B*r^3) ≤ ∫⁻ v : V, G v := by
  let S := {v : V | v 0 < 0 ∧ ‖v‖^2 ≤ 3*r^2}
  have hm : MeasurableSet S :=
    (measurableSet_lt (by fun_prop : Measurable (fun v : V => v 0))
      (measurable_const (a := (0:ℝ)))).inter
      (measurableSet_le (by fun_prop : Measurable (fun v : V => ‖v‖^2))
        (measurable_const (a := 3*r^2)))
  let F := S.indicator (fun _ => ENNReal.ofReal B)
  refine le_trans (cube_integral hr hb (G := F) (measurable_const.indicator hm) ?_) ?_
  · exact Eventually.of_forall fun v hv hn =>
      (indicator_of_mem (show v ∈ S from ⟨hv,hn⟩) (fun _ => ENNReal.ofReal B)).ge
  apply lintegral_mono_ae
  filter_upwards [h] with v hv
  by_cases he : v ∈ S
  · simpa only [F,indicator_of_mem he] using hv he.1 he.2
  simp [F,indicator_of_notMem he]

end
end Column.ConeRate
