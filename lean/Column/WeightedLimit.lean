-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.VanishingTail

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {g R : ℝ} {f : Gas} {u v : State} {t : ℕ → ℝ}

theorem tail_split {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 2 ≤ R) :
    ENNReal.ofReal ((1+x)*|a-b|) ≤ ENNReal.ofReal R * ENNReal.ofReal |a-b| +
      (if R ≤ 1+x then ENNReal.ofReal (x*a) else 0) +
      (if R ≤ 1+x then ENNReal.ofReal (x*b) else 0) := by
  have hR : 0 < R := by linarith
  rw [← ENNReal.ofReal_mul hR.le]
  split_ifs with hh
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hab : |a-b| ≤ a+b := abs_sub_le_iff.mpr (by constructor <;> linarith)
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_le_mul_of_nonneg_left hab hx,
      mul_le_mul_of_nonneg_right hr (abs_nonneg (a-b)),abs_nonneg (a-b)]
  rw [add_zero,add_zero]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (not_le.mp hh).le (abs_nonneg _))

theorem split_weight (hg : 0 < g) (hr : 2 ≤ R)
    (hu : Measurable u) (hv : Measurable v)
    (ha : ∀ᵐ z ∂space, 0 ≤ u z) (hb : ∀ᵐ z ∂space, 0 ≤ v z) :
    weighted g u v ≤ ENNReal.ofReal R * discrepancy u v + tail g R u + tail g R v := by
  have hm : Measurable (fun z => ENNReal.ofReal R * ENNReal.ofReal |u z-v z|) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (hu.sub hv)))
  unfold weighted discrepancy tail
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left hm,
    ← lintegral_add_right _ (tail_meas g R hv)]
  apply lintegral_mono_ae
  filter_upwards [positive hg,ha,hb] with z hx hy hz
  exact tail_split hx hy hz hr

theorem upgrade (hg : 0 < g) (hf : tight f g)
    (hm : ∀ s : ℝ, 0 ≤ s → Measurable (val f s))
    (hn : ∀ s : ℝ, 0 ≤ s → ∀ᵐ z ∂space, 0 ≤ val f s z)
    (hv : Measurable v) (hb : ∀ᵐ z ∂space, 0 ≤ v z) (hfin : amount g v ≠ ⊤)
    (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun n => discrepancy (val f (t n)) v) atTop (𝓝 0)) :
    Tendsto (fun n => weighted g (val f (t n)) v) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases het : ε = ⊤
  · exact Eventually.of_forall fun _ => het.symm ▸ le_top
  let a := ε.toReal/3
  have hap := ENNReal.toReal_pos hε.ne' het
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨L,hL,hfL⟩ := hf a ha
  obtain ⟨R,hR,hvR⟩ := ((eventually_ge_atTop L).and
    (ENNReal.tendsto_nhds_zero.mp (tail_limit hv hfin) _ (ENNReal.ofReal_pos.mpr ha))).exists
  have hp : 0 < R := by linarith
  filter_upwards [ht.eventually (eventually_ge_atTop 0),
    ENNReal.tendsto_nhds_zero.mp hd _ (ENNReal.ofReal_pos.mpr (div_pos ha hp))] with i hi hi'
  calc
    _ ≤ _ := split_weight hg (hL.trans hR) (hm _ hi) hv (hn _ hi) hb
    _ ≤ ENNReal.ofReal R * ENNReal.ofReal (a/R) + ENNReal.ofReal a + ENNReal.ofReal a :=
      add_le_add (add_le_add (mul_le_mul_right hi' _)
        ((tail_smaller hR _ _).trans (hfL _ hi))) hvR
    _ = ε := by
      rw [← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne',
        ← ENNReal.ofReal_add ha.le ha.le,← ENNReal.ofReal_add (by positivity) ha.le,
        show a+a+a = ε.toReal by unfold a; ring,ENNReal.ofReal_toReal het]

end
end Column.Isolated
