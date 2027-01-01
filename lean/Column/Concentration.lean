-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Tight

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {g m e₀ : ℝ} {f : Gas}

theorem entropy_split {R a x y : ℝ} (hr : 0 < R) (ha : 0 < a) (hy : 0 ≤ y) :
    ENNReal.ofReal (x*y) ≤
      (if R ≤ 1+x then ENNReal.ofReal (x*y) else 0) +
      ENNReal.ofReal a * ENNReal.ofReal (y*|log y|) + ENNReal.ofReal (R*exp (R/a)) := by
  split_ifs with hx
  · exact le_add_right (le_add_right le_rfl)
  rw [zero_add,← ENNReal.ofReal_mul ha.le]
  have hx' : x ≤ R := by linarith
  rcases le_or_gt y (exp (R/a)) with hh|hh
  · exact le_add_left (ENNReal.ofReal_le_ofReal (mul_le_mul hx' hh hy hr.le))
  have hp : 0 < y := (exp_pos _).trans hh
  have hlo : R/a < log y := (Real.lt_log_iff_exp_lt hp).mpr hh
  have hh' := (div_lt_iff₀ ha).mp (hlo.trans_le (le_abs_self _))
  refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
  linarith only [mul_le_mul_of_nonneg_right (hx'.trans hh'.le) hy]

theorem small_sets (h : Data f g m e₀) (ht : tight f g) : noConcentration f g := by
  intro ε he
  obtain ⟨H,hH,hE⟩ := h.entropy
  have he3 : 0 < ε/3 := by positivity
  obtain ⟨R,hr,hR⟩ := ht (ε/3) he3
  have hp : 0 < R := by linarith
  let a := ε/3/H
  have ha : 0 < a := div_pos he3 hH
  let D := R * exp (R/a)
  have hD : 0 < D := mul_pos hp (exp_pos _)
  refine ⟨ε/3/D,div_pos he3 hD,?_⟩
  intro s _ hs t htime
  let u := val f t
  let G (z : Point) := if R ≤ 1 + E g z then ENNReal.ofReal (E g z*u z) else 0
  let F (z : Point) := ENNReal.ofReal (u z*|log (u z)|)
  have hm := h.measurable t htime
  have hG : Measurable G := tail_meas g R hm
  have hF : Measurable F := by
    unfold F u
    fun_prop
  have hsum : Measurable (fun z => G z + ENNReal.ofReal a * F z) :=
    hG.add (measurable_const.mul hF)
  calc
    _ ≤ ∫⁻ z in s, G z + ENNReal.ofReal a * F z + ENNReal.ofReal D ∂space := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (μ := space) (s := s) (h.nonneg t htime)] with z hz
      exact entropy_split hp ha hz
    _ ≤ ENNReal.ofReal (ε/3) + ENNReal.ofReal a * ENNReal.ofReal H +
        ENNReal.ofReal D * ENNReal.ofReal (ε/3/D) := by
      rw [lintegral_add_left hsum,lintegral_add_left hG,lintegral_const_mul _ hF,
        setLIntegral_const]
      exact add_le_add (add_le_add ((setLIntegral_le_lintegral s G).trans (hR t htime))
        (mul_le_mul_right ((setLIntegral_le_lintegral s F).trans (hE t htime)) _))
        (mul_le_mul_right hs _)
    _ = _ := by
      rw [← ENNReal.ofReal_mul ha.le,← ENNReal.ofReal_mul hD.le,
        show a*H = ε/3 from div_mul_cancel₀ _ hH.ne',mul_div_cancel₀ _ hD.ne',
        ← ENNReal.ofReal_add he3.le he3.le, ← ENNReal.ofReal_add (by positivity) he3.le]
      congr 1
      ring

end
end Column.Isolated
