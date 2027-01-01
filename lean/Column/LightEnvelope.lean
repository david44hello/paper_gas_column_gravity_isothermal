-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem
public import Column.ShapeRates

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Versions Rates

private lemma shifted_power {t s x : ℝ} (ht : 0 < t) (hs : -(t/2) ≤ s)
    (hx : 0 < x) :
    (t+s)^(-x) ≤ t^(-x) / (2:ℝ)^(-x) := by
  calc
    (t+s)^(-x) ≤ (t/2)^(-x) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = t^(-x) / (2:ℝ)^(-x) := by
      rw [Real.div_rpow ht.le (by norm_num : (0:ℝ) ≤ 2)]

theorem light_envelope {f : Gas} {m α q p : ℝ} (hf : Global f 1 1 α p)
    (hq : q < 5) (hu : Pointwise f 1 1 m p q) :
    ∃ a r B C : ℝ, 4 < a ∧ a < 5 ∧ 5 < r ∧ 0 < B ∧ 0 < C ∧
      ∀ t : ℝ, 4 ≤ t → ∀ s : ℝ, -(t/2) ≤ s →
      ∀ᵐ z ∂space,
        |errorAt f m 1 1 (t+s) z / massScale p q t| ≤
          B * t ^ (-(5-a)) * weight 1 1 a z + C * weight 1 1 r z := by
  have hp : 5 < p := by linarith [hf.power]
  have hmax : max 4 q < 5 := max_lt_iff.mpr ⟨by norm_num, hq⟩
  obtain ⟨a, ha, ha5⟩ := exists_between hmax
  obtain ⟨r, hr, hrp⟩ := exists_between hp
  have ha4 : 4 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have hpa : 0 < p-a := by linarith
  have hp5 : 0 < p-5 := by linarith
  obtain ⟨D, hD, hd⟩ := hu.light hq a r ha ha5 hr hrp
  obtain ⟨_, _, hA⟩ := Rates.profile_integral (k := 0) (q := a)
    hf.gravity hf.temp (by linarith) hpa (by linarith)
  obtain ⟨_, _, hR⟩ := Rates.profile_integral (k := 0) (q := r)
    hf.gravity hf.temp (by linarith) hp5 (by linarith)
  refine ⟨a, r, D / (2:ℝ)^(-(p-a)), D / (2:ℝ)^(-(p-5)),
    ha4, ha5, hr, by positivity, by positivity, ?_⟩
  intro t ht s hs
  have ht0 : 0 < t := by linarith
  have hts : 2 ≤ t+s := by linarith
  have hmeas : Measurable (fun E : ℝ =>
      D * (Rates.profile 1 a (p-a) (t+s) E +
        Rates.profile 1 r (p-5) (t+s) E)) :=
    measurable_const.mul ((hA (t+s) hts).meas.add (hR (t+s) hts).meas)
  have hb := product_bound hf (show 0 ≤ t+s by linarith) hmeas (hd (t+s) hts)
  have hscale : 0 < t^(-(p-5)) := Real.rpow_pos_of_pos ht0 _
  have hsplit : t^(-(p-a)) = t^(-(5-a)) * t^(-(p-5)) := by
    rw [← Real.rpow_add ht0, show -(5-a) + -(p-5) = -(p-a) by ring]
  filter_upwards [space_pos, hb] with z hz hbound
  have hw (b : ℝ) : 0 ≤ weight 1 1 b z := by
    unfold Shape.weight energy
    positivity
  have hprofile (b x : ℝ) (hx : 0 < x) :
      Rates.profile 1 b x (t+s) (energy 1 z.1 z.2) ≤
        weight 1 1 b z * (t^(-x) / (2:ℝ)^(-x)) := by
    refine (Shape.profile_le (v := z.2) hf.gravity hf.temp hz hts b hx).trans ?_
    exact mul_le_mul_of_nonneg_left (shifted_power ht0 hs hx) (hw b)
  rw [massScale, ite_eq_left hq, abs_div, abs_of_pos hscale]
  apply (div_le_iff₀ hscale).2
  refine hbound.2.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (hprofile a (p-a) hpa) (hprofile r (p-5) hp5)) hD.le).trans ?_
  rw [hsplit]
  exact le_of_eq (by ring)

end
end Column.Ancient
