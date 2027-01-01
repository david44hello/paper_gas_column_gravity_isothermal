-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShapeRates

@[expose] public section
namespace Column.Shape
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability Isolated Metric

open Rates Versions
variable {g θ a p m Q q r t c : ℝ} {f : Gas}

def logBound (u : ℝ → State) (g θ : ℝ) : Prop :=
  ∃ q s K L : ℝ, 4 < q ∧ 5 < s ∧ 0 < K ∧ 0 < L ∧
    ∀ᶠ t in atTop, ∀ᵐ z ∂space,
      |normed (u t) z| ≤ K/log t * weight g θ q z + L * weight g θ s z

theorem power_log (ht : 2 ≤ t) (hq : q < 5) (p : ℝ) :
    t^(-(p-q)) ≤ 1/(5-q)/log t * t^(-(p-5)) := by
  have ht₀ : 0 < t := by linarith
  have hlog : 0 < log t := Real.log_pos (by linarith)
  have hpos := sub_pos.mpr hq
  have hs : (5-q)*log t ≤ t^(5-q) := by
    rw [Real.rpow_def_of_pos ht₀,mul_comm (5-q)]
    linarith [Real.add_one_le_exp (log t * (5-q))]
  have he := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ t^(-(p-q)))
  rw [← Real.rpow_add ht₀,show -(p-q)+(5-q) = -(p-5) by ring] at he
  calc
    _ = 1/(5-q)/log t * (t^(-(p-q))*((5-q)*log t)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem log_light (hf : Global f g θ a p) (hQ : Q < 5) (hu : Pointwise f g θ m p Q)
    (hc : 0 < c) (hl : ∀ x : ℝ, 2 ≤ x → c*massScale p Q x ≤ size (errorAt f m g θ x)) :
    logBound (errorAt f m g θ) g θ := by
  obtain ⟨q,hq,hq'⟩ := exists_between (show max (4:ℝ) Q < 5 from max_lt (by norm_num) hQ)
  have hp := hf.power
  obtain ⟨s,hs,hs'⟩ := exists_between (show 5 < p by linarith)
  obtain ⟨A,hA,hd⟩ := hu.light hQ q s hq hq' hs hs'
  have hg := hf.gravity
  have hθ := hf.temp
  have hq₀ := sub_pos.mpr hq'
  refine ⟨q,s,A/c/(5-q),A/c,(le_max_left _ _).trans_lt hq,hs,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hx' : 0 < x := by linarith
  have hx₁ : 0 < log x := log_pos (by linarith)
  have hb := product_bound hf hx'.le (by unfold Rates.profile Rates.kernel; fun_prop) (hd x hx)
  filter_upwards [hb,space_pos] with z hz hpos
  have hE : 0 < energy g z.1 z.2 := by unfold energy; positivity
  have hw : 0 < weight g θ q z := by unfold weight; positivity
  have hv : 0 < weight g θ s z := by unfold weight; positivity
  have h₁ := (profile_le (v := z.2) hg hθ hpos hx q (by linarith : 0 < p-q)).trans
    (mul_le_mul_of_nonneg_left (power_log hx hq' p) hw.le)
  have h₂ := profile_le (v := z.2) hg hθ hpos hx s (by linarith : 0 < p-5)
  have h₃ := hz.2.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA.le)
  have h₄ := hl x hx
  rw [massScale,ite_eq_left hQ] at h₄
  have h₅ := lt_of_lt_of_le (by positivity : 0 < c*x^(-(p-5))) h₄
  rw [normed,abs_div,abs_of_pos h₅,div_le_iff₀ h₅]
  refine h₃.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₄ (by positivity)))
  change A * (weight g θ q z * _ + weight g θ s z * _) ≤ _
  exact le_of_eq (by field_simp)

theorem log_critical (hf : Global f g θ a p) (hu : Pointwise f g θ m p 5)
    (hc : 0 < c) (hl : ∀ x : ℝ, 2 ≤ x → c*massScale p 5 x ≤ size (errorAt f m g θ x)) :
    logBound (errorAt f m g θ) g θ := by
  have hp := hf.power
  obtain ⟨s,hs,_,A,hA,hd⟩ := hu.heavy le_rfl
  obtain ⟨D,hD,hc'⟩ := correction_bound p (le_refl (0:ℝ)) (show 5+0 ≤ (5:ℝ) by norm_num)
  have hg := hf.gravity
  have hθ := hf.temp
  refine ⟨5,s,A/c,A/c*D,by norm_num,hs,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hx' : 0 < x := by linarith
  have hx₁ : 0 < log x := log_pos (by linarith)
  have hb := product_bound hf hx'.le (by unfold Rates.profile Rates.kernel; fun_prop) (hd x hx)
  obtain ⟨hpos',hcor⟩ := hc' x hx
  simp only [scale,add_zero,sub_self,lt_self_iff_false,ite_false,ite_true] at hcor
  filter_upwards [hb,space_pos] with z hz hpos
  have hE : 0 < energy g z.1 z.2 := by unfold energy; positivity
  have hw : 0 < weight g θ 5 z := by unfold weight; positivity
  have hv : 0 < weight g θ s z := by unfold weight; positivity
  have h₁ := profile_le (v := z.2) hg hθ hpos hx 5 (by linarith : 0 < p-5)
  have h₂ := profile_le (v := z.2) hg hθ hpos hx s (by linarith : 0 < p-5)
  have hs' := mul_le_mul_of_nonneg_left h₂ hpos'.le
  rw [mul_left_comm] at hs'
  have h₃ := hz.2.trans (mul_le_mul_of_nonneg_left (add_le_add h₁
    (hs'.trans (mul_le_mul_of_nonneg_left hcor hv.le))) hA.le)
  have h₄ := hl x hx
  simp only [massScale,lt_self_iff_false,ite_false,ite_true] at h₄
  have h₅ := lt_of_lt_of_le (by positivity : 0 < c*(x^(-(p-5))*log x)) h₄
  rw [normed,abs_div,abs_of_pos h₅,div_le_iff₀ h₅]
  refine h₃.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₄ (by positivity)))
  change A * (weight g θ 5 z * _ + weight g θ s z * _) ≤ _
  exact le_of_eq (by field_simp)

end
end Column.Shape
