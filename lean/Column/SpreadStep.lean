-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SpreadInputs

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {G : Grid} {P Z : State} {m α q σ : ℝ}

/-- The gain is fixed before choosing the comparison function X.
Neither the allowable error nor the scale where propagation begins
has to be uniform in X. -/
theorem Propagation.improve (hd : Propagation G P Z m α q) (hb : BoxBounds G P Z q σ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X, testGap m α q P Z X →
      (∃ᶠ n in atTop, ε ≤ mean G P n (observe X)) →
      ∃ b : ℝ, 0 ≤ b ∧ ∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space,
        δ * P z - b * Z z ≤ X t z := by
  obtain ⟨ρ,β,c,γ,κ,τ,r,R,hρ,hβ,hc,hγ,hκ,hτ,hr,⟨B,hB,hB'⟩,htwo,hdown⟩ := hd.data
  obtain ⟨d,hd',hd''⟩ := hb.lower_scale
  let A := min (1/2 : ℝ) (c*d*ε/2)
  have hA : 0 < A := by unfold A; positivity
  have hA' : A < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨γ*A,mul_pos hγ hA,fun X hx hf => ?_⟩
  obtain ⟨K,hK⟩ := htwo X hx
  have herr : Tendsto (fun n => K * G.scale n ^ (-β)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_rpow_neg_atTop hβ).comp G.large).const_mul K
  have hball : ∃ᶠ n in atTop, reaches G ρ X n (A * G.scale n ^ (-q)) := by
    refine (hf.and_eventually (hK.and (herr.eventually (gt_mem_nhds hA)))).mono ?_
    rintro n ⟨hn,hn',hk⟩
    apply hn'.weaken
    have hL := G.scale_pos n
    have hq : 0 < G.scale n ^ (-q) := by positivity
    change ε ≤ (observe (fixed P) (G.box n))⁻¹ * observe X (G.box n) at hn
    rw [le_inv_mul_iff₀ (hb.denom_pos n)] at hn
    have hs : d * ε * G.scale n ^ (-q) ≤ observe X (G.box n) / G.scale n ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      apply le_trans _ ((mul_le_mul_of_nonneg_right (hd'' n) hε.le).trans hn)
      exact le_of_eq (by ring)
    have ht : A + K * G.scale n ^ (-β) ≤ c * (d * ε) := by
      linarith [show A ≤ c*d*ε/2 from min_le_right _ _]
    rw [le_sub_iff_add_le,← add_mul]
    refine (mul_le_mul_of_nonneg_right ht hq.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs hc.le
  obtain ⟨b,C,hb₀,hb₁⟩ := hdown X hx A hA hA'
  refine ⟨b+γ*A*B,by positivity,fun t ht => ?_⟩
  filter_upwards [hB',hb.error_nonneg,hx.1 t ht,
    descend hκ hτ hr hball hb₁ t ht] with z hlow hz hx' hhigh
  rcases le_total (radius z) R with h|h
  · linarith [mul_le_mul_of_nonneg_left (hlow h) (mul_pos hγ hA).le,mul_nonneg hb₀ hz]
  · linarith [hhigh h,mul_nonneg (mul_nonneg (mul_pos hγ hA).le hB) hz]

end
end Column.Ancient
