-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PowerTail

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Versions
variable {f : Gas} {α p P m T k A c : ℝ} {W : ℝ → ℝ}

theorem local_error_bound (hf : OnInterval T α p P f) (hp : 6 < p) (hT : 0 ≤ T)
    (hP : 0 ≤ P) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      |f T x v - barometric m 1 1 (energy 1 x v)| ≤ C*(1+2*energy 1 x v)^(-p/2) := by
  obtain ⟨C,hC,hM⟩ := gaussian_envelope one_pos one_pos hm (show 0 < p by linarith)
  refine ⟨P+C,by positivity,?_⟩
  filter_upwards [hf.bound T ⟨hT,le_rfl⟩] with x hx hx'
  filter_upwards [hx hx'] with v hv
  have he : 0 ≤ barometric m 1 1 (energy 1 x v) := by unfold barometric; positivity
  have hu : 0 < 1+2*energy 1 x v := by unfold energy; positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (hf.nonneg _ _ _),abs_of_nonneg he,add_mul]
  apply add_le_add
  · rw [neg_div,Real.rpow_neg hu.le,← div_eq_mul_inv]
    exact (le_div_iff₀' (Real.rpow_pos_of_pos hu _)).mpr hv
  rw [show 1+2*energy 1 x v = 1+2*1*x+‖v‖^2 by unfold energy; ring]
  exact hM x hx' v

theorem local_finite (hf : OnInterval T α p P f) (hp : 6 < p) (hT : 0 < T)
    (hP : 0 ≤ P) (hm : 0 < m) (hk : k < p-5)
    (hw : ∀ e, 0 ≤ e → W e ≤ momentWeight k e) :
    moment f 1 1 m T W < ⊤ := by
  obtain ⟨C,hC,hb⟩ := local_error_bound hf hp hT.le hP hm
  apply integral_finite_of_decay one_pos (show 5 < p-k by linarith) hC.le
  filter_upwards [hb] with x hx hx'
  filter_upwards [hx hx'] with v hv
  have he : 0 ≤ energy 1 x v := by unfold energy; positivity
  refine le_trans (mul_le_mul (hw _ he) hv (abs_nonneg _) (by unfold momentWeight; positivity)) ?_
  unfold momentWeight
  rw [← mul_assoc,mul_comm _ C,mul_assoc,← Real.rpow_add (by positivity)]
  exact le_of_eq (by rw [show k/2 + -p/2 = -(p-k)/2 by ring])

theorem band_moment (hf : Local T α p P f) (hp : 6 < p) (hT : 0 < T)
    (hm : 0 < m) (hk : k < p-5) (hw : ∀ e, 0 ≤ e → W e ≤ momentWeight k e)
    (hl : ∀ e ∈ shellBand A, T^k ≤ W e) :
    T^k * bandNorm A A f m T ≤ (moment f 1 1 m T W).toReal := by
  obtain ⟨F,hF,he⟩ := hf.borel hT
  have hF' := hF.shorten le_rfl (le_max_left P 0)
  have hP := le_max_right P 0
  have heT := he T ⟨hT.le,le_rfl⟩
  rw [← Versions.moment_eq heT,← norm_congr (H := A) heT]
  have hfin := local_finite hF' hp hT hP hm hk hw
  have hi := error_int hF' hT.le hp hP A A m
  have hn (z : Point) : 0 ≤ bandError A A F m T z :=
    indicator_nonneg (fun _ _ => abs_nonneg _) z
  have hpos := Real.rpow_pos_of_pos hT k
  rw [bandNorm,← integral_const_mul,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => mul_nonneg hpos.le (hn z))
      (hi.const_mul _).aestronglyMeasurable,
    space,lintegral_prod _ (hi.const_mul _).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  apply ENNReal.toReal_mono hfin.ne
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro v
  dsimp only
  by_cases h : (x,v) ∈ strip A A
  · rw [bandError,indicator_of_mem h]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hl _ h.1) (abs_nonneg _))
  simp only [bandError,indicator_of_notMem h,mul_zero,ENNReal.ofReal_zero,zero_le]

theorem power_moment (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f)
    (hp : 6 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, c*(1+2*energy 1 x v)^(-p/2) ≤ f 0 x v)
    (hk : k < p-5) (hw : ∀ e, 0 ≤ e → W e ≤ momentWeight k e)
    (hl : ∀ t A : ℝ, 1 ≤ t → t ≤ A → ∀ e ∈ shellBand A, t^k ≤ W e) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C*t^(-(p-5-k)) ≤ (moment f 1 1 m t W).toReal := by
  obtain ⟨C,hC,h⟩ := local_tail hf hp ha hm hH hc (by linarith : 0 < p) h₀
  refine ⟨C,hC,fun t ht => ?_⟩
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨A,hA,hb,-⟩ := h t ht'.le
  rw [max_eq_right ht] at hA hb
  obtain ⟨P,hf'⟩ := hf t ht'
  refine le_trans ?_ (band_moment hf' hp ht' hm hk hw (hl t A ht hA))
  rw [show -(p-5-k) = k+(5-p) by ring,Real.rpow_add ht',mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos ht' k).le

/-- The moment part of Theorem 6.1(ii) in unit variables. -/
theorem local_moments (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f)
    (hp : 6 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, c*(1+2*energy 1 x v)^(-p/2) ≤ f 0 x v)
    (hₖ : 0 ≤ k) (hk : k < p-5) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C*t^(-(p-5-k)) ≤ (moment f 1 1 m t (momentWeight k)).toReal := by
  refine power_moment hf hp ha hm hH hc h₀ hk (fun _ _ => le_rfl) ?_
  intro t A ht hA e he
  have ht' := zero_le_one.trans ht
  have h2 := pow_le_pow_left₀ ht' hA 2
  have hx : t^2 ≤ 1+2*e := by nlinarith [he.1]
  unfold momentWeight
  refine le_trans ?_ (Real.rpow_le_rpow (sq_nonneg _) hx (by positivity : 0 ≤ k/2))
  rw [← Real.rpow_natCast_mul ht',show (↑(2:ℕ):ℝ)*(k/2) = k by push_cast; ring]

end
end Column.HTheorem
